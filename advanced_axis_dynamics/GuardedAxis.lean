/-
Written by Claude Fable 5.2, effort default, 2026-12-01.
-/
import advanced_axis_dynamics.AssociativeUnit
import advanced_axis_dynamics.SparseLift
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Guarded axes

A sparse axis of `advanced_axis_dynamics/SparseAxis.lean` has its active positions decided
by data, so a `Selection` carries them. A guarded axis has its active positions decided by
position alone. Position `j` of the axis, taken at positions `i` of its guides, holds a value
where an affine form of the positions lies in a range,

$$0 \le \sum_k \sigma_k\, i_k + \sigma\, j + \beta < \text{extent},$$

and the universal unit `𝕌` elsewhere. A causal mask, a sliding window, a strided read of a
compressed cache and a padded convolution are all of this kind. The form is the row of the
affine reindexing whose read produced the axis: an index of that row outside `[0, extent)`
names no position, and a read there yields the unit. The guarded axis, like the sparse axis,
is a model chosen after the diagram library's notes, and the paper has no definition of it.

The file has five parts.

* **Masks.** `maskBy p x` writes the unit at every position where the decidable predicate
  `p` fails. Every interaction with the laws of the unit is proved at this level: a fold
  skips the dead positions (`fold_maskBy`), a fold equals the kernel's fold with the
  operation's own unit written into the dead positions (`fold_maskBy_eq_fill`), an
  elementwise map fixes the unit (`pointwise_maskBy`), a binary map intersects two guards
  (`pointwise₂_maskBy`), a read pulls the guard back (`maskBy_comp`), and the live positions
  form an increasing `Selection`, so a lift commutes with their gather
  (`guarded_lift_sound`).
* **Affine guards.** `AffineForm` and `AffineGuard` state the form and its range.
  `AffineGuard.live_iff_mem_interval` shows that for a stride of `1` or `-1` the live
  positions are the interval the diagram library writes under a formula, and
  `AffineGuard.fold_mask_interval` folds over that interval. `AffineGuard.live_iff_le_ediv`
  states the floor a larger stride gives. `AffineGuard.pullback` substitutes a row into the
  form, `AffineGuard.afterFold` is the form a fold leaves on the last guide, and
  `AffineForm.lowest_le_eval` and `AffineForm.eval_le_highest` bound the form over a box of
  positions by its value at two corners.
* **The standard guards.** `causal`, `window`, `windowForward`, `compressed` and `pinned`,
  each with its live set.
* **Maximum and softmax.** Writing `-∞` into the dead positions before a maximum or a
  softmax computes what the guarded form computes (`max_mask_eq_guarded`,
  `softmax_mask_eq_guarded`).
* **The object.** `GuardedAxis` is the axis with its guides and its guard over an abstract
  type of axes, and `GuardedAxis.toSparseAxis` is the `SparseAxis` it is at given positions
  of its guides.

The convention of `advanced_axis_dynamics/AssociativeUnit.lean` is kept: a fold over an axis
whose every position is dead returns the operation's own unit, `0` for a sum and `-∞` for a
maximum, not `𝕌`. The folded array is therefore dense, and `AffineGuard.afterFold` marks
where it holds that trivial value (`AffineGuard.fold_mask_of_afterFold_dead`).
`AssocPrimitive.foldAdjoined_maskBy_eq_unit_iff` states the other reading, in which the
folded array is itself guarded, and `AssocPrimitive.fill_foldAdjoined` relates the two.
-/

namespace LeanNCD

/-! ## Masks by a decidable predicate -/

section Mask

variable {n : ℕ} {α β γ : Type*}

/-- The dense array `x` with the universal unit written at every position where `p` fails.
An array over a guarded axis is a function to `WithUnit` of this form. -/
def maskBy (p : Fin n → Prop) [DecidablePred p] (x : Fin n → α) : Fin n → WithUnit α :=
  fun j => if p j then WithUnit.value (x j) else WithUnit.unit

/-- An array that already holds units, with the unit written at every position where `p`
fails as well. -/
def restrictBy (p : Fin n → Prop) [DecidablePred p] (y : Fin n → WithUnit α) :
    Fin n → WithUnit α :=
  fun j => if p j then y j else WithUnit.unit

/-- The positions that hold a value. -/
def liveSetBy (p : Fin n → Prop) [DecidablePred p] : Finset (Fin n) := Finset.univ.filter p

@[simp] theorem mem_liveSetBy (p : Fin n → Prop) [DecidablePred p] (j : Fin n) :
    j ∈ liveSetBy p ↔ p j := by
  simp [liveSetBy]

@[simp] theorem maskBy_of_live {p : Fin n → Prop} [DecidablePred p] (x : Fin n → α) {j : Fin n}
    (h : p j) : maskBy p x j = WithUnit.value (x j) := by simp [maskBy, h]

@[simp] theorem maskBy_of_dead {p : Fin n → Prop} [DecidablePred p] (x : Fin n → α) {j : Fin n}
    (h : ¬ p j) : maskBy p x j = WithUnit.unit := by simp [maskBy, h]

/-- A position of a masked array holds the unit exactly when it is dead. -/
theorem maskBy_eq_unit_iff (p : Fin n → Prop) [DecidablePred p] (x : Fin n → α) (j : Fin n) :
    maskBy p x j = WithUnit.unit ↔ ¬ p j := by
  by_cases h : p j <;> simp [maskBy, h, WithUnit.unit, WithUnit.value]

/-- An elementwise map fixes the unit, so it maps a guarded array to a guarded array with
the same guard. -/
theorem pointwise_maskBy (p : Fin n → Prop) [DecidablePred p] (f : α → β) (x : Fin n → α) :
    (fun j => WithUnit.pointwise f (maskBy p x j)) = maskBy p (f ∘ x) := by
  funext j
  by_cases h : p j <;> simp [h]

/-- A binary elementwise map gives the unit when either operand is the unit, so the result
of two guarded arrays is guarded by the intersection of their guards. The intersection of
two affine guards is in general not an affine guard, so this law is stated for predicates
and an axis that two different forms would guard carries no single `AffineGuard`. -/
theorem pointwise₂_maskBy (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q]
    (f : α → β → γ) (x : Fin n → α) (y : Fin n → β) :
    (fun j => WithUnit.pointwise₂ f (maskBy p x j) (maskBy q y j)) =
      maskBy (fun j => p j ∧ q j) (fun j => f (x j) (y j)) := by
  funext j
  by_cases hp : p j <;> by_cases hq : q j <;> simp [hp, hq]

/-- Guarding a guarded array guards it by the intersection. -/
theorem restrictBy_maskBy (p q : Fin n → Prop) [DecidablePred p] [DecidablePred q]
    (x : Fin n → α) :
    restrictBy q (maskBy p x) = maskBy (fun j => p j ∧ q j) x := by
  funext j
  by_cases hp : p j <;> by_cases hq : q j <;> simp [restrictBy, hp, hq]

/-- A read of a guarded array through a reindexing `φ` is guarded by the guard pulled back
along `φ`: the output position `j` is live exactly when the position `φ j` it reads is. -/
theorem maskBy_comp {m : ℕ} (p : Fin n → Prop) [DecidablePred p] (x : Fin n → α)
    (φ : Fin m → Fin n) :
    maskBy p x ∘ φ = maskBy (fun j => p (φ j)) (x ∘ φ) := rfl

theorem filterMap_maskBy (p : Fin n → Prop) [DecidablePred p] (x : Fin n → α)
    (l : List (Fin n)) :
    l.filterMap (maskBy p x) = (l.filter (fun j => decide (p j))).map x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · simp [h, ih, WithUnit.value]
    · simp [h, ih, WithUnit.unit]

/-- The values of a masked array, in order, are the values at the live positions. -/
theorem filterMap_ofFn_maskBy (p : Fin n → Prop) [DecidablePred p] (x : Fin n → α) :
    (List.ofFn (maskBy p x)).filterMap id =
      ((List.finRange n).filter (fun j => decide (p j))).map x := by
  rw [List.ofFn_eq_map, List.filterMap_map]
  exact filterMap_maskBy p x _

/-- A fold over a guarded axis skips the dead positions: it is the fold of the values at
the live positions, in order. -/
theorem AssocPrimitive.fold_maskBy (A : AssocPrimitive α) (p : Fin n → Prop) [DecidablePred p]
    (x : Fin n → α) :
    A.fold (List.ofFn (maskBy p x)) =
      (((List.finRange n).filter (fun j => decide (p j))).map x).foldr A.op A.unit := by
  rw [AssocPrimitive.fold, filterMap_ofFn_maskBy]

/-- A fold over a guarded axis equals the fold over the dense axis with the operation's own
unit written into every dead position. This is how a kernel computes a guarded fold: a sum
writes `0`, a product writes `1` and a maximum writes `-∞`. -/
theorem AssocPrimitive.fold_maskBy_eq_fill (A : AssocPrimitive α) (p : Fin n → Prop)
    [DecidablePred p] (x : Fin n → α) :
    A.fold (List.ofFn (maskBy p x)) =
      (List.ofFn (fun j => if p j then x j else A.unit)).foldr A.op A.unit := by
  rw [A.fold_eq_fill, List.map_ofFn]
  congr 2
  funext j
  by_cases h : p j <;> simp [h]

/-- A fold over a guarded axis none of whose positions is live is the operation's own
unit. -/
theorem AssocPrimitive.fold_maskBy_of_all_dead (A : AssocPrimitive α) (p : Fin n → Prop)
    [DecidablePred p] (x : Fin n → α) (h : ∀ j, ¬ p j) :
    A.fold (List.ofFn (maskBy p x)) = A.unit := by
  rw [A.fold_maskBy]
  have : (List.finRange n).filter (fun j => decide (p j)) = [] := by
    simp [h]
  rw [this]
  rfl

/-- The fold that reads the unit as the operation's own unit is the fill of the fold that
returns the unit on an axis holding no value. -/
theorem AssocPrimitive.fill_foldAdjoined (A : AssocPrimitive α) (l : List (WithUnit α)) :
    WithUnit.fill A.unit (A.foldAdjoined l) = A.fold l := by
  by_cases h : l.filterMap id = []
  · rw [A.foldAdjoined_of_no_value l h, AssocPrimitive.fold, h]
    rfl
  · rw [A.foldAdjoined_eq_value_fold l h]
    rfl

/-- In the reading where an empty fold returns the unit, the fold of a guarded axis holds
the unit exactly when no position of the axis is live. The folded array is then itself
guarded, by the existence of a live position. -/
theorem AssocPrimitive.foldAdjoined_maskBy_eq_unit_iff (A : AssocPrimitive α)
    (p : Fin n → Prop) [DecidablePred p] (x : Fin n → α) :
    A.foldAdjoined (List.ofFn (maskBy p x)) = WithUnit.unit ↔ ¬ ∃ j, p j := by
  by_cases h : (List.ofFn (maskBy p x)).filterMap id = []
  · rw [A.foldAdjoined_of_no_value _ h]
    rw [filterMap_ofFn_maskBy] at h
    simpa [List.filter_eq_nil_iff] using h
  · rw [A.foldAdjoined_eq_value_fold _ h]
    rw [filterMap_ofFn_maskBy] at h
    simp only [WithUnit.value, WithUnit.unit, reduceCtorEq, false_iff, not_not]
    simpa [List.filter_eq_nil_iff] using h

/-- A sum over an axis that may hold the unit is the sum that reads the unit as `0`. -/
theorem AssocPrimitive.sum_fold_ofFn {M : Type*} [AddCommMonoid M] (y : Fin n → WithUnit M) :
    (AssocPrimitive.sum M).fold (List.ofFn y) = ∑ j, WithUnit.fill 0 (y j) := by
  rw [AssocPrimitive.fold_eq_fill, List.map_ofFn, ← List.sum_ofFn]
  exact (List.sum_eq_foldr).symm

/-- A sum over a guarded axis is the sum over its live positions. -/
theorem AssocPrimitive.sum_fold_maskBy {M : Type*} [AddCommMonoid M] (p : Fin n → Prop)
    [DecidablePred p] (x : Fin n → M) :
    (AssocPrimitive.sum M).fold (List.ofFn (maskBy p x)) = ∑ j ∈ liveSetBy p, x j := by
  rw [AssocPrimitive.sum_fold_ofFn, liveSetBy, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : p j <;> simp [h]

/-- The positions of `Fin n` in an interval are a run of the list of positions. -/
theorem finRange_filter_interval (n lo hi : ℕ) :
    (List.finRange n).filter (fun j => decide (lo ≤ j.val ∧ j.val < hi)) =
      ((List.finRange n).take hi).drop lo := by
  induction n generalizing lo hi with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ]
    cases hi with
    | zero => simp
    | succ hi =>
      cases lo with
      | zero =>
        have := ih 0 hi
        simp only [Nat.zero_le, true_and, List.drop_zero] at this ⊢
        simp [List.filter_map, Function.comp_def, List.map_take, this]
      | succ lo =>
        have := ih lo hi
        simp only [Bool.decide_and] at this
        simp only [List.filter_cons, List.take_succ_cons, List.drop_succ_cons]
        simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, nonpos_iff_eq_zero, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le, and_true,
          decide_false, Bool.false_eq_true, ↓reduceIte, Order.add_one_le_iff, Bool.decide_and,
          List.filter_map, Function.comp_def, Fin.val_succ]
        rw [← List.map_take, ← List.map_drop, ← this]

/-- A fold over a guarded axis whose live positions are the interval `[lo, hi)` is the fold
over that run of the dense axis. -/
theorem AssocPrimitive.fold_maskBy_interval (A : AssocPrimitive α) (p : Fin n → Prop)
    [DecidablePred p] (x : Fin n → α) (lo hi : ℕ)
    (h : ∀ j : Fin n, p j ↔ lo ≤ j.val ∧ j.val < hi) :
    A.fold (List.ofFn (maskBy p x)) = (((List.ofFn x).take hi).drop lo).foldr A.op A.unit := by
  rw [A.fold_maskBy]
  have hf : (List.finRange n).filter (fun j => decide (p j)) =
      (List.finRange n).filter (fun j => decide (lo ≤ j.val ∧ j.val < hi)) :=
    List.filter_congr fun j _ => by simp [h j]
  rw [hf, finRange_filter_interval, List.map_drop, List.map_take, List.ofFn_eq_map]

/-- The live positions in increasing order, as the `Selection` of a sparse axis. A guard
needs no index wire, since this selection is computed from the positions alone. -/
def liveSelection (p : Fin n → Prop) [DecidablePred p] : Selection n (liveSetBy p).card :=
  Selection.ofEmbedding ((liveSetBy p).orderEmbOfFin rfl).toEmbedding

/-- The selection of a guard lists its positions in increasing order. -/
theorem liveSelection_strictMono (p : Fin n → Prop) [DecidablePred p] :
    StrictMono (liveSelection p).index :=
  ((liveSetBy p).orderEmbOfFin rfl).strictMono

/-- The active positions of the selection of a guard are its live positions. -/
theorem liveSelection_population (p : Fin n → Prop) [DecidablePred p] :
    (liveSelection p).population = liveSetBy p := by
  ext i
  rw [Selection.mem_population]
  have h := Finset.range_orderEmbOfFin (liveSetBy p) rfl
  constructor
  · rintro ⟨j, rfl⟩
    exact Finset.orderEmbOfFin_mem _ _ j
  · intro hi
    have : i ∈ Set.range ((liveSetBy p).orderEmbOfFin rfl) := by rw [h]; exact hi
    exact this

/-- The mask of the selection of a guard is the mask of the guard. -/
theorem liveSelection_mask (p : Fin n → Prop) [DecidablePred p] (x : Fin n → α) :
    (liveSelection p).mask x = maskBy p x := by
  funext j
  simp [Selection.mask, liveSelection_population, maskBy]

/-- Gathering the live positions and scattering them back is the mask. A guarded array is
therefore a compressed payload on the live positions, as a sparse array is. -/
theorem liveSelection_scatter_gather (p : Fin n → Prop) [DecidablePred p] (x : Fin n → α) :
    (liveSelection p).scatter ((liveSelection p).gather x) = maskBy p x := by
  rw [Selection.scatter_gather, liveSelection_mask]

/-- A per-position operation run on the live positions alone computes the dense operation
with the unit at every dead position. -/
theorem liveSelection_perPosition (p : Fin n → Prop) [DecidablePred p] (op : Fin n → α → β)
    (x : Fin n → α) :
    (liveSelection p).scatter
        ((Consumer.perPosition op).run (liveSelection p) ((liveSelection p).gather x)) =
      maskBy p (fun j => op j (x j)) := by
  rw [Consumer.scatter_perPosition_gather, liveSelection_mask]

open CategoryTheory MonoidalCategory in
/-- A lift commutes with the gather of the live positions of a guard, in every semicartesian
category. The selection of a guard is increasing, so it is a thinning, and no symmetry is
needed, which a `TopK` selection would need. -/
theorem guarded_lift_sound {C : Type*} [Category C] [SemiCartesianMonoidalCategory C]
    (p : Fin n → Prop) [DecidablePred p] {X Y : C} (f : X ⟶ Y) :
    lift n f ≫ Thinning.reindexMono
        (Thinning.ofStrictMono (liveSelection p).index (liveSelection_strictMono p)) Y =
      Thinning.reindexMono
        (Thinning.ofStrictMono (liveSelection p).index (liveSelection_strictMono p)) X ≫
        lift _ f :=
  sparse_lift_sound_strictMono _ (liveSelection_strictMono p) f

end Mask

/-! ## Affine forms and guards -/

/-- An affine form of the position `j` of an axis and the positions `i` of its `g` guides,
$\sum_k \sigma_k\, i_k + \sigma\, j + \beta$. It is one row of an affine reindexing. -/
structure AffineForm (g : ℕ) where
  guideStrides : Fin g → ℤ
  stride : ℤ
  shift : ℤ

namespace AffineForm

variable {g : ℕ}

/-- The part of the form the guides contribute. -/
def guideSum (F : AffineForm g) (i : Fin g → ℤ) : ℤ := ∑ k, F.guideStrides k * i k

/-- The form at position `j` of the axis and positions `i` of the guides. -/
def eval (F : AffineForm g) (i : Fin g → ℤ) (j : ℤ) : ℤ :=
  F.guideSum i + F.stride * j + F.shift

/-- The form at the corner of the box of positions where every axis with a negative stride
stands at its last position and every other axis at its first. -/
def lowest (F : AffineForm g) (sizes : Fin g → ℕ) (n : ℕ) : ℤ :=
  ∑ k, min 0 (F.guideStrides k * ((sizes k : ℤ) - 1)) + min 0 (F.stride * ((n : ℤ) - 1)) +
    F.shift

/-- The form at the corner of the box of positions where every axis with a positive stride
stands at its last position and every other axis at its first. -/
def highest (F : AffineForm g) (sizes : Fin g → ℕ) (n : ℕ) : ℤ :=
  ∑ k, max 0 (F.guideStrides k * ((sizes k : ℤ) - 1)) + max 0 (F.stride * ((n : ℤ) - 1)) +
    F.shift

private theorem min_zero_mul_le (s x m : ℤ) (h0 : 0 ≤ x) (hm : x ≤ m - 1) :
    min 0 (s * (m - 1)) ≤ s * x := by
  rcases le_total 0 s with hs | hs
  · exact (min_le_left _ _).trans (mul_nonneg hs h0)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hm hs)

private theorem mul_le_max_zero (s x m : ℤ) (h0 : 0 ≤ x) (hm : x ≤ m - 1) :
    s * x ≤ max 0 (s * (m - 1)) := by
  rcases le_total 0 s with hs | hs
  · exact (mul_le_mul_of_nonneg_left hm hs).trans (le_max_right _ _)
  · exact (mul_nonpos_of_nonpos_of_nonneg hs h0).trans (le_max_left _ _)

/-- The form at any position of the box is at least its value at the lowest corner. A form
whose lowest corner is nonnegative never reads before the start of its axis. -/
theorem lowest_le_eval (F : AffineForm g) (sizes : Fin g → ℕ) (n : ℕ) (i : Fin g → ℤ)
    (j : ℤ)
    (hi : ∀ k, 0 ≤ i k ∧ i k < sizes k) (hj : 0 ≤ j ∧ j < n) :
    F.lowest sizes n ≤ F.eval i j := by
  have h1 : ∑ k, min 0 (F.guideStrides k * ((sizes k : ℤ) - 1)) ≤ F.guideSum i :=
    Finset.sum_le_sum fun k _ => min_zero_mul_le _ _ _ (hi k).1 (by have := (hi k).2; omega)
  have h2 := min_zero_mul_le F.stride j n hj.1 (by omega)
  simp only [lowest, eval]
  linarith

/-- The form at any position of the box is at most its value at the highest corner. A form
whose highest corner is below the extent never reads past the end of its axis. -/
theorem eval_le_highest (F : AffineForm g) (sizes : Fin g → ℕ) (n : ℕ) (i : Fin g → ℤ)
    (j : ℤ)
    (hi : ∀ k, 0 ≤ i k ∧ i k < sizes k) (hj : 0 ≤ j ∧ j < n) :
    F.eval i j ≤ F.highest sizes n := by
  have h1 : F.guideSum i ≤ ∑ k, max 0 (F.guideStrides k * ((sizes k : ℤ) - 1)) :=
    Finset.sum_le_sum fun k _ => mul_le_max_zero _ _ _ (hi k).1 (by have := (hi k).2; omega)
  have h2 := mul_le_max_zero F.stride j n hj.1 (by omega)
  simp only [highest, eval]
  linarith

end AffineForm

/-- The upper end of the range of a guard. `none` is a form that sizes the axis it indexes,
so that it never reaches the end. -/
def BelowExtent : Option ℤ → ℤ → Prop
  | none, _ => True
  | some e, v => v < e

instance BelowExtent.decidable : (e : Option ℤ) → (v : ℤ) → Decidable (BelowExtent e v)
  | none, _ => isTrue trivial
  | some e, v => inferInstanceAs (Decidable (v < e))

/-- An affine guard: an affine form with the extent of the axis the form indexes. Position
`j`, at positions `i` of the guides, is live where `0 ≤ form i j < extent`. -/
structure AffineGuard (g : ℕ) extends AffineForm g where
  extent : Option ℤ

namespace AffineGuard

variable {g : ℕ} {α β : Type*}

/-- Position `j` of the axis holds a value at positions `i` of the guides. -/
def Live (G : AffineGuard g) (i : Fin g → ℤ) (j : ℤ) : Prop :=
  0 ≤ G.eval i j ∧ BelowExtent G.extent (G.eval i j)

instance (G : AffineGuard g) (i : Fin g → ℤ) (j : ℤ) : Decidable (G.Live i j) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The live positions of an axis of `n` positions. -/
def liveSet (G : AffineGuard g) (n : ℕ) (i : Fin g → ℤ) : Finset (Fin n) :=
  liveSetBy fun j : Fin n => G.Live i j

/-- An array over the guarded axis at positions `i` of the guides: the dense array `x` with
the unit at every dead position. -/
def mask {n : ℕ} (G : AffineGuard g) (i : Fin g → ℤ) (x : Fin n → α) :
    Fin n → WithUnit α :=
  maskBy (fun j : Fin n => G.Live i j) x

/-- An array over a guide axis of `m` positions and the guarded axis, for a guard with one
guide: row `q` is guarded at position `q` of the guide. A causal mask applied to a square of
scores is of this form. -/
def maskRows {m n : ℕ} (G : AffineGuard 1) (x : Fin m → Fin n → α) :
    Fin m → Fin n → WithUnit α :=
  fun q => G.mask (fun _ => (q : ℤ)) (x q)

@[simp] theorem mem_liveSet (G : AffineGuard g) (n : ℕ) (i : Fin g → ℤ) (j : Fin n) :
    j ∈ G.liveSet n i ↔ G.Live i j := mem_liveSetBy _ j

/-- A position of a guarded array holds the unit exactly where the guard is dead. -/
theorem mask_eq_unit_iff {n : ℕ} (G : AffineGuard g) (i : Fin g → ℤ) (x : Fin n → α)
    (j : Fin n) : G.mask i x j = WithUnit.unit ↔ ¬ G.Live i j :=
  maskBy_eq_unit_iff _ x j

/-- An elementwise map keeps the guard. -/
theorem pointwise_mask {n : ℕ} (G : AffineGuard g) (i : Fin g → ℤ) (f : α → β)
    (x : Fin n → α) :
    (fun j => WithUnit.pointwise f (G.mask i x j)) = G.mask i (f ∘ x) :=
  pointwise_maskBy _ f x

/-- The guard without its upper end. -/
def dropExtent (G : AffineGuard g) : AffineGuard g := { G with extent := none }

/-- Where the form stays below the extent, the extent states nothing and the guard is the
one without it. The diagram library drops the upper end of a form that does not cross it. -/
theorem live_iff_dropExtent (G : AffineGuard g) (i : Fin g → ℤ) (j : ℤ)
    (h : BelowExtent G.extent (G.eval i j)) : G.Live i j ↔ G.dropExtent.Live i j := by
  exact ⟨fun h' => ⟨h'.1, trivial⟩, fun h' => ⟨h'.1, h⟩⟩

/-- A guard whose form stays in range over the whole box of positions is live everywhere,
so the axis is dense and carries no guard. -/
theorem live_of_corners (G : AffineGuard g) (sizes : Fin g → ℕ) (n : ℕ)
    (hlow : 0 ≤ G.lowest sizes n) (hhigh : BelowExtent G.extent (G.highest sizes n))
    (i : Fin g → ℤ) (j : ℤ) (hi : ∀ k, 0 ≤ i k ∧ i k < sizes k)
    (hj : 0 ≤ j ∧ j < n) : G.Live i j := by
  refine ⟨hlow.trans (G.lowest_le_eval sizes n i j hi hj), ?_⟩
  have h := G.eval_le_highest sizes n i j hi hj
  cases he : G.extent with
  | none => trivial
  | some e =>
    rw [he] at hhigh
    exact lt_of_le_of_lt h hhigh

/-! ### A stride of `1` or `-1`: the live positions are an interval -/

/-- The lower end the form puts on the position, where the stride is `1` or `-1`. -/
def formLower (G : AffineGuard g) (i : Fin g → ℤ) : Option ℤ :=
  if G.stride = 1 then some (-G.guideSum i - G.shift)
  else G.extent.map fun e => G.guideSum i + G.shift - e + 1

/-- The upper end the form puts on the position, where the stride is `1` or `-1`. -/
def formUpper (G : AffineGuard g) (i : Fin g → ℤ) : Option ℤ :=
  if G.stride = 1 then G.extent.map fun e => e - 1 - G.shift - G.guideSum i
  else some (G.guideSum i + G.shift)

/-- The first live position of an axis: the larger of `0` and the form's lower end. -/
def intervalLower (G : AffineGuard g) (i : Fin g → ℤ) : ℤ := max 0 ((G.formLower i).getD 0)

/-- The last live position of an axis of `n` positions: the smaller of `n - 1` and the
form's upper end. -/
def intervalUpper (G : AffineGuard g) (n : ℕ) (i : Fin g → ℤ) : ℤ :=
  min ((n : ℤ) - 1) ((G.formUpper i).getD ((n : ℤ) - 1))

/-- For a stride of `1` or `-1`, a position of an axis of `n` positions is live exactly when
it lies in the interval `[intervalLower, intervalUpper]`. The interval is exactly the set of
live positions the diagram library computes from the form. The text the diagram library
writes under a formula can differ from it in two ways. It leaves out a bound the other one
implies, which changes nothing. It also leaves out the extent whenever its test for the
form reaching the extent fails, and that test is a sufficient condition on symbolic sizes,
not an exact one: for the axis pinned at `3`, live at `3` alone, the written interval runs
from `3` to the last position. `live_iff_dropExtent` covers only the case where leaving the
extent out is justified. -/
theorem live_iff_mem_interval (G : AffineGuard g) (h : G.stride = 1 ∨ G.stride = -1) (n : ℕ)
    (i : Fin g → ℤ) (j : Fin n) :
    G.Live i j ↔ G.intervalLower i ≤ (j : ℤ) ∧ (j : ℤ) ≤ G.intervalUpper n i := by
  have hj : (0 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) ≤ (n : ℤ) - 1 := by have := j.isLt; omega
  rcases h with h | h <;> cases he : G.extent <;>
    simp only [Live, AffineForm.eval, BelowExtent, intervalLower, intervalUpper, formLower,
      formUpper, h, he, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
      ite_true, max_le_iff, le_min_iff] <;>
    norm_num <;> omega

/-- A fold over a guarded axis with a stride of `1` or `-1` is the fold over its live
interval. -/
theorem fold_mask_interval (G : AffineGuard g) (h : G.stride = 1 ∨ G.stride = -1) {n : ℕ}
    (A : AssocPrimitive α) (i : Fin g → ℤ) (x : Fin n → α) :
    A.fold (List.ofFn (G.mask i x)) =
      (((List.ofFn x).take (G.intervalUpper n i + 1).toNat).drop
        (G.intervalLower i).toNat).foldr A.op A.unit := by
  refine A.fold_maskBy_interval _ x _ _ fun j => ?_
  rw [G.live_iff_mem_interval h n i j]
  have h0 : 0 ≤ G.intervalLower i := le_max_left _ _
  omega

/-! ### A larger stride: the last live position is a floor -/

/-- For a negative stride and no extent, the live positions are those up to a floor of the
form. The number of live positions is therefore not affine, which is why the axis carries
the form and not the count. -/
theorem live_iff_le_ediv (G : AffineGuard g) (hs : G.stride < 0) (he : G.extent = none)
    (i : Fin g → ℤ) (j : ℤ) :
    G.Live i j ↔ j ≤ (G.guideSum i + G.shift) / (-G.stride) := by
  rw [Int.le_ediv_iff_mul_le (by omega)]
  simp only [Live, AffineForm.eval, he, BelowExtent, and_true]
  constructor <;> intro h <;> nlinarith

/-! ### Reading a guarded axis: the form is pulled back -/

/-- The guard on the domain of a read. The read takes position `j'` of a new axis, at
positions `i'` of `h` further axes, to position `R.eval i' j'` of the guarded axis.
Substituting that position into the form gives a form over the old guides, the further axes
and the new axis. -/
def pullback {h : ℕ} (G : AffineGuard g) (R : AffineForm h) : AffineGuard (g + h) where
  guideStrides := Fin.append G.guideStrides fun k => G.stride * R.guideStrides k
  stride := G.stride * R.stride
  shift := G.shift + G.stride * R.shift
  extent := G.extent

theorem pullback_eval {h : ℕ} (G : AffineGuard g) (R : AffineForm h) (i : Fin g → ℤ)
    (i' : Fin h → ℤ) (j' : ℤ) :
    (G.pullback R).eval (Fin.append i i') j' = G.eval i (R.eval i' j') := by
  simp only [AffineForm.eval, AffineForm.guideSum, pullback, Fin.sum_univ_add,
    Fin.append_left, Fin.append_right]
  have : ∀ k : Fin h, G.stride * R.guideStrides k * i' k =
      G.stride * (R.guideStrides k * i' k) := fun k => mul_assoc _ _ _
  simp only [this, ← Finset.mul_sum]
  ring

/-- A position of the domain of a read is live exactly when the position it reads is. A
block split `i_B = |u| i_P + i_u` of entries live where `i_x - i_B ≥ 0` gives offsets live
where `i_x - |u| i_P - i_u ≥ 0`, guided by the query and the block. -/
theorem pullback_live {h : ℕ} (G : AffineGuard g) (R : AffineForm h) (i : Fin g → ℤ)
    (i' : Fin h → ℤ) (j' : ℤ) :
    (G.pullback R).Live (Fin.append i i') j' ↔ G.Live i (R.eval i' j') := by
  simp only [Live, pullback_eval]
  rfl

/-- The read that reverses an axis of `n` positions. A selection over an axis whose first
positions are empty fills its slots from the last position back through this read. -/
def reversal (n : ℕ) : AffineForm 0 := ⟨Fin.elim0, -1, (n : ℤ) - 1⟩

theorem pullback_reversal_live (G : AffineGuard g) (n : ℕ) (i : Fin g → ℤ) (j : ℤ) :
    (G.pullback (reversal n)).Live (Fin.append i Fin.elim0) j ↔ G.Live i ((n : ℤ) - 1 - j) := by
  rw [pullback_live]
  simp [reversal, AffineForm.eval, AffineForm.guideSum]
  ring_nf

/-! ### Folding a guarded axis: the form is left on the last guide -/

/-- The guard a fold over the axis leaves on the last guide. The position of the folded
axis most favourable to the form is substituted: the first where the stride is negative and
the last otherwise. A fold returns the operation's own unit on an axis with no live
position, so the folded array is dense. The guard marks where the fold read at least one
value: where it is dead, the fold is that unit (`fold_mask_of_afterFold_dead`). -/
def afterFold (G : AffineGuard (g + 1)) (n : ℕ) : AffineGuard g where
  guideStrides := Fin.init G.guideStrides
  stride := G.guideStrides (Fin.last g)
  shift := G.shift + G.stride * (if G.stride < 0 then 0 else (n : ℤ) - 1)
  extent := G.extent

theorem afterFold_eval (G : AffineGuard (g + 1)) (n : ℕ) (i : Fin (g + 1) → ℤ) :
    (G.afterFold n).eval (Fin.init i) (i (Fin.last g)) =
      G.eval i (if G.stride < 0 then 0 else (n : ℤ) - 1) := by
  simp only [AffineForm.eval, AffineForm.guideSum, afterFold, Fin.sum_univ_castSucc, Fin.init]
  ring

/-- Where the guard a fold leaves is live, some position of the folded axis is live. This
direction holds with or without an extent, so `afterFold` never reports a value where the
fold read none. -/
theorem exists_live_of_afterFold (G : AffineGuard (g + 1)) {n : ℕ} (hn : 0 < n)
    (i : Fin (g + 1) → ℤ) (h : (G.afterFold n).Live (Fin.init i) (i (Fin.last g))) :
    ∃ j : Fin n, G.Live i j := by
  unfold Live at h
  rw [afterFold_eval] at h
  have hext : (G.afterFold n).extent = G.extent := rfl
  rw [hext] at h
  by_cases hs : G.stride < 0
  · simp only [hs, ite_true] at h
    exact ⟨⟨0, hn⟩, by simpa [Live] using h⟩
  · simp only [hs, ite_false] at h
    refine ⟨⟨n - 1, by omega⟩, ?_⟩
    have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    simpa [Live, this] using h

/-- For a guard with no extent, some position of the folded axis is live exactly when the
guard the fold leaves is live. With an extent only `exists_live_of_afterFold` holds: a
position may be live where the form at the most favourable position has passed the extent,
as `validate_guarded_axis.lean` shows by an example. -/
theorem exists_live_iff_afterFold (G : AffineGuard (g + 1)) (he : G.extent = none) {n : ℕ}
    (hn : 0 < n) (i : Fin (g + 1) → ℤ) :
    (∃ j : Fin n, G.Live i j) ↔ (G.afterFold n).Live (Fin.init i) (i (Fin.last g)) := by
  have hext : (G.afterFold n).extent = none := he
  simp only [Live, afterFold_eval, he, hext, BelowExtent, and_true]
  simp only [AffineForm.eval]
  constructor
  · rintro ⟨j, hj⟩
    have h0 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg _
    have h1 : (j : ℤ) ≤ (n : ℤ) - 1 := by have := j.isLt; omega
    split_ifs with hs
    · nlinarith
    · nlinarith
  · intro h
    split_ifs at h with hs
    · exact ⟨⟨0, hn⟩, by simpa using h⟩
    · refine ⟨⟨n - 1, by omega⟩, ?_⟩
      have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      simpa [this] using h

/-- For a guard with no extent, the fold is the operation's own unit wherever the guard the
fold leaves is dead. Under the convention that a fold of an empty axis is that unit, this is
what `afterFold` states about the folded array: a maximum is `-∞` and a sum is `0` at every
position of the guides where `afterFold` is dead. -/
theorem fold_mask_of_afterFold_dead (G : AffineGuard (g + 1)) (he : G.extent = none) {n : ℕ}
    (hn : 0 < n) (A : AssocPrimitive α) (i : Fin (g + 1) → ℤ) (x : Fin n → α)
    (hd : ¬ (G.afterFold n).Live (Fin.init i) (i (Fin.last g))) :
    A.fold (List.ofFn (G.mask i x)) = A.unit :=
  A.fold_maskBy_of_all_dead _ x fun j hj =>
    hd ((G.exists_live_iff_afterFold he hn i).1 ⟨j, hj⟩)

/-! ## The standard guards -/

/-- The causal read: slot `j` of query `q` reads token `q - j`, which exists where
`q - j ≥ 0`. -/
def causal : AffineGuard 1 := ⟨⟨fun _ => 1, -1, 0⟩, none⟩

/-- The sliding window over a sequence of `x` tokens: slot `j` of query `q` reads token
`q - j`, counting back from the current token. The form is the causal one, and the number of
slots is the size of the window axis. -/
def window (x : ℕ) : AffineGuard 1 := ⟨⟨fun _ => 1, -1, 0⟩, some x⟩

/-- The sliding window of `w` slots written forwards: slot `j` of query `q` reads token
`q + j + 1 - w`, so that the last slot is the current token. -/
def windowForward (w : ℕ) : AffineGuard 1 := ⟨⟨fun _ => 1, 1, 1 - (w : ℤ)⟩, none⟩

/-- The read of a cache compressed at ratio `a`: query `q` reaches entry `j` once it has
passed the entry's last token, `q - a j - (a - 1) ≥ 0`. -/
def compressed (a : ℤ) : AffineGuard 1 := ⟨⟨fun _ => 1, -a, 1 - a⟩, none⟩

/-- The axis live at the one position `index`, `0 ≤ j - index < 1`. -/
def pinned (index : ℤ) : AffineGuard 0 := ⟨⟨Fin.elim0, 1, -index⟩, some 1⟩

/-- A padded read: output position `j` reads input position `j - pad` of an axis of `n`
positions, so the padded axis holds a value at its middle `n` positions. -/
def padded (pad : ℤ) (n : ℕ) : AffineGuard 0 := ⟨⟨Fin.elim0, 1, -pad⟩, some n⟩

private theorem guideSum_one (F : AffineForm 1) (q : ℤ) :
    F.guideSum (fun _ => q) = F.guideStrides 0 * q := by
  simp [AffineForm.guideSum]

/-- A causal query `q` reads the slots `j ≤ q`. -/
theorem causal_live_iff (q j : ℤ) : causal.Live (fun _ => q) j ↔ j ≤ q := by
  simp only [Live, AffineForm.eval, guideSum_one, causal, BelowExtent, and_true]
  omega

/-- The live slots of a causal query `q` on an axis of `n` slots are the interval
`[0, min(n - 1, q)]`, which is `[0, q]` for a query inside the axis. -/
theorem causal_interval (n : ℕ) (q : ℤ) :
    causal.intervalLower (fun _ => q) = 0 ∧
      causal.intervalUpper n (fun _ => q) = min ((n : ℤ) - 1) q := by
  simp [intervalLower, intervalUpper, formLower, formUpper, guideSum_one, causal]

/-- A fold over the causal axis at query `q` is the fold over the first `q + 1` positions.
A causal attention sums, for each query, over the keys up to that query. -/
theorem fold_causal {n : ℕ} (A : AssocPrimitive α) (q : ℕ) (x : Fin n → α) :
    A.fold (List.ofFn (causal.mask (fun _ => (q : ℤ)) x)) =
      ((List.ofFn x).take (q + 1)).foldr A.op A.unit := by
  refine (A.fold_maskBy_interval _ x 0 (q + 1) fun j => ?_).trans (by simp)
  rw [causal_live_iff]
  omega

/-- A slot of the window of a query inside the sequence is live where `j ≤ q`: the read
`q - j` cannot pass the end of the sequence, so the extent states nothing. -/
theorem window_live_iff (x : ℕ) (q j : ℤ) (hq : q < x) (hj : 0 ≤ j) :
    (window x).Live (fun _ => q) j ↔ j ≤ q := by
  simp only [Live, AffineForm.eval, guideSum_one, window, BelowExtent]
  omega

/-- The live slots of a window of `w` slots at query `q` are the interval
`[0, min(q, w - 1)]`. The first slots of an early query hold values and its last slots hold
the unit. -/
theorem window_live_iff_le_min (x w : ℕ) (q : ℤ) (hq : q < x) (j : Fin w) :
    (window x).Live (fun _ => q) j ↔ (j : ℤ) ≤ min q ((w : ℤ) - 1) := by
  rw [window_live_iff x q j hq (Int.natCast_nonneg _)]
  have := j.isLt
  omega

/-- A fold over the window axis at query `q` is the fold over its first `min(q + 1, w)`
slots. -/
theorem fold_window {w : ℕ} (A : AssocPrimitive α) (x q : ℕ) (hq : q < x) (v : Fin w → α) :
    A.fold (List.ofFn ((window x).mask (fun _ => (q : ℤ)) v)) =
      ((List.ofFn v).take (q + 1)).foldr A.op A.unit := by
  refine (A.fold_maskBy_interval _ v 0 (q + 1) fun j => ?_).trans (by simp)
  rw [window_live_iff x q j (by exact_mod_cast hq) (Int.natCast_nonneg _)]
  omega

/-- A slot of the forward window is live where `w - 1 - q ≤ j`: the first slots of an early
query hold the unit. -/
theorem windowForward_live_iff (w : ℕ) (q j : ℤ) :
    (windowForward w).Live (fun _ => q) j ↔ (w : ℤ) - 1 - q ≤ j := by
  simp only [Live, AffineForm.eval, guideSum_one, windowForward, BelowExtent, and_true]
  omega

/-- The forward window is the backward one read in reverse. -/
theorem windowForward_live_iff_causal (w : ℕ) (q j : ℤ) :
    (windowForward w).Live (fun _ => q) j ↔ causal.Live (fun _ => q) ((w : ℤ) - 1 - j) := by
  rw [windowForward_live_iff, causal_live_iff]
  omega

/-- At ratio `a`, query `q` reaches the entries `j < (q + 1) / a`, the number of whole
blocks of `a` tokens it has passed. -/
theorem compressed_live_iff (a : ℤ) (ha : 0 < a) (q j : ℤ) :
    (compressed a).Live (fun _ => q) j ↔ j < (q + 1) / a := by
  rw [Int.lt_iff_add_one_le, Int.le_ediv_iff_mul_le ha]
  simp only [Live, AffineForm.eval, guideSum_one, compressed, BelowExtent, and_true]
  constructor <;> intro h <;> nlinarith

/-- A pinned axis is live at its index alone. -/
theorem pinned_live_iff (index : ℤ) (i : Fin 0 → ℤ) (j : ℤ) :
    (pinned index).Live i j ↔ j = index := by
  simp only [Live, AffineForm.eval, AffineForm.guideSum, pinned, BelowExtent,
    Finset.univ_eq_empty, Finset.sum_empty]
  omega

/-- A fold over a pinned axis reads the one position it is pinned at. Reading the result of
a broadcast at one index is this fold. -/
theorem fold_pinned {n : ℕ} (A : AssocPrimitive α) (index : Fin n) (i : Fin 0 → ℤ)
    (x : Fin n → α) :
    A.fold (List.ofFn ((pinned (index : ℤ)).mask i x)) = x index := by
  rw [mask, A.fold_maskBy]
  have : (List.finRange n).filter
      (fun j : Fin n => decide ((pinned (index : ℤ)).Live i (j : ℤ))) = [index] := by
    have h : ∀ j : Fin n, decide ((pinned (index : ℤ)).Live i (j : ℤ)) = (j == index) := by
      intro j
      rw [Bool.eq_iff_iff]
      simp [pinned_live_iff, Fin.ext_iff]
    simp only [h]
    rw [List.filter_beq, List.count_eq_one_of_mem (List.nodup_finRange n) (List.mem_finRange index)]
    rfl
  rw [this]
  simp [A.op_unit]

/-- A padded axis holds a value at the positions `pad ≤ j < pad + n`. -/
theorem padded_live_iff (pad : ℤ) (n : ℕ) (i : Fin 0 → ℤ) (j : ℤ) :
    (padded pad n).Live i j ↔ pad ≤ j ∧ j < pad + n := by
  simp only [Live, AffineForm.eval, AffineForm.guideSum, padded, BelowExtent,
    Finset.univ_eq_empty, Finset.sum_empty]
  omega

end AffineGuard

/-! ## Maximum and softmax: masking with `-∞` -/

section Softmax

variable {n : ℕ} {α : Type*}

/-- Writing `-∞` into the dead positions and taking the maximum over the dense axis computes
the maximum over the guarded axis. The maximum reads the unit as its own unit `⊥ = -∞`, so
the guarded form needs no fill. -/
theorem max_mask_eq_guarded [LinearOrder α] (p : Fin n → Prop) [DecidablePred p]
    (s : Fin n → α) :
    (List.ofFn (fun j => if p j then (s j : WithBot α) else ⊥)).foldr max ⊥ =
      (AssocPrimitive.max α).fold (List.ofFn (maskBy p (fun j => (s j : WithBot α)))) :=
  ((AssocPrimitive.max α).fold_maskBy_eq_fill p _).symm

/-- The maximum over a guarded axis with no live position is `-∞`, not the unit. -/
theorem max_all_dead [LinearOrder α] (p : Fin n → Prop) [DecidablePred p] (s : Fin n → α)
    (h : ∀ j, ¬ p j) :
    (AssocPrimitive.max α).fold (List.ofFn (maskBy p (fun j => (s j : WithBot α)))) = ⊥ :=
  (AssocPrimitive.max α).fold_maskBy_of_all_dead p _ h

variable {K : Type*} [DivisionRing K]

/-- An exponential extended to scores with `-∞` adjoined, by `exp(-∞) = 0`. -/
def expBot (e : α → K) : WithBot α → K
  | none => 0
  | some a => e a

/-- The scores with `-∞` written into the dead positions, the additive mask of a kernel. -/
def maskedScores (p : Fin n → Prop) [DecidablePred p] (s : Fin n → α) : Fin n → WithBot α :=
  fun j => if p j then (s j : WithBot α) else ⊥

/-- The softmax a kernel computes on a row with a live position: `-∞` at the dead positions,
the exponential, and a division by the sum over the dense axis. On a row with no live
position the denominator is `0` (`maskedDenominator_of_all_dead`). Division by zero is `0`
in a division ring, so this definition gives `0` there, where a floating-point kernel gives
`NaN`. -/
def maskedSoftmax (e : α → K) (p : Fin n → Prop) [DecidablePred p] (s : Fin n → α) :
    Fin n → K :=
  fun j => expBot e (maskedScores p s j) / ∑ k, expBot e (maskedScores p s k)

/-- The denominator of the guarded softmax: the exponential fixes the unit and the sum
skips it. -/
def guardedDenominator (e : α → K) (p : Fin n → Prop) [DecidablePred p] (s : Fin n → α) :
    K :=
  (AssocPrimitive.sum K).fold (List.ofFn fun j => WithUnit.pointwise e (maskBy p s j))

/-- The softmax over a guarded axis: the exponential and the division are elementwise, so
they fix the unit, and the denominator is a fold, so it skips the unit. -/
def guardedSoftmax (e : α → K) (p : Fin n → Prop) [DecidablePred p] (s : Fin n → α) :
    Fin n → WithUnit K :=
  fun j => WithUnit.pointwise (· / guardedDenominator e p s) (WithUnit.pointwise e (maskBy p s j))

/-- The two denominators agree: summing `exp` over the scores masked with `-∞` is the sum
over the live positions. -/
theorem guardedDenominator_eq (e : α → K) (p : Fin n → Prop) [DecidablePred p]
    (s : Fin n → α) :
    guardedDenominator e p s = ∑ k, expBot e (maskedScores p s k) := by
  rw [guardedDenominator, AssocPrimitive.sum_fold_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : p j <;> simp [h, maskedScores, expBot, WithUnit.pointwise, WithUnit.value,
    WithUnit.unit, WithUnit.fill]

/-- The guarded softmax is the softmax of the live positions alone. -/
theorem guardedSoftmax_eq_maskBy (e : α → K) (p : Fin n → Prop) [DecidablePred p]
    (s : Fin n → α) :
    guardedSoftmax e p s = maskBy p (fun j => e (s j) / ∑ k ∈ liveSetBy p, e (s k)) := by
  have hd : guardedDenominator e p s = ∑ k ∈ liveSetBy p, e (s k) := by
    rw [guardedDenominator, pointwise_maskBy, AssocPrimitive.sum_fold_maskBy]
    rfl
  funext j
  by_cases h : p j <;> simp [guardedSoftmax, h, hd]

/-- On a row with no live position the denominator of the masked softmax is `0`. -/
theorem maskedDenominator_of_all_dead (e : α → K) (p : Fin n → Prop) [DecidablePred p]
    (s : Fin n → α) (h : ∀ j, ¬ p j) : ∑ k, expBot e (maskedScores p s k) = 0 := by
  simp [maskedScores, h, expBot]

/-- On a row with no live position the masked softmax of this file is `0` at every position,
by the convention `0 / 0 = 0`. A floating-point kernel gives `NaN` on such a row, so the
agreement of `softmax_mask_eq_guarded` says nothing about a kernel there. -/
theorem maskedSoftmax_of_all_dead (e : α → K) (p : Fin n → Prop) [DecidablePred p]
    (s : Fin n → α) (h : ∀ j, ¬ p j) (j : Fin n) : maskedSoftmax e p s j = 0 := by
  simp [maskedSoftmax, maskedScores, h, expBot]

/-- Masking with `-∞` before a softmax agrees with the guarded softmax. At a live position
the two hold the same value. At a dead position the masked form holds `0` and the guarded
form holds the unit, which a later sum reads as `0`. On a row with no live position both
sides are `0` only because division by zero is `0` in a division ring
(`maskedSoftmax_of_all_dead`), so the statement matches a kernel on the rows that have a
live position. -/
theorem softmax_mask_eq_guarded (e : α → K) (p : Fin n → Prop) [DecidablePred p]
    (s : Fin n → α) (j : Fin n) :
    WithUnit.fill 0 (guardedSoftmax e p s j) = maskedSoftmax e p s j := by
  rw [maskedSoftmax, ← guardedDenominator_eq]
  by_cases h : p j <;> simp [guardedSoftmax, h, maskedScores, expBot]

/-- At a live position the guarded softmax holds the value the kernel computes. -/
theorem guardedSoftmax_of_live (e : α → K) (p : Fin n → Prop) [DecidablePred p]
    (s : Fin n → α) {j : Fin n} (h : p j) :
    guardedSoftmax e p s j = WithUnit.value (maskedSoftmax e p s j) := by
  rw [maskedSoftmax, ← guardedDenominator_eq]
  simp [guardedSoftmax, h, maskedScores, expBot]

/-- At a dead position the guarded softmax holds the unit and the kernel holds `0`. -/
theorem softmax_of_dead (e : α → K) (p : Fin n → Prop) [DecidablePred p]
    (s : Fin n → α) {j : Fin n} (h : ¬ p j) :
    guardedSoftmax e p s j = WithUnit.unit ∧ maskedSoftmax e p s j = 0 := by
  simp [guardedSoftmax, maskedSoftmax, h, maskedScores, expBot]

/-- The causal softmax over real scores: the additive mask `-∞` above the diagonal agrees
with the guarded form, row by row. Every row `q` of a causal mask has the live position `0`,
so the case of a zero denominator does not arise for a row inside the axis. -/
theorem causal_softmax_real {m : ℕ} (s : Fin m → Fin n → ℝ) (q : Fin m) (j : Fin n) :
    WithUnit.fill 0
        (guardedSoftmax Real.exp (fun j : Fin n => AffineGuard.causal.Live (fun _ => (q : ℤ)) j)
          (s q) j) =
      maskedSoftmax Real.exp (fun j : Fin n => (j : ℤ) ≤ (q : ℤ)) (s q) j := by
  rw [softmax_mask_eq_guarded]
  simp only [maskedSoftmax, maskedScores, AffineGuard.causal_live_iff]

end Softmax

/-! ## The guarded axis as an object -/

/-- A guarded axis: an axis, the axes that guide it and the affine guard that states which
of its positions hold a value at each position of the guides. It is the diagram library's
axis printed `w|x`, the letter of the axis, a bar and the letters of the guides. -/
structure GuardedAxis (Axis : Type*) [AxisSize Axis] where
  parent : Axis
  guides : List Axis
  guard : AffineGuard guides.length

namespace GuardedAxis

variable {Axis : Type*} [AxisSize Axis] {α : Type*}

/-- The number of positions of the axis. -/
abbrev size (a : GuardedAxis Axis) : ℕ := AxisSize.size a.parent

/-- The live positions at positions `i` of the guides. -/
def liveSet (a : GuardedAxis Axis) (i : Fin a.guides.length → ℤ) : Finset (Fin a.size) :=
  a.guard.liveSet a.size i

/-- An array over the guarded axis at positions `i` of the guides. -/
def mask (a : GuardedAxis Axis) (i : Fin a.guides.length → ℤ) (x : Fin a.size → α) :
    Fin a.size → WithUnit α :=
  a.guard.mask i x

/-- The sparse axis a guarded axis is at positions `i` of its guides. Its activity is the
number of live positions, which varies with `i`, as the activity of a sparse axis may vary
with the slice. -/
def toSparseAxis (a : GuardedAxis Axis) (i : Fin a.guides.length → ℤ) : SparseAxis Axis where
  parent := a.parent
  activity := (a.liveSet i).card
  activity_le := by simpa using Finset.card_le_univ (a.liveSet i)

/-- The selection that populates the sparse axis. It is computed from the guard, so no
operator has to produce it and no wire has to carry it. -/
def selection (a : GuardedAxis Axis) (i : Fin a.guides.length → ℤ) :
    (a.toSparseAxis i).Population :=
  liveSelection fun j : Fin a.size => a.guard.Live i j

/-- An array over the guarded axis is the scatter of its live positions by the selection of
the guard. -/
theorem scatter_gather (a : GuardedAxis Axis) (i : Fin a.guides.length → ℤ)
    (x : Fin a.size → α) :
    (a.selection i).scatter ((a.selection i).gather x) = a.mask i x :=
  liveSelection_scatter_gather _ x

/-- A fold over the guarded axis is the fold of the values at its live positions. -/
theorem fold_mask (a : GuardedAxis Axis) (A : AssocPrimitive α)
    (i : Fin a.guides.length → ℤ) (x : Fin a.size → α) :
    A.fold (List.ofFn (a.mask i x)) =
      (((List.finRange a.size).filter
        (fun j : Fin a.size => decide (a.guard.Live i j))).map x).foldr A.op A.unit :=
  A.fold_maskBy _ x

end GuardedAxis

end LeanNCD
