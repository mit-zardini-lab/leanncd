/-
Written by Claude Opus 5.5, effort default, 2026-12-01.
-/
import advanced_axis_dynamics.UniversalUnit

/-!
# The unit of an associative primitive

The paper states two laws for the associative unit `𝕌`: an elementwise map fixes it,
`f(𝕌) = 𝕌`, and an associative operation sends it to its null result, `a([𝕌]) = a([])`.
This module checks the reading of the second law in which each associative primitive is a
monoid with its own unit `e_a` (`0` for a sum, `1` for a product, `⊥ = -∞` for a maximum), and
its fold drops every `𝕌` before folding. The null result `a([])` is then `e_a`, not `𝕌`.

The module states the reading as `AssocPrimitive`, shows it agrees with
`LeanNCD.FoldOperation.fold`, and proves:

* `fold_nil` and `fold_replicate_unit`: `a([]) = a([𝕌, …, 𝕌]) = e_a`;
* `fold_ignores_unit`: `a([x, 𝕌, y]) = a([x, y])`;
* `fold_append`: a fold over a split axis is the operation of the two folds, so the fold is
  a monoid homomorphism from lists of `ℝ ⊕ 𝕌` under concatenation;
* `fold_eq_fill`: the fold equals the kernel's reading, which writes `e_a` into each empty
  position.

It also states the rejected reading, `foldAdjoined`, in which `𝕌` is adjoined as the unit of
the operation and an empty fold returns `𝕌`. The two readings agree on every list holding at
least one value (`foldAdjoined_eq_value_fold`) and differ exactly on the lists holding none
(`foldAdjoined_of_no_value`): there the rejected reading returns `𝕌`, which contradicts
`sum([𝕌]) = 0`.
-/

namespace LeanNCD

universe u

/-- An associative primitive: an associative operation with a two-sided unit, its own `e_a`. -/
structure AssocPrimitive (α : Type u) where
  op : α → α → α
  unit : α
  assoc : ∀ a b c, op (op a b) c = op a (op b c)
  unit_op : ∀ a, op unit a = a
  op_unit : ∀ a, op a unit = a

namespace AssocPrimitive

variable {α : Type u} (A : AssocPrimitive α)

/-- The fold of an axis whose positions may hold `𝕌`: drop every `𝕌`, then fold with the
operation from its own unit. -/
def fold (l : List (WithUnit α)) : α := (l.filterMap id).foldr A.op A.unit

/-- The primitive as leanncd's `FoldOperation`, which keeps only the left unit law. -/
def toFoldOperation : FoldOperation α := ⟨A.op, A.unit, A.unit_op⟩

/-- The fold is leanncd's `FoldOperation.fold`. -/
theorem fold_eq_foldOperation (l : List (WithUnit α)) :
    A.fold l = A.toFoldOperation.fold l := rfl

/-- The null result: the empty fold is the operation's own unit. -/
@[simp] theorem fold_nil : A.fold [] = A.unit := rfl

/-- A fold of positions that all hold `𝕌` is the null result, `a([𝕌, …, 𝕌]) = a([]) = e_a`. -/
theorem fold_replicate_unit (n : ℕ) :
    A.fold (List.replicate n WithUnit.unit) = A.unit := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [fold, List.replicate_succ, WithUnit.unit]

/-- The law of the paper, `a([𝕌]) = a([])`. -/
theorem fold_unit_eq_fold_nil : A.fold [WithUnit.unit] = A.fold [] :=
  A.fold_replicate_unit 1

/-- `𝕌` at any position is the same as nothing at that position. -/
theorem fold_ignores_unit (l₁ l₂ : List (WithUnit α)) :
    A.fold (l₁ ++ WithUnit.unit :: l₂) = A.fold (l₁ ++ l₂) :=
  A.toFoldOperation.fold_ignores_unit l₁ l₂

theorem foldr_append (l₁ l₂ : List α) :
    (l₁ ++ l₂).foldr A.op A.unit = A.op (l₁.foldr A.op A.unit) (l₂.foldr A.op A.unit) := by
  induction l₁ with
  | nil => simp [A.unit_op]
  | cons a l ih => simp [ih, A.assoc]

/-- A fold over a split axis is the operation of the folds of the two parts. With
`fold_nil`, the fold is a monoid homomorphism out of lists under concatenation, which is
what licenses chunked and tree-shaped reductions. -/
theorem fold_append (l₁ l₂ : List (WithUnit α)) :
    A.fold (l₁ ++ l₂) = A.op (A.fold l₁) (A.fold l₂) := by
  unfold fold
  rw [List.filterMap_append]
  exact A.foldr_append _ _

/-- The kernel's reading: writing `e_a` into each empty position computes the same fold. -/
theorem fold_eq_fill (l : List (WithUnit α)) :
    A.fold l = (l.map (WithUnit.fill A.unit)).foldr A.op A.unit :=
  A.toFoldOperation.fold_eq_fill l

/-! ## The rejected reading: `𝕌` as the unit of the operation -/

/-- The operation extended to `WithUnit α` with `𝕌` adjoined as its unit. -/
def opAdjoined : WithUnit α → WithUnit α → WithUnit α
  | none, y => y
  | some a, none => some a
  | some a, some b => some (A.op a b)

/-- The fold in which `𝕌` is the unit of the operation, so that an empty fold returns `𝕌`. -/
def foldAdjoined (l : List (WithUnit α)) : WithUnit α := l.foldr A.opAdjoined none

/-- On a list holding no value, the rejected reading returns `𝕌`. -/
theorem foldAdjoined_of_no_value (l : List (WithUnit α)) (h : l.filterMap id = []) :
    A.foldAdjoined l = WithUnit.unit := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x with
    | none =>
      have h' : l.filterMap id = [] := by simpa using h
      exact ih h'
    | some a => simp at h

/-- On a list holding at least one value, the two readings agree. -/
theorem foldAdjoined_eq_value_fold (l : List (WithUnit α)) (h : l.filterMap id ≠ []) :
    A.foldAdjoined l = WithUnit.value (A.fold l) := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    cases x with
    | none =>
      have h' : l.filterMap id ≠ [] := by simpa using h
      exact ih h'
    | some a =>
      by_cases hl : l.filterMap id = []
      · have h1 := A.foldAdjoined_of_no_value l hl
        have hf : A.fold l = A.unit := by unfold fold; rw [hl]; rfl
        show A.opAdjoined (some a) (A.foldAdjoined l) = WithUnit.value (A.op a (A.fold l))
        rw [h1, hf, A.op_unit]; rfl
      · have h2 := ih hl
        show A.opAdjoined (some a) (A.foldAdjoined l) = WithUnit.value (A.op a (A.fold l))
        rw [h2]; rfl

/-- The readings differ on `[𝕌]`: the rejected one gives `𝕌` where the paper's law asks for
the null result `e_a`. -/
theorem foldAdjoined_unit_ne :
    A.foldAdjoined [WithUnit.unit] ≠ WithUnit.value (A.fold [WithUnit.unit]) := by
  simp [foldAdjoined, opAdjoined, WithUnit.unit, WithUnit.value]

end AssocPrimitive

/-! ## The primitives `sum`, `prod` and `max` -/

/-- A sum, with unit `0`. -/
def AssocPrimitive.sum (α : Type u) [AddMonoid α] : AssocPrimitive α :=
  ⟨(· + ·), 0, add_assoc, zero_add, add_zero⟩

/-- A product, with unit `1`. -/
def AssocPrimitive.prod (α : Type u) [Monoid α] : AssocPrimitive α :=
  ⟨(· * ·), 1, mul_assoc, one_mul, mul_one⟩

/-- A maximum, on the carrier with `⊥ = -∞` adjoined, with unit `⊥`. -/
def AssocPrimitive.max (α : Type u) [LinearOrder α] : AssocPrimitive (WithBot α) :=
  ⟨Max.max, ⊥, max_assoc, fun _ => max_eq_right bot_le, fun _ => max_eq_left bot_le⟩

/-- `sum([a, b]) = a + b`. -/
theorem AssocPrimitive.sum_pair {α : Type u} [AddMonoid α] (a b : α) :
    (AssocPrimitive.sum α).fold [WithUnit.value a, WithUnit.value b] = a + b := by
  simp [AssocPrimitive.fold, AssocPrimitive.sum, WithUnit.value, add_zero]

/-- `sum([𝕌]) = 0`. -/
theorem AssocPrimitive.sum_unit {α : Type u} [AddMonoid α] : (AssocPrimitive.sum α).fold [WithUnit.unit] = 0 := rfl

/-- `prod([𝕌]) = 1`. -/
theorem AssocPrimitive.prod_unit {α : Type u} [Monoid α] : (AssocPrimitive.prod α).fold [WithUnit.unit] = 1 := rfl

/-- `max([𝕌]) = -∞`. -/
theorem AssocPrimitive.max_unit {α : Type u} [LinearOrder α] : (AssocPrimitive.max α).fold [WithUnit.unit] = ⊥ := rfl

/-- An elementwise map fixes `𝕌`, the first law. -/
theorem elementwise_fixes_unit {α β : Type u} (f : α → β) :
    WithUnit.pointwise f WithUnit.unit = WithUnit.unit := rfl

/-- The two laws together: a sum of positions all mapped elementwise from `𝕌` is `0`,
not `f(0)` and not `𝕌`. -/
theorem AssocPrimitive.sum_after_elementwise_units {α : Type u} [AddMonoid α] (f : α → α) (n : ℕ) :
    (AssocPrimitive.sum α).fold ((List.replicate n WithUnit.unit).map (WithUnit.pointwise f)) = 0 := by
  rw [List.map_replicate]
  exact (AssocPrimitive.sum α).fold_replicate_unit n

example : (AssocPrimitive.sum ℤ).fold [WithUnit.value 2, WithUnit.unit, WithUnit.value 3] = 5 := by decide
example : (AssocPrimitive.max ℤ).fold [WithUnit.unit, WithUnit.unit] = ⊥ := rfl
example : (AssocPrimitive.sum ℤ).foldAdjoined [WithUnit.unit] = WithUnit.unit := rfl

end LeanNCD
