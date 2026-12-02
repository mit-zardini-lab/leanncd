/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import algebra.SymmetricAction
import algebra.LiftFin

/-!
# Bijections and injections of Fin acting on a lift

*Weaves, Wires, and Morphisms* defines the reindexing morphism $[X; \eta]$ of a morphism
$\eta$ of the indexing category (`deep_sections/3StrideBroadcasted_pure.tex`, Definition
"Batch Lifting and Reindexing Morphisms"). With Fin as the indexing category, this file makes
the bijections of `Fin n` act on the lift $[X; n]$ of `algebra/Lift.lean` in every symmetric
monoidal category, and the injections act in every semicartesian symmetric monoidal category.

## Main results

- `symmetricReindexing` proves `SymmetricReindexingConjecture C` of `algebra/LiftFin.lean`
  for every symmetric monoidal category `C`, with the action `liftPerm`.
- `lift_equivariant_of_symmetric` states that the bijections act functorially on the lift
  in every symmetric monoidal category and that the action commutes with the lift of every
  morphism. `lift_liftPerm` is the equivariance for one bijection.
- `injectiveReindexing` proves `InjectiveReindexingConjecture C` of `algebra/LiftFin.lean`
  for every semicartesian symmetric monoidal category `C`, with the action `liftInj`.
- `InjectiveReindexingStrong` adds to `InjectiveReindexingConjecture` the clause that an
  injection extended by a kept last position acts as the injection whiskered by `X`, which an
  audit found missing. `injectiveReindexingStrong` proves it.
- `liftInj_thinning` states that a thinning acts by `Thinning.reindexMono`.

## The construction

The lift is nested to the left, $(\cdots(I \otimes X) \otimes \cdots) \otimes X$, and the
ordered product `finTensor` of `para/algebra/FinRearrangement.lean` is nested to the right.
`liftReverse` identifies the two with braidings and reverses the positions. A bijection `σ`
of the lift therefore acts as the rearrangement `permuteTensor (revConj σ)` of
`algebra/SymmetricAction.lean`, and an injection `φ` acts as `injectTensor toUnit (revEmb φ)`.
The naturality of each component is the equivariance of lifting.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe v u

section Symmetric

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-! ## Reversing the positions of a lift -/

/-- The isomorphism from the lift $[X; n]$ to the ordered product of `n` copies of $X$. It
braids the last copy of $X$ to the front, so position `i` of the lift is position
`n - 1 - i` of the product. -/
def liftReverse : (n : ℕ) → (X : C) → (liftFunctor C n).obj X ≅ finTensor (fun _ : Fin n => X)
  | 0, _ => Iso.refl _
  | n + 1, X => β_ ((liftFunctor C n).obj X) X ≪≫ whiskerLeftIso X (liftReverse n X)

/-- The reversal of the positions is natural: it carries the lift of `f` to the ordered
product of copies of `f`. -/
@[reassoc]
lemma liftReverse_natural : (n : ℕ) → {X Y : C} → (f : X ⟶ Y) →
    lift n f ≫ (liftReverse n Y).hom = (liftReverse n X).hom ≫ finTensorMap (fun _ => f)
  | 0, _, _, _ => rfl
  | n + 1, X, Y, f => by
    change (lift n f ⊗ₘ f) ≫ ((β_ _ Y).hom ≫ (Y ◁ (liftReverse n Y).hom)) =
      ((β_ _ X).hom ≫ (X ◁ (liftReverse n X).hom)) ≫ (f ⊗ₘ finTensorMap (fun _ : Fin n => f))
    rw [BraidedCategory.braiding_naturality_assoc, ← id_tensorHom Y, tensorHom_comp_tensorHom,
      Category.comp_id, liftReverse_natural n f, tensorHom_comp_right, Category.assoc]

/-- The inverse of the reversal carries the ordered product of copies of `f` to the lift of
`f`. -/
@[reassoc]
lemma liftReverse_inv_natural (n : ℕ) {X Y : C} (f : X ⟶ Y) :
    finTensorMap (fun _ => f) ≫ (liftReverse n Y).inv = (liftReverse n X).inv ≫ lift n f := by
  rw [Iso.eq_inv_comp, ← liftReverse_natural_assoc, Iso.hom_inv_id, Category.comp_id]

/-- The bijection `σ` read through the reversal of the positions. -/
def revConj {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  (Fin.revPerm.trans σ).trans Fin.revPerm

/-- The bijection `revConj σ` sends `j` to the reversal of `σ` at the reversal of `j`. -/
@[simp] lemma revConj_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    revConj σ j = (σ j.rev).rev := rfl

/-- The rearrangement of a constant family commutes with the product of copies of a
morphism. -/
@[reassoc]
lemma permuteTensor_const_natural {n : ℕ} (π : Equiv.Perm (Fin n)) {X Y : C} (f : X ⟶ Y) :
    finTensorMap (fun _ : Fin n => f) ≫ permuteTensor π (fun _ => 𝟙 Y) =
      permuteTensor π (fun _ => 𝟙 X) ≫ finTensorMap (fun _ : Fin n => f) := by
  rw [finTensorMap_permuteTensor, permuteTensor_finTensorMap]
  simp

private lemma permuteTensor_const_eq_id {n : ℕ} (π : Equiv.Perm (Fin n)) (h : ∀ j, π j = j)
    (X : C) :
    permuteTensor π (fun _ => 𝟙 X) = 𝟙 (finTensor (fun _ : Fin n => X)) := by
  refine (permuteTensor_congr π (Equiv.refl _) h _).trans
    ((permuteTensor_refl (A := fun _ => X) (B := fun _ => X) _).trans ?_)
  simp only [eqToHom_refl, Category.id_comp]
  exact finTensorMap_id _

/-! ## The action of the bijections -/

/-- The component at $X$ of the action of the bijection `σ` on the lift $[X; n]$. -/
def liftPermApp (n : ℕ) (σ : Equiv.Perm (Fin n)) (X : C) :
    (liftFunctor C n).obj X ⟶ (liftFunctor C n).obj X :=
  (liftReverse n X).hom ≫ permuteTensor (revConj σ) (fun _ => 𝟙 X) ≫ (liftReverse n X).inv

/-- The action of a bijection `σ` of `Fin n` on the lift over `n`, as a natural automorphism.
Output position `j` of the lift reads input position `σ j`, which is the convention of
`reindex σ` in `algebra/LiftFin.lean`. The construction conjugates by `liftReverse`, which
sends position `i` of the lift to position `n - 1 - i` of the ordered product. Between the two
reversals it applies `permuteTensor (revConj σ)`, whose output position `n - 1 - j` reads input
position `n - 1 - σ j`.

The clauses of `SymmetricReindexingConjecture` determine the action. The exchange of two
adjacent positions is `swapLastTwo` extended by `permExtendLast`, so the clauses fix its
image, and the adjacent exchanges generate the bijections. In a cartesian monoidal category
the action is therefore `reindexNatTrans σ`, which satisfies the same clauses by
`symmetricReindexing_of_cartesian`. This file does not formalize the uniqueness or the
agreement. -/
def liftPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) : liftFunctor C n ⟶ liftFunctor C n where
  app X := liftPermApp n σ X
  naturality X Y f := by
    simp only [liftPermApp]
    rw [liftReverse_natural_assoc, permuteTensor_const_natural_assoc, liftReverse_inv_natural,
      Category.assoc, Category.assoc]

/-- The identity bijection acts by the identity. -/
lemma liftPerm_one (n : ℕ) : liftPerm (C := C) n 1 = 𝟙 _ := by
  ext X
  change liftPermApp n 1 X = 𝟙 _
  rw [liftPermApp, permuteTensor_const_eq_id _ (fun j => by simp), Category.id_comp,
    Iso.hom_inv_id]

/-- The action is functorial: the product `σ * τ` acts as `σ` followed by `τ`. -/
lemma liftPerm_mul (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    liftPerm (C := C) n (σ * τ) = liftPerm n σ ≫ liftPerm n τ := by
  ext X
  change liftPermApp n (σ * τ) X = liftPermApp n σ X ≫ liftPermApp n τ X
  simp only [liftPermApp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (permuteTensor_comp (revConj σ) (revConj τ) (A := fun _ => X) (B := fun _ => X)
    (C := fun _ => X) (fun _ => 𝟙 X) (fun _ => 𝟙 X)),
    permuteTensor_congr (revConj (σ * τ)) ((revConj τ).trans (revConj σ)) (fun j => by simp)]
  simp

private lemma revConj_permExtendLast {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin (n + 1)) :
    revConj (permExtendLast σ) j = equivExtendZero (revConj σ) j := by
  induction j using Fin.cases with
  | zero => simp [permExtendLast]
  | succ j => simp [permExtendLast, Fin.rev_succ, Fin.rev_castSucc]

/-- A bijection that fixes the last position acts as its restriction whiskered by `X`. -/
lemma liftPerm_permExtendLast (n : ℕ) (σ : Equiv.Perm (Fin n)) (X : C) :
    (liftPerm (n + 1) (permExtendLast σ)).app X = (liftPerm n σ).app X ▷ X := by
  change liftPermApp (n + 1) (permExtendLast σ) X = liftPermApp n σ X ▷ X
  rw [liftPermApp, permuteTensor_congr _ (equivExtendZero (revConj σ))
    (revConj_permExtendLast σ)]
  simp only [eqToHom_refl, Category.id_comp]
  rw [permuteTensor_equivExtendZero]
  change ((β_ _ X).hom ≫ (X ◁ (liftReverse n X).hom)) ≫
      (𝟙 X ⊗ₘ permuteTensor (revConj σ) (fun _ => 𝟙 X)) ≫
      ((X ◁ (liftReverse n X).inv) ≫ (β_ _ X).inv) = liftPermApp n σ X ▷ X
  rw [id_tensorHom]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

/-- The bijection of `Fin (n + 2)` that exchanges the first two positions. -/
def swapFront (n : ℕ) : Equiv.Perm (Fin (n + 2)) where
  toFun i := Fin.cases (Fin.succ 0) (fun j => Fin.cases 0 (fun k => k.succ.succ) j) i
  invFun i := Fin.cases (Fin.succ 0) (fun j => Fin.cases 0 (fun k => k.succ.succ) j) i
  left_inv i := by
    induction i using Fin.cases with
    | zero => rfl
    | succ j => induction j using Fin.cases <;> rfl
  right_inv i := by
    induction i using Fin.cases with
    | zero => rfl
    | succ j => induction j using Fin.cases <;> rfl

omit [SymmetricCategory C] in
private lemma finTensorMap_eqToHom {n : ℕ} {A A' : Fin n → C} (h : ∀ j, A j = A' j) :
    finTensorMap (fun j => eqToHom (h j)) = eqToHom (congrArg finTensor (funext h)) := by
  obtain rfl : A = A' := funext h
  simp

private lemma permuteTensor_swapFront (n : ℕ) (X : C) :
    permuteTensor (swapFront n) (A := fun _ => X) (B := fun _ => X) (fun _ => 𝟙 X) =
      (frontSwap X X (finTensor (fun _ : Fin n => X)) :
        finTensor (fun _ : Fin (n + 2) => X) ⟶ finTensor (fun _ : Fin (n + 2) => X)) := by
  refine (permuteTensor_succ _ _).trans ?_
  have hψ : ∀ j, equivRemove (swapFront n) 0 j = Equiv.refl _ j := by
    intro j
    apply equivRemove_eq
    induction j using Fin.cases <;> rfl
  have hA : ∀ j, removeAt (swapFront n 0) (fun _ : Fin (n + 2) => X) j = X := fun j => by
    rw [removeAt_apply]
  rw [permuteTensor_congr _ _ hψ]
  erw [permuteTensor_refl]
  have key : ∀ f : (∀ j, removeAt ((swapFront n) 0) (fun _ : Fin (n + 2) => X) j ⟶ X),
      (∀ j, f j = eqToHom (hA j)) → finTensorMap f = eqToHom (congrArg finTensor (funext hA)) :=
    fun f hf => (congrArg finTensorMap (funext hf)).trans (finTensorMap_eqToHom hA)
  erw [key _ (fun j => by
    simp only [Equiv.refl_apply, Category.comp_id]; exact eqToHom_trans _ _)]
  rw [id_tensorHom, whiskerLeft_eqToHom]
  change ((X ◁ 𝟙 _) ≫ frontSwap X X _) ≫ eqToHom _ = _
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
  erw [eqToHom_refl, Category.comp_id]

private lemma revConj_swapLastTwo (n : ℕ) (j : Fin (n + 2)) :
    revConj (swapLastTwo n) j = swapFront n j := by
  induction j using Fin.cases with
  | zero => simp [swapLastTwo, swapFront, Fin.rev_castSucc]
  | succ j =>
    induction j using Fin.cases with
    | zero =>
      have h : (Fin.succ 0 : Fin (n + 2)).rev = (Fin.last n).castSucc := by
        ext
        simp [Fin.val_rev]
      change (swapLastTwo n (Fin.succ 0 : Fin (n + 2)).rev).rev = 0
      rw [h]
      simp [swapLastTwo]
    | succ k =>
      have h₁ : (k.rev.castSucc.castSucc : Fin (n + 2)) ≠ Fin.last (n + 1) :=
        Fin.ne_of_lt (Fin.castSucc_lt_last _)
      have h₂ : (k.rev.castSucc.castSucc : Fin (n + 2)) ≠ (Fin.last n).castSucc :=
        fun h => (Fin.castSucc_lt_last k.rev).ne (Fin.castSucc_injective _ h)
      simp [swapLastTwo, swapFront, Fin.rev_succ, Fin.rev_castSucc,
        Equiv.swap_apply_of_ne_of_ne h₁ h₂]

private lemma braid_core (L X : C) :
    (β_ (L ⊗ X) X).hom ≫ (X ◁ (β_ L X).hom) ≫ frontSwap X X L =
      (α_ L X X).hom ≫ (L ◁ (β_ X X).hom) ≫ (α_ L X X).inv ≫ (β_ (L ⊗ X) X).hom ≫
        (X ◁ (β_ L X).hom) := by
  rw [BraidedCategory.braiding_tensor_left_hom]
  simp only [frontSwap, Category.assoc]
  rw [BraidedCategory.yang_baxter, ← MonoidalCategory.whiskerLeft_comp_assoc,
    SymmetricCategory.symmetry, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  simp only [Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, SymmetricCategory.symmetry,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc]

/-- The exchange of the last two positions acts by the braiding of the last two copies of
`X`. -/
lemma liftPerm_swapLastTwo (n : ℕ) (X : C) :
    (liftPerm (n + 2) (swapLastTwo n)).app X =
      (α_ ((liftFunctor C n).obj X) X X).hom ≫ ((liftFunctor C n).obj X ◁ (β_ X X).hom) ≫
        (α_ ((liftFunctor C n).obj X) X X).inv := by
  change liftPermApp (n + 2) (swapLastTwo n) X = _
  rw [liftPermApp, permuteTensor_congr _ (swapFront n) (revConj_swapLastTwo n)]
  simp only [eqToHom_refl, Category.id_comp]
  rw [permuteTensor_swapFront]
  change ((β_ ((liftFunctor C n).obj X ⊗ X) X).hom ≫
      (X ◁ ((β_ ((liftFunctor C n).obj X) X).hom ≫ (X ◁ (liftReverse n X).hom)))) ≫
      frontSwap X X (finTensor (fun _ : Fin n => X)) ≫
      ((X ◁ ((X ◁ (liftReverse n X).inv) ≫ (β_ ((liftFunctor C n).obj X) X).inv)) ≫
        (β_ ((liftFunctor C n).obj X ⊗ X) X).inv) = _
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [← frontSwap_whiskerLeft_whiskerLeft_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp, reassoc_of% braid_core]
  simp

/-- The bijections of Fin act on the lift in every symmetric monoidal category, with the
clauses of `SymmetricReindexingConjecture`. -/
theorem symmetricReindexing : SymmetricReindexingConjecture C :=
  ⟨fun n σ => liftPerm n σ, liftPerm_one, liftPerm_mul, liftPerm_permExtendLast,
    liftPerm_swapLastTwo⟩

/-- Lifting is equivariant under the bijections of Fin in every symmetric monoidal category:
permuting the positions of the axis commutes with the lift of every morphism,
$[f; n] ; \sigma_Y = \sigma_X ; [f; n]$. -/
theorem lift_liftPerm (n : ℕ) (σ : Equiv.Perm (Fin n)) {X Y : C} (f : X ⟶ Y) :
    lift n f ≫ (liftPerm n σ).app Y = (liftPerm n σ).app X ≫ lift n f :=
  (liftPerm n σ).naturality f

/-- In every symmetric monoidal category the bijections of Fin act functorially on the lift,
and the action commutes with the lift of every morphism. -/
theorem lift_equivariant_of_symmetric (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] :
    ∃ act : ∀ n : ℕ, Equiv.Perm (Fin n) → (liftFunctor C n ⟶ liftFunctor C n),
      (∀ n (σ τ : Equiv.Perm (Fin n)), act n (σ * τ) = act n σ ≫ act n τ) ∧
      ∀ n (σ : Equiv.Perm (Fin n)) {X Y : C} (f : X ⟶ Y),
        lift n f ≫ (act n σ).app Y = (act n σ).app X ≫ lift n f :=
  ⟨fun n σ => liftPerm n σ, liftPerm_mul, fun n σ _ _ f => lift_liftPerm n σ f⟩

end Symmetric

section Injective

/-! ## The action of the injections -/

/-- The injection `φ` read through the reversal of the positions. -/
def revEmb {m n : ℕ} (φ : Fin m ↪ Fin n) : Fin m ↪ Fin n :=
  (Fin.revPerm.toEmbedding.trans φ).trans Fin.revPerm.toEmbedding

/-- The injection `revEmb φ` sends `j` to the reversal of `φ` at the reversal of `j`. -/
@[simp] lemma revEmb_apply {m n : ℕ} (φ : Fin m ↪ Fin n) (j : Fin m) :
    revEmb φ j = (φ j.rev).rev := rfl

/-- The injection `φ` extended by a kept last position, the last position going to the last. -/
def embExtendLast {m n : ℕ} (φ : Fin m ↪ Fin n) : Fin (m + 1) ↪ Fin (n + 1) where
  toFun i := Fin.lastCases (Fin.last n) (fun j => (φ j).castSucc) i
  inj' i i' h := by
    induction i using Fin.lastCases with
    | last =>
      induction i' using Fin.lastCases with
      | last => rfl
      | cast j' =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h (Fin.castSucc_lt_last _).ne'
    | cast j =>
      induction i' using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
        exact absurd h (Fin.castSucc_lt_last _).ne
      | cast j' => simpa using h

/-- The injection `embExtendLast φ` sends the last position to the last. -/
@[simp] lemma embExtendLast_last {m n : ℕ} (φ : Fin m ↪ Fin n) :
    embExtendLast φ (Fin.last m) = Fin.last n := by
  change Fin.lastCases (motive := fun _ => Fin (n + 1)) (Fin.last n) (fun j => (φ j).castSucc)
    (Fin.last m) = _
  simp

/-- The injection `embExtendLast φ` acts as `φ` on the positions before the last. -/
@[simp] lemma embExtendLast_castSucc {m n : ℕ} (φ : Fin m ↪ Fin n) (j : Fin m) :
    embExtendLast φ j.castSucc = (φ j).castSucc := by
  change Fin.lastCases (motive := fun _ => Fin (n + 1)) (Fin.last n) (fun j => (φ j).castSucc)
    j.castSucc = _
  simp

private lemma revEmb_embExtendLast {m n : ℕ} (φ : Fin m ↪ Fin n) (j : Fin (m + 1)) :
    revEmb (embExtendLast φ) j = embExtendZero (revEmb φ) j := by
  induction j using Fin.cases with
  | zero => simp
  | succ j => simp [Fin.rev_succ, Fin.rev_castSucc]

private lemma revEmb_skip {m n : ℕ} (t : Thinning m n) (j : Fin m) :
    revEmb ⟨(Thinning.skip t).toFun, (Thinning.skip t).toFun_injective⟩ j =
      embShift (revEmb ⟨t.toFun, t.toFun_injective⟩) j := by
  simp [Thinning.toFun, Fin.rev_castSucc]

private lemma keep_eq_embExtendLast {m n : ℕ} (t : Thinning m n) (j : Fin (m + 1)) :
    (⟨(Thinning.keep t).toFun, (Thinning.keep t).toFun_injective⟩ : Fin (m + 1) ↪ Fin (n + 1)) j =
      embExtendLast ⟨t.toFun, t.toFun_injective⟩ j := by
  induction j using Fin.lastCases <;> simp [Thinning.toFun]

private lemma revEmb_toEmbedding {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    revEmb σ.toEmbedding j = (revConj σ).toEmbedding j := rfl

variable {C : Type u} [Category.{v} C] [SemiCartesianMonoidalCategory C] [SymmetricCategory C]

open SemiCartesianMonoidalCategory (toUnit)

omit [SymmetricCategory C] in
private lemma toUnit_natural {X Y : C} (f : X ⟶ Y) : f ≫ toUnit Y = toUnit X :=
  SemiCartesianMonoidalCategory.toUnit_unique _ _

/-- The component at $X$ of the action of the injection `φ` on the lift, from $[X; n]$ to
$[X; m]$. -/
def liftInjApp {m n : ℕ} (φ : Fin m ↪ Fin n) (X : C) :
    (liftFunctor C n).obj X ⟶ (liftFunctor C m).obj X :=
  (liftReverse n X).hom ≫ injectTensor toUnit (revEmb φ) (fun _ => 𝟙 X) ≫ (liftReverse m X).inv

/-- The action of an injection `Fin m ↪ Fin n` on the lift in a semicartesian symmetric
monoidal category, as a natural transformation from the lift over `n` to the lift over `m`.
The positions outside the image are deleted. -/
def liftInj {m n : ℕ} (φ : Fin m ↪ Fin n) : liftFunctor C n ⟶ liftFunctor C m where
  app X := liftInjApp φ X
  naturality X Y f := by
    simp only [liftInjApp]
    rw [liftReverse_natural_assoc, ← Category.assoc (finTensorMap _),
      finTensorMap_injectTensor (del := toUnit) toUnit_natural]
    simp only [Category.assoc]
    rw [← liftReverse_inv_natural, ← Category.assoc (injectTensor _ _ _),
      injectTensor_finTensorMap (del := toUnit) toUnit_natural]
    simp

/-- The identity injection acts by the identity. -/
lemma liftInj_refl (n : ℕ) : liftInj (C := C) (Function.Embedding.refl (Fin n)) = 𝟙 _ := by
  ext X
  change liftInjApp _ X = 𝟙 _
  rw [liftInjApp, injectTensor_congr _ _ (Function.Embedding.refl _) (fun j => by simp),
    injectTensor_refl]
  simp

/-- The action is contravariant: the composite `φ.trans ψ` acts as `ψ` followed by `φ`. -/
lemma liftInj_trans {l m n : ℕ} (φ : Fin l ↪ Fin m) (ψ : Fin m ↪ Fin n) :
    liftInj (C := C) (φ.trans ψ) = liftInj ψ ≫ liftInj φ := by
  ext X
  change liftInjApp (φ.trans ψ) X = liftInjApp ψ X ≫ liftInjApp φ X
  simp only [liftInjApp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (injectTensor_comp (del := toUnit) toUnit_natural (revEmb ψ) (revEmb φ)
    (A := fun _ => X)
    (B := fun _ => X) (C := fun _ => X) (fun _ => 𝟙 X) (fun _ => 𝟙 X)),
    injectTensor_congr _ (revEmb (φ.trans ψ)) ((revEmb φ).trans (revEmb ψ)) (fun j => by simp)]
  simp

/-- An injection extended by a kept last position acts as the injection whiskered by `X`. -/
lemma liftInj_embExtendLast {m n : ℕ} (φ : Fin m ↪ Fin n) (X : C) :
    (liftInj (embExtendLast φ)).app X = (liftInj φ).app X ▷ X := by
  change liftInjApp (embExtendLast φ) X = liftInjApp φ X ▷ X
  rw [liftInjApp, injectTensor_congr _ _ (embExtendZero (revEmb φ)) (revEmb_embExtendLast φ)]
  simp only [eqToHom_refl, Category.id_comp]
  rw [injectTensor_embExtendZero]
  change ((β_ _ X).hom ≫ (X ◁ (liftReverse n X).hom)) ≫
      (𝟙 X ⊗ₘ injectTensor toUnit (revEmb φ) (fun _ => 𝟙 X)) ≫
      ((X ◁ (liftReverse m X).inv) ≫ (β_ _ X).inv) = liftInjApp φ X ▷ X
  rw [id_tensorHom]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

/-- Braiding a factor to the front and deleting it is deleting it in place. -/
@[reassoc]
lemma braiding_delete {X Y Z : C} (d : X ⟶ 𝟙_ C) (M : Y ⟶ Z) :
    (β_ Y X).hom ≫ (d ⊗ₘ M) ≫ (λ_ Z).hom = (Y ◁ d) ≫ (ρ_ Y).hom ≫ M := by
  rw [← BraidedCategory.braiding_naturality_assoc, braiding_leftUnitor, tensorHom_def',
    Category.assoc, ← rightUnitor_naturality]

private lemma liftInj_skip {m n : ℕ} (t : Thinning m n) (X : C) :
    (liftInj ⟨(Thinning.skip t).toFun, (Thinning.skip t).toFun_injective⟩).app X =
      SemiCartesianMonoidalCategory.fst _ _ ≫ (liftInj ⟨t.toFun, t.toFun_injective⟩).app X := by
  change liftInjApp _ X = _ ≫ liftInjApp _ X
  rw [SemiCartesianMonoidalCategory.fst_def, liftInjApp, injectTensor_congr _ _ _ (revEmb_skip t)]
  simp only [eqToHom_refl, Category.id_comp]
  rw [injectTensor_embShift]
  change ((β_ _ X).hom ≫ (X ◁ (liftReverse n X).hom)) ≫
      ((toUnit X ⊗ₘ injectTensor toUnit (revEmb ⟨t.toFun, t.toFun_injective⟩) (fun _ => 𝟙 X)) ≫
        (λ_ _).hom) ≫ (liftReverse m X).inv =
    (((liftFunctor C n).obj X ◁ toUnit X) ≫ (ρ_ _).hom) ≫ ((liftReverse n X).hom ≫
      injectTensor toUnit (revEmb ⟨t.toFun, t.toFun_injective⟩) (fun _ => 𝟙 X) ≫
        (liftReverse m X).inv)
  have k : ∀ {W : C} (h : 𝟙_ C ⊗ finTensor (fun _ : Fin m => X) ⟶ W),
      (X ◁ (liftReverse n X).hom) ≫ (toUnit X ⊗ₘ
        injectTensor toUnit (revEmb ⟨t.toFun, t.toFun_injective⟩) (fun _ => 𝟙 X)) ≫ h =
      (toUnit X ⊗ₘ ((liftReverse n X).hom ≫
        injectTensor toUnit (revEmb ⟨t.toFun, t.toFun_injective⟩) (fun _ => 𝟙 X))) ≫ h := by
    intro W h
    rw [tensorHom_comp_right, Category.assoc]
  simp only [Category.assoc]
  rw [k, braiding_delete_assoc]
  simp only [Category.assoc]

/-- The action of a thinning is its reindexing `Thinning.reindexMono`, built from deletion
alone. -/
theorem liftInj_thinning : {m n : ℕ} → (t : Thinning m n) → (X : C) →
    (liftInj ⟨t.toFun, t.toFun_injective⟩).app X = Thinning.reindexMono t X
  | _, _, .nil, X => by
    change (Iso.refl _).hom ≫ 𝟙 _ ≫ (Iso.refl _).inv = 𝟙 _
    simp
  | _, _, .keep t, X => by
    rw [show (⟨(Thinning.keep t).toFun, (Thinning.keep t).toFun_injective⟩ : _ ↪ _) =
        embExtendLast ⟨t.toFun, t.toFun_injective⟩ from
          Function.Embedding.ext (keep_eq_embExtendLast t),
      liftInj_embExtendLast, liftInj_thinning t]
    exact (tensorHom_id _ _).symm
  | _, _, .skip t, X => by
    rw [liftInj_skip, liftInj_thinning t]
    rfl

/-- The exchange of the last two positions acts by the braiding of the last two copies of
`X`. -/
lemma liftInj_swapLastTwo (n : ℕ) (X : C) :
    (liftInj (swapLastTwo n).toEmbedding).app X =
      (α_ ((liftFunctor C n).obj X) X X).hom ≫ ((liftFunctor C n).obj X ◁ (β_ X X).hom) ≫
        (α_ ((liftFunctor C n).obj X) X X).inv := by
  change liftInjApp _ X = _
  rw [liftInjApp, injectTensor_congr _ _ _ (revEmb_toEmbedding _)]
  simp only [eqToHom_refl, Category.id_comp]
  rw [injectTensor_toEmbedding]
  exact liftPerm_swapLastTwo n X

end Injective

/-! ## The injection statement with a kept last position -/

/-- `InjectiveReindexingConjecture` with one more clause: an injection extended by a kept last
position acts as the action of the injection whiskered by `X`, the analogue of the clause on
`permExtendLast` in `SymmetricReindexingConjecture`. -/
def InjectiveReindexingStrong (C : Type u) [Category.{v} C] [SemiCartesianMonoidalCategory C]
    [SymmetricCategory C] : Prop :=
  ∃ act : ∀ m n : ℕ, (Fin m ↪ Fin n) → (liftFunctor C n ⟶ liftFunctor C m),
    (∀ n, act n n (Function.Embedding.refl _) = 𝟙 _) ∧
    (∀ l m n (φ : Fin l ↪ Fin m) (ψ : Fin m ↪ Fin n),
      act l n (φ.trans ψ) = act m n ψ ≫ act l m φ) ∧
    (∀ m n (t : Thinning m n) (X : C),
      (act m n ⟨t.toFun, t.toFun_injective⟩).app X = Thinning.reindexMono t X) ∧
    (∀ n (X : C), (act (n + 2) (n + 2) (swapLastTwo n).toEmbedding).app X =
      (α_ ((liftFunctor C n).obj X) X X).hom ≫ ((liftFunctor C n).obj X ◁ (β_ X X).hom) ≫
        (α_ ((liftFunctor C n).obj X) X X).inv) ∧
    (∀ m n (φ : Fin m ↪ Fin n) (X : C),
      (act (m + 1) (n + 1) (embExtendLast φ)).app X = (act m n φ).app X ▷ X)

/-- The strengthened statement implies `InjectiveReindexingConjecture`. -/
theorem injectiveReindexing_of_strong (C : Type u) [Category.{v} C]
    [SemiCartesianMonoidalCategory C] [SymmetricCategory C] :
    InjectiveReindexingStrong C → InjectiveReindexingConjecture C :=
  fun ⟨act, h₁, h₂, h₃, h₄, _⟩ => ⟨act, h₁, h₂, h₃, h₄⟩

/-- The injections of Fin act on the lift in every semicartesian symmetric monoidal category,
with the clauses of `InjectiveReindexingStrong`. -/
theorem injectiveReindexingStrong (C : Type u) [Category.{v} C]
    [SemiCartesianMonoidalCategory C] [SymmetricCategory C] : InjectiveReindexingStrong C :=
  ⟨fun _ _ φ => liftInj φ, liftInj_refl, fun _ _ _ φ ψ => liftInj_trans φ ψ,
    fun _ _ t X => liftInj_thinning t X, liftInj_swapLastTwo,
    fun _ _ φ X => liftInj_embExtendLast φ X⟩

/-- The injections of Fin act on the lift in every semicartesian symmetric monoidal category,
with the clauses of `InjectiveReindexingConjecture`. -/
theorem injectiveReindexing (C : Type u) [Category.{v} C] [SemiCartesianMonoidalCategory C]
    [SymmetricCategory C] : InjectiveReindexingConjecture C :=
  injectiveReindexing_of_strong C (injectiveReindexingStrong C)

end LeanNCD
