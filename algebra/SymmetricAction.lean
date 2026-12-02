/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.algebra.FinRearrangement
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The action of bijections and injections on ordered products

*Weaves, Wires, and Morphisms* writes the rearrangement of a family of objects as
$[\varphi]_{(A_i)} : \bigotimes_{i<n} A_i \to \bigotimes_{j<m} A_{\varphi(j)}$
(`deep_sections/3StrideBroadcasted_pure.tex`, the lift of a reindexing), and states that it
is contravariant in $\varphi$ and natural in the family. the diagram library's counterpart is
`Rearrangement` of `data_structure/ProductCategory.py`. This file builds the rearrangement of
a bijection in every symmetric monoidal category, and the rearrangement of an injection in
every symmetric monoidal category with a natural deletion, and proves both laws for each. The
two laws are the part of the coherence theorem of symmetric monoidal categories that the
papers use: the bijections of Fin act on the ordered products $\bigotimes_{i<n} A_i$ of
`finTensor`, naturally in the family.

## Main results

- `permuteTensor σ e` is the rearrangement of a bijection `σ : Fin m ≃ Fin n` followed by a
  family of morphisms `e`. Its output position `j` reads the input position `σ j`.
- `permuteTensor_comp` and `permuteTensor_comp_of_equiv` state that it is contravariant in
  the bijection, and `permuteTensor_refl` that the identity acts as the product of `e`.
- `finTensorMap_permuteTensor` and `permuteTensor_finTensorMap` state that it is natural in
  its domain and codomain families.
- `injectTensor del φ e` is the rearrangement of an injection `φ`, which deletes the inputs
  outside the image of `φ` with `del`. `injectTensor_comp`, `injectTensor_refl`,
  `finTensorMap_injectTensor` and `injectTensor_finTensorMap` are its laws, under the
  hypothesis that `del` is natural in every morphism.
- `injectTensor_toEmbedding` states that the rearrangement of an injection that is a
  bijection is the rearrangement of the bijection.

`algebra/SymmetricActionLift.lean` uses these results to act on a lift, and
`para/algebra/SymmetricActionRearrangement.lean` uses them to build rearrangement structures.

## The construction

The rearrangement `permuteTensor σ e` moves the input `σ 0` to the front with braidings
(`extractAt`) and recurses on the remaining positions. The family of morphisms `e` absorbs the
equalities of objects that the recursion produces, so that every transport acts on a single
object.

The proof of the composition law rests on two lemmas. The first, `extractAt_extractAt`, says
that moving two inputs to the front in either order differs by one braiding. It is proved from
the Yang-Baxter equation (`frontSwap_yangBaxter`) and the symmetry of the braiding. The
second, `permuteTensor_extractAt`, says that a rearrangement followed by moving an output to
the front is moving the corresponding input to the front followed by a smaller rearrangement.

The rearrangement of an injection `injectTensor` repeats the construction and deletes the
inputs outside the image of `φ` once every output has been moved to the front (`deleteAll`).
Its composition law has the same proof, with the extra fact that deleting every factor absorbs
a rearrangement (`injectTensor_deleteAll`).
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe v u

variable {D : Type u}

/-! ## Families with one position removed -/

/-- The family `removeAt p.succ A`, defined by recursion on its length. -/
def removeAtAux : (n : ℕ) → (Fin (n + 1) → D) → Fin n → (Fin n → D)
  | 0, _, p => p.elim0
  | n + 1, A, p =>
    Fin.cons (A 0) (Fin.cases (fun i => A i.succ.succ) (removeAtAux n (fun i => A i.succ)) p)

/-- The family `A` with its position `p` removed. Position `i` of the result is position
`p.succAbove i` of `A` (`removeAt_apply`). -/
def removeAt {n : ℕ} (p : Fin (n + 1)) (A : Fin (n + 1) → D) : Fin n → D :=
  Fin.cases (motive := fun _ => Fin n → D) (fun i => A i.succ) (removeAtAux n A) p

/-- Removing position zero leaves the tail of the family. -/
@[simp] lemma removeAt_zero {n : ℕ} (A : Fin (n + 1) → D) :
    removeAt 0 A = fun i => A i.succ := rfl

/-- Removing a later position keeps the first object and removes the position from the tail. -/
lemma removeAt_succ {n : ℕ} (A : Fin (n + 2) → D) (p : Fin (n + 1)) :
    removeAt p.succ A = Fin.cons (A 0) (removeAt p (fun i => A i.succ)) := rfl

/-- Removing a later position keeps the first object. -/
@[simp] lemma removeAt_succ_zero {n : ℕ} (A : Fin (n + 2) → D) (p : Fin (n + 1)) :
    removeAt p.succ A 0 = A 0 := rfl

/-- Removing a later position removes it from the tail. -/
@[simp] lemma removeAt_succ_succ {n : ℕ} (A : Fin (n + 2) → D) (p : Fin (n + 1)) (i : Fin n) :
    removeAt p.succ A i.succ = removeAt p (fun i => A i.succ) i := rfl

/-- Position `i` of `removeAt p A` is position `p.succAbove i` of `A`. -/
lemma removeAt_apply : {n : ℕ} → (p : Fin (n + 1)) → (A : Fin (n + 1) → D) → (i : Fin n) →
    removeAt p A i = A (p.succAbove i)
  | 0, _, _, i => i.elim0
  | n + 1, p, A, i => by
    induction p using Fin.cases with
    | zero => rfl
    | succ p =>
      rw [removeAt_succ]
      induction i using Fin.cases with
      | zero => simp
      | succ i => simp [removeAt_apply p]

private lemma succAbove_succAbove_comm {n : ℕ} {p r : Fin (n + 2)} {a b : Fin (n + 1)}
    (hr : p.succAbove a = r) (hb : r.succAbove b = p) (i : Fin n) :
    r.succAbove (b.succAbove i) = p.succAbove (a.succAbove i) := by
  have hb' : b = a.predAbove p := Fin.succAbove_right_injective (p := r) (by
    rw [hb, ← hr, Fin.succAbove_succAbove_predAbove])
  subst hr hb'
  exact Fin.succAbove_succAbove_succAbove_predAbove p a i

private lemma removeAt_removeAt {n : ℕ} {p r : Fin (n + 2)} {a b : Fin (n + 1)}
    (hr : p.succAbove a = r) (hb : r.succAbove b = p) (A : Fin (n + 2) → D) :
    removeAt b (removeAt r A) = removeAt a (removeAt p A) := by
  funext i
  simp only [removeAt_apply, succAbove_succAbove_comm hr hb]

/-- The bijection `σ` with the position `q` of its domain and the position `σ q` of its
codomain removed. -/
def equivRemove {m n : ℕ} (σ : Fin (m + 1) ≃ Fin (n + 1)) (q : Fin (m + 1)) : Fin m ≃ Fin n :=
  (finSuccAboveEquiv q).trans
    ((σ.subtypeEquiv (fun x => show x ≠ q ↔ σ x ≠ σ q from σ.injective.ne_iff.symm)).trans
      (finSuccAboveEquiv (σ q)).symm)

private lemma succAbove_equivRemove {m n : ℕ} (σ : Fin (m + 1) ≃ Fin (n + 1)) (q : Fin (m + 1))
    (i : Fin m) : (σ q).succAbove (equivRemove σ q i) = σ (q.succAbove i) := by
  have h := congrArg Subtype.val ((finSuccAboveEquiv (σ q)).apply_symm_apply
    ⟨σ (q.succAbove i), σ.injective.ne (q.succAbove_ne i)⟩)
  rw [finSuccAboveEquiv_apply] at h
  exact h

/-- The bijection `equivRemove σ q` sends `i` to `j` when `σ` sends the position of `i` to the
position of `j`. -/
lemma equivRemove_eq {m n : ℕ} (σ : Fin (m + 1) ≃ Fin (n + 1)) (q : Fin (m + 1)) {i : Fin m}
    {j : Fin n} (h : (σ q).succAbove j = σ (q.succAbove i)) : equivRemove σ q i = j :=
  Fin.succAbove_right_injective ((succAbove_equivRemove σ q i).trans h.symm)

/-- The family `A` with `σ q` removed, read through `equivRemove σ q`, is `A ∘ σ` with `q`
removed. -/
lemma removeAt_equivRemove {m n : ℕ} (σ : Fin (m + 1) ≃ Fin (n + 1)) (A : Fin (n + 1) → D)
    (q : Fin (m + 1)) (i : Fin m) :
    removeAt (σ q) A (equivRemove σ q i) = A (σ (q.succAbove i)) := by
  rw [removeAt_apply, succAbove_equivRemove]

/-- The case `q = 0` of `removeAt_equivRemove`. -/
lemma removeAt_equivRemove_zero {m n : ℕ} (σ : Fin (m + 1) ≃ Fin (n + 1)) (A : Fin (n + 1) → D)
    (j : Fin m) : removeAt (σ 0) A (equivRemove σ 0 j) = A (σ j.succ) :=
  removeAt_equivRemove σ A 0 j

variable [Category.{v} D] [MonoidalCategory D]

/-! ## Exchanging the first two factors -/

/-- The braiding of the first two factors of $X \otimes (Y \otimes Z)$. -/
def frontSwap [BraidedCategory D] (X Y Z : D) : X ⊗ (Y ⊗ Z) ⟶ Y ⊗ (X ⊗ Z) :=
  (α_ X Y Z).inv ≫ ((β_ X Y).hom ▷ Z) ≫ (α_ Y X Z).hom

/-- A composite in the right factor of a tensor of morphisms splits off a left whiskering. -/
lemma tensorHom_comp_right {X X' Y Y' Y'' : D} (f : X ⟶ X') (g : Y ⟶ Y') (h : Y' ⟶ Y'') :
    f ⊗ₘ (g ≫ h) = (X ◁ g) ≫ (f ⊗ₘ h) := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]

section Braided

variable [BraidedCategory D]

/-- The exchange of the first two factors is natural in all three factors. -/
@[reassoc]
lemma frontSwap_naturality {X X' Y Y' Z Z' : D} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (f ⊗ₘ (g ⊗ₘ h)) ≫ frontSwap X' Y' Z' = frontSwap X Y Z ≫ (g ⊗ₘ (f ⊗ₘ h)) := by
  simp only [frontSwap, Category.assoc]
  rw [associator_inv_naturality_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    BraidedCategory.braiding_naturality, Category.comp_id,
    show ((β_ X Y).hom ≫ (g ⊗ₘ f)) ⊗ₘ h = ((β_ X Y).hom ⊗ₘ 𝟙 Z) ≫ ((g ⊗ₘ f) ⊗ₘ h) by
      rw [tensorHom_comp_tensorHom, Category.id_comp],
    Category.assoc, associator_naturality, tensorHom_id]

/-- The exchange of the first two factors commutes with a morphism of the third factor. -/
@[reassoc]
lemma frontSwap_whiskerLeft_whiskerLeft (X Y : D) {Z Z' : D} (h : Z ⟶ Z') :
    frontSwap X Y Z ≫ (Y ◁ X ◁ h) = (X ◁ Y ◁ h) ≫ frontSwap X Y Z' := by
  simpa using (frontSwap_naturality (𝟙 X) (𝟙 Y) h).symm

/-- The Yang-Baxter equation for the exchanges of the first three of four factors. -/
@[reassoc]
lemma frontSwap_yangBaxter (X Y Z W : D) :
    frontSwap X Y (Z ⊗ W) ≫ (Y ◁ frontSwap X Z W) ≫ frontSwap Y Z (X ⊗ W) =
      (X ◁ frontSwap Y Z W) ≫ frontSwap X Z (Y ⊗ W) ≫ (Z ◁ frontSwap X Y W) := by
  have h := congrArg (fun k => k ▷ W) (BraidedCategory.yang_baxter X Y Z)
  simp only [comp_whiskerRight] at h
  calc _ = (α_ X Y (Z ⊗ W)).inv ≫ (α_ (X ⊗ Y) Z W).inv ≫ (α_ X Y Z).hom ▷ W ≫
        ((α_ X Y Z).inv ▷ W ≫ (β_ X Y).hom ▷ Z ▷ W ≫ (α_ Y X Z).hom ▷ W ≫
          (Y ◁ (β_ X Z).hom) ▷ W ≫ (α_ Y Z X).inv ▷ W ≫ (β_ Y Z).hom ▷ X ▷ W ≫
          (α_ Z Y X).hom ▷ W) ≫ (α_ Z Y X).inv ▷ W ≫ (α_ (Z ⊗ Y) X W).hom ≫
          (α_ Z Y (X ⊗ W)).hom := by simp only [frontSwap]; monoidal
    _ = (α_ X Y (Z ⊗ W)).inv ≫ (α_ (X ⊗ Y) Z W).inv ≫ (α_ X Y Z).hom ▷ W ≫
        ((X ◁ (β_ Y Z).hom) ▷ W ≫ (α_ X Z Y).inv ▷ W ≫ (β_ X Z).hom ▷ Y ▷ W ≫
          (α_ Z X Y).hom ▷ W ≫ (Z ◁ (β_ X Y).hom) ▷ W) ≫ (α_ Z Y X).inv ▷ W ≫
          (α_ (Z ⊗ Y) X W).hom ≫ (α_ Z Y (X ⊗ W)).hom := by rw [h]
    _ = _ := by simp only [frontSwap]; monoidal

/-- Moving a factor `W` past two factors commutes with morphisms of the factors it passes and of
the factor behind them. -/
@[reassoc]
lemma frontSwap_three (W : D) {X X' Y Y' Z Z' : D} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    (W ◁ (f ⊗ₘ (g ⊗ₘ h))) ≫ frontSwap W X' (Y' ⊗ Z') ≫ (X' ◁ frontSwap W Y' Z') =
      frontSwap W X (Y ⊗ Z) ≫ (X ◁ frontSwap W Y Z) ≫ (f ⊗ₘ (g ⊗ₘ (W ◁ h))) := by
  calc (W ◁ (f ⊗ₘ (g ⊗ₘ h))) ≫ frontSwap W X' (Y' ⊗ Z') ≫ (X' ◁ frontSwap W Y' Z')
      = frontSwap W X (Y ⊗ Z) ≫ (f ⊗ₘ (W ◁ (g ⊗ₘ h))) ≫ (X' ◁ frontSwap W Y' Z') := by
        rw [← id_tensorHom W (f ⊗ₘ (g ⊗ₘ h)), frontSwap_naturality_assoc, id_tensorHom]
    _ = frontSwap W X (Y ⊗ Z) ≫ (f ⊗ₘ ((W ◁ (g ⊗ₘ h)) ≫ frontSwap W Y' Z')) := by
        rw [← id_tensorHom X' (frontSwap W Y' Z'), tensorHom_comp_tensorHom, Category.comp_id]
    _ = frontSwap W X (Y ⊗ Z) ≫ (f ⊗ₘ (frontSwap W Y Z ≫ (g ⊗ₘ (W ◁ h)))) := by
        rw [← id_tensorHom W (g ⊗ₘ h), frontSwap_naturality, id_tensorHom]
    _ = _ := by
        rw [← id_tensorHom X (frontSwap W Y Z), tensorHom_comp_tensorHom, Category.id_comp]

end Braided

section Symmetric

variable [SymmetricCategory D]

/-- In a symmetric category the exchange of the first two factors is an involution. -/
@[reassoc (attr := simp)]
lemma frontSwap_frontSwap (X Y Z : D) :
    frontSwap X Y Z ≫ frontSwap Y X Z = 𝟙 _ := by
  simp only [frontSwap, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, SymmetricCategory.symmetry]
  simp

/-! ## Moving a factor to the front -/

/-- The morphism `extractAt p.succ A`, defined by recursion on the length of `A`. -/
def extractAtAux : (n : ℕ) → (A : Fin (n + 1) → D) → (p : Fin n) →
    (finTensor A ⟶ A p.succ ⊗ finTensor (removeAt p.succ A))
  | 0, _, p => p.elim0
  | n + 1, A, p =>
    (A 0 ◁ Fin.cases (motive := fun p => finTensor (fun i => A i.succ) ⟶
        A p.succ ⊗ finTensor (removeAt p (fun i => A i.succ)))
      (𝟙 _) (extractAtAux n (fun i => A i.succ)) p) ≫ frontSwap _ _ _

/-- The morphism $\bigotimes_i A_i \to A_p \otimes \bigotimes_{i \neq p} A_i$ that moves the
factor at position `p` to the front by braiding it past the factors before it. -/
def extractAt {n : ℕ} (p : Fin (n + 1)) (A : Fin (n + 1) → D) :
    finTensor A ⟶ A p ⊗ finTensor (removeAt p A) :=
  Fin.cases (motive := fun p => finTensor A ⟶ A p ⊗ finTensor (removeAt p A)) (𝟙 _)
    (extractAtAux n A) p

/-- Moving position zero to the front is the identity. -/
@[simp] lemma extractAt_zero {n : ℕ} (A : Fin (n + 1) → D) : extractAt 0 A = 𝟙 _ := rfl

/-- Moving a later position to the front moves it to the front of the tail and then exchanges
it with the first factor. -/
lemma extractAt_succ {n : ℕ} (A : Fin (n + 2) → D) (p : Fin (n + 1)) :
    extractAt p.succ A = (A 0 ◁ extractAt p (fun i => A i.succ)) ≫ frontSwap _ _ _ := rfl

/-! ## The rearrangement of a bijection -/

/-- The rearrangement of a bijection followed by a family of morphisms,
$\bigotimes_{i<n} A_i \to \bigotimes_{j<m} B_j$, whose output position `j` reads the input
position `σ j` and applies `e j`. With identities for `e` it is WWM's rearrangement
$[\sigma]_A$. -/
def permuteTensor : {m n : ℕ} → (σ : Fin m ≃ Fin n) → {A : Fin n → D} → {B : Fin m → D} →
    (∀ j, A (σ j) ⟶ B j) → (finTensor A ⟶ finTensor B)
  | 0, 0, _, _, _, _ => 𝟙 _
  | 0, _ + 1, σ, _, _, _ => (σ.symm 0).elim0
  | _ + 1, 0, σ, _, _, _ => (σ 0).elim0
  | _ + 1, _ + 1, σ, A, _, e =>
    extractAt (σ 0) A ≫ (e 0 ⊗ₘ permuteTensor (equivRemove σ 0)
      (fun j => eqToHom (removeAt_equivRemove_zero σ A j) ≫ e j.succ))

/-- The rearrangement of the empty family is the identity. -/
lemma permuteTensor_zero (σ : Fin 0 ≃ Fin 0) {A B : Fin 0 → D} (e : ∀ j, A (σ j) ⟶ B j) :
    permuteTensor σ e = 𝟙 _ := rfl

/-- The defining recursion of `permuteTensor`: move the input `σ 0` to the front and rearrange
the rest. -/
lemma permuteTensor_succ {m n : ℕ} (σ : Fin (m + 1) ≃ Fin (n + 1)) {A : Fin (n + 1) → D}
    {B : Fin (m + 1) → D} (e : ∀ j, A (σ j) ⟶ B j) :
    permuteTensor σ e = extractAt (σ 0) A ≫ (e 0 ⊗ₘ permuteTensor (equivRemove σ 0)
      (fun j => eqToHom (removeAt_equivRemove_zero σ A j) ≫ e j.succ)) := rfl

/-- Two bijections that agree pointwise have the same rearrangement, up to the transport of
the family of morphisms. -/
lemma permuteTensor_congr {m n : ℕ} (σ σ' : Fin m ≃ Fin n) (h : ∀ j, σ j = σ' j)
    {A : Fin n → D} {B : Fin m → D} (e : ∀ j, A (σ j) ⟶ B j) :
    permuteTensor σ e = permuteTensor σ' (fun j => eqToHom (congrArg A (h j).symm) ≫ e j) := by
  obtain rfl := Equiv.ext h
  simp

private lemma eqToHom_permuteTensor {m n : ℕ} (σ : Fin m ≃ Fin n) {A A' : Fin n → D} (h : A = A')
    {B : Fin m → D} (e : ∀ j, A' (σ j) ⟶ B j) :
    eqToHom (congrArg finTensor h) ≫ permuteTensor σ e =
      permuteTensor σ (fun j => eqToHom (congrFun h (σ j)) ≫ e j) := by
  subst h
  simp

/-- The rearrangements of two pointwise equal families of morphisms are equal. -/
lemma permuteTensor_ext {m n : ℕ} (σ : Fin m ≃ Fin n) {A : Fin n → D} {B : Fin m → D}
    {e e' : ∀ j, A (σ j) ⟶ B j} (h : ∀ j, e j = e' j) : permuteTensor σ e = permuteTensor σ e' :=
  congrArg _ (funext h)

omit [MonoidalCategory D] [SymmetricCategory D] in
private lemma eqToHom_conj {ι : Type*} {P Q : ι → D} (e : ∀ i, P i ⟶ Q i) {i j : ι} (h : i = j)
    {X Y : D} (h₁ : X = P i) (h₂ : Q i = Y) (h₃ : X = P j) (h₄ : Q j = Y) :
    eqToHom h₁ ≫ e i ≫ eqToHom h₂ = eqToHom h₃ ≫ e j ≫ eqToHom h₄ := by
  subst h
  rfl

omit [MonoidalCategory D] [SymmetricCategory D] in
private lemma eqToHom_conj_left {ι : Type*} {P Q : ι → D} (e : ∀ i, P i ⟶ Q i) {i j : ι} (h : i = j)
    {X : D} (h₁ : X = P i) (h₃ : X = P j) (h₄ : Q j = Q i) :
    eqToHom h₁ ≫ e i = eqToHom h₃ ≫ e j ≫ eqToHom h₄ := by
  subst h
  simp

omit [MonoidalCategory D] [SymmetricCategory D] in
private lemma eqToHom_conj_comp {ι : Type*} {P Q : ι → D} (e : ∀ i, P i ⟶ Q i) {i j : ι} (h : i = j)
    {X Y W Z : D} (f : Q j ⟶ Z) (h₁ : X = Y) (h₂ : Y = P i) (h₃ : Q i = W) (h₄ : W = Q j)
    (h₅ : X = P j) :
    eqToHom h₁ ≫ (eqToHom h₂ ≫ e i ≫ eqToHom h₃) ≫ eqToHom h₄ ≫ f = eqToHom h₅ ≫ e j ≫ f := by
  subst h h₁ h₂ h₃
  simp

/-- The rearrangement of the identity bijection is the product of the family of morphisms. -/
theorem permuteTensor_refl : {n : ℕ} → {A B : Fin n → D} →
    (e : ∀ j, A (Equiv.refl (Fin n) j) ⟶ B j) →
    permuteTensor (Equiv.refl (Fin n)) e = finTensorMap (A := A) (B := B) e
  | 0, _, _, _ => rfl
  | n + 1, A, B, e => by
    refine (permuteTensor_succ (Equiv.refl _) e).trans ?_
    rw [permuteTensor_congr _ (Equiv.refl _) (fun j => equivRemove_eq _ _ (by simp)),
      permuteTensor_refl]
    refine (Category.id_comp _).trans (Eq.trans ?_ (finTensorMap_succ (A := A) (B := B) e).symm)
    congr 2
    funext j
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

local macro "norm_tensor" : tactic => `(tactic| dsimp only [finTensor_succ, removeAt_succ_zero,
  removeAt_succ_succ, removeAt_zero, extractAt_zero])

/-- Moving the inputs `p` and then `r` to the front differs from moving `r` and then `p` by
the braiding of the two front factors. The equalities `h₁`, `h₂` and `h₃` identify the
factors of the two results. -/
theorem extractAt_extractAt : {n : ℕ} → (p r : Fin (n + 2)) → (a b : Fin (n + 1)) →
    (A : Fin (n + 2) → D) → p.succAbove a = r → r.succAbove b = p →
    (h₁ : A r = removeAt p A a) → (h₂ : removeAt r A b = A p) →
    (h₃ : removeAt b (removeAt r A) = removeAt a (removeAt p A)) →
    extractAt p A ≫ (A p ◁ extractAt a (removeAt p A)) ≫ frontSwap _ _ _ =
      extractAt r A ≫ (A r ◁ extractAt b (removeAt r A)) ≫
        (eqToHom h₁ ⊗ₘ (eqToHom h₂ ⊗ₘ eqToHom (congrArg finTensor h₃)))
  | n, p, r, a, b, A, hr, hb, h₁, h₂, h₃ => by
    induction p using Fin.cases with
    | zero =>
      rw [Fin.zero_succAbove] at hr
      subst hr
      induction b using Fin.cases with
      | zero =>
        change _ = _ ≫ _ ≫ (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ 𝟙 _))
        rw [extractAt_succ]
        norm_tensor
        simp
      | succ b => exact absurd hb (by rw [Fin.succ_succAbove_succ]; exact Fin.succ_ne_zero _)
    | succ p =>
      induction a using Fin.cases with
      | zero =>
        rw [Fin.succ_succAbove_zero] at hr
        subst hr
        rw [Fin.zero_succAbove, Fin.succ_inj] at hb
        subst hb
        change _ = _ ≫ _ ≫ (𝟙 _ ⊗ₘ (𝟙 _ ⊗ₘ 𝟙 _))
        rw [extractAt_succ]
        norm_tensor
        simp
      | succ a =>
        cases n with
        | zero => exact a.elim0
        | succ k =>
        induction r using Fin.cases with
        | zero =>
          rw [Fin.succ_succAbove_succ] at hr
          exact absurd hr (Fin.succ_ne_zero _)
        | succ r =>
        rw [Fin.succ_succAbove_succ, Fin.succ_inj] at hr
        induction b using Fin.cases with
        | zero =>
          rw [Fin.succ_succAbove_zero] at hb
          exact absurd hb.symm (Fin.succ_ne_zero _)
        | succ b =>
        rw [Fin.succ_succAbove_succ, Fin.succ_inj] at hb
        have h₁' : A r.succ = removeAt p (fun i => A i.succ) a := h₁
        have h₂' : removeAt r (fun i => A i.succ) b = A p.succ := h₂
        have h₃' : removeAt b (removeAt r (fun i => A i.succ)) =
            removeAt a (removeAt p (fun i => A i.succ)) :=
          congrArg (fun F i => F (Fin.succ i)) h₃
        have IH := extractAt_extractAt p r a b (fun i => A i.succ) hr hb h₁' h₂' h₃'
        have e₃ : eqToHom (congrArg finTensor h₃) =
            (A 0 ◁ eqToHom (congrArg finTensor h₃')) := by
          rw [whiskerLeft_eqToHom]
          rfl
        rw [e₃]
        change ((A 0 ◁ extractAt p (fun i => A i.succ)) ≫
            frontSwap (A 0) (A p.succ) (finTensor (removeAt p (fun i => A i.succ)))) ≫
            (A p.succ ◁ ((A 0 ◁ extractAt a (removeAt p (fun i => A i.succ))) ≫
              frontSwap (A 0) (removeAt p (fun i => A i.succ) a)
                (finTensor (removeAt a (removeAt p (fun i => A i.succ)))))) ≫
            frontSwap (A p.succ) (removeAt p (fun i => A i.succ) a)
              (A 0 ⊗ finTensor (removeAt a (removeAt p (fun i => A i.succ)))) =
          ((A 0 ◁ extractAt r (fun i => A i.succ)) ≫
            frontSwap (A 0) (A r.succ) (finTensor (removeAt r (fun i => A i.succ)))) ≫
            (A r.succ ◁ ((A 0 ◁ extractAt b (removeAt r (fun i => A i.succ))) ≫
              frontSwap (A 0) (removeAt r (fun i => A i.succ) b)
                (finTensor (removeAt b (removeAt r (fun i => A i.succ)))))) ≫
            (eqToHom h₁' ⊗ₘ (eqToHom h₂' ⊗ₘ (A 0 ◁ eqToHom (congrArg finTensor h₃'))))
        have IH' := congrArg (fun k => A 0 ◁ k) IH
        simp only [MonoidalCategory.whiskerLeft_comp] at IH'
        simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [frontSwap_whiskerLeft_whiskerLeft_assoc, frontSwap_yangBaxter, reassoc_of% IH',
          frontSwap_whiskerLeft_whiskerLeft_assoc, frontSwap_three]

/-- A rearrangement followed by moving output `q` to the front equals moving input `σ q` to
the front followed by the rearrangement of the remaining positions. -/
theorem permuteTensor_extractAt : {n : ℕ} → (σ : Fin (n + 1) ≃ Fin (n + 1)) →
    {A B : Fin (n + 1) → D} → (e : ∀ j, A (σ j) ⟶ B j) → (q : Fin (n + 1)) →
    permuteTensor σ e ≫ extractAt q B = extractAt (σ q) A ≫ (e q ⊗ₘ
      permuteTensor (equivRemove σ q) (fun i => eqToHom (removeAt_equivRemove σ A q i) ≫
        e (q.succAbove i) ≫ eqToHom (removeAt_apply q B i).symm))
  | n, σ, A, B, e, q => by
    induction q using Fin.cases with
    | zero =>
      rw [permuteTensor_succ]
      refine (Category.comp_id _).trans ?_
      congr 2
      apply permuteTensor_ext
      intro i
      erw [eqToHom_refl, Category.comp_id]
      rfl
    | succ q =>
      cases n with
      | zero => exact q.elim0
      | succ k =>
      have hr : (σ 0).succAbove (equivRemove σ 0 q) = σ q.succ := succAbove_equivRemove σ 0 q
      have hb : (σ q.succ).succAbove (equivRemove σ q.succ 0) = σ 0 := by
        rw [succAbove_equivRemove, Fin.succ_succAbove_zero]
      have h₁ : A (σ q.succ) = removeAt (σ 0) A (equivRemove σ 0 q) :=
        (removeAt_equivRemove σ A 0 q).symm
      have h₂ : removeAt (σ q.succ) A (equivRemove σ q.succ 0) = A (σ 0) := by
        rw [removeAt_equivRemove, Fin.succ_succAbove_zero]
      change (extractAt (σ 0) A ≫ (e 0 ⊗ₘ permuteTensor (equivRemove σ 0) _)) ≫
          ((B 0 ◁ extractAt q (fun i => B i.succ)) ≫ frontSwap _ _ _) =
        extractAt (σ q.succ) A ≫ (e q.succ ⊗ₘ
          (extractAt (equivRemove σ q.succ 0) (removeAt (σ q.succ) A) ≫
            (_ ⊗ₘ permuteTensor (equivRemove (equivRemove σ q.succ) 0) _)))
      rw [Category.assoc, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, Category.comp_id, permuteTensor_extractAt,
        tensorHom_comp_right, Category.assoc, frontSwap_naturality,
        reassoc_of% (extractAt_extractAt _ _ _ _ A hr hb h₁ h₂ (removeAt_removeAt hr hb A)),
        tensorHom_comp_right]
      have hψ : ∀ i, equivRemove (equivRemove σ 0) q i =
          equivRemove (equivRemove σ q.succ) 0 i := by
        intro i
        apply equivRemove_eq
        apply Fin.succAbove_right_injective (p := σ 0)
        rw [succAbove_equivRemove σ 0 (q.succAbove i), ← succAbove_succAbove_comm hr hb,
          succAbove_equivRemove (equivRemove σ q.succ) 0 i, succAbove_equivRemove σ q.succ]
        simp
      congr 2
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      congr 1
      · simp
      · congr 1
        · exact eqToHom_conj_left e (Fin.succ_succAbove_zero q).symm _ _ _
        · rw [eqToHom_permuteTensor _ (removeAt_removeAt hr hb A), permuteTensor_congr _ _ hψ]
          apply permuteTensor_ext
          intro i
          simp only [Category.assoc, eqToHom_trans_assoc]
          exact eqToHom_conj e (Fin.succ_succAbove_succ q i).symm _ _ _ _

/-- The rearrangement is contravariant in the bijection, $[\sigma]_A ; [\tau]_{A \circ \sigma} =
[\sigma \circ \tau]_A$, with the families of morphisms composed. -/
theorem permuteTensor_comp : {n : ℕ} → (σ τ : Fin n ≃ Fin n) → {A B C : Fin n → D} →
    (e : ∀ j, A (σ j) ⟶ B j) → (e' : ∀ l, B (τ l) ⟶ C l) →
    permuteTensor σ e ≫ permuteTensor τ e' =
      permuteTensor (τ.trans σ) (fun l => e (τ l) ≫ e' l)
  | 0, _, _, _, _, _, _, _ => Category.id_comp _
  | n + 1, σ, τ, A, B, C, e, e' => by
    change permuteTensor σ e ≫ (extractAt (τ 0) B ≫ (e' 0 ⊗ₘ permuteTensor (equivRemove τ 0) _)) =
      extractAt (σ (τ 0)) A ≫ ((e (τ 0) ≫ e' 0) ⊗ₘ permuteTensor (equivRemove (τ.trans σ) 0) _)
    rw [← Category.assoc, permuteTensor_extractAt, Category.assoc, tensorHom_comp_tensorHom,
      permuteTensor_comp]
    have hψ : ∀ i, ((equivRemove τ 0).trans (equivRemove σ (τ 0))) i =
        equivRemove (τ.trans σ) 0 i := by
      intro i
      symm
      apply equivRemove_eq
      simp only [Equiv.trans_apply, succAbove_equivRemove]
    rw [permuteTensor_congr _ _ hψ]
    congr 2
    apply permuteTensor_ext
    intro i
    exact eqToHom_conj_comp e (j := τ i.succ) (succAbove_equivRemove τ 0 i) _ _ _ _ _ _

/-- The composition law `permuteTensor_comp` for bijections between `Fin m` and `Fin n`. -/
theorem permuteTensor_comp_of_equiv {k m n : ℕ} (σ : Fin m ≃ Fin n) (τ : Fin k ≃ Fin m)
    {A : Fin n → D} {B : Fin m → D} {C : Fin k → D} (e : ∀ j, A (σ j) ⟶ B j)
    (e' : ∀ l, B (τ l) ⟶ C l) :
    permuteTensor σ e ≫ permuteTensor τ e' =
      permuteTensor (τ.trans σ) (fun l => e (τ l) ≫ e' l) := by
  obtain rfl : m = n := Fin.equiv_iff_eq.mp ⟨σ⟩
  obtain rfl : k = m := Fin.equiv_iff_eq.mp ⟨τ⟩
  exact permuteTensor_comp σ τ e e'

/-- The rearrangement is natural in its domain family. -/
theorem finTensorMap_permuteTensor {m n : ℕ} (σ : Fin m ≃ Fin n) {A A' : Fin n → D}
    {B : Fin m → D} (f : ∀ i, A i ⟶ A' i) (e : ∀ j, A' (σ j) ⟶ B j) :
    finTensorMap f ≫ permuteTensor σ e = permuteTensor σ (fun j => f (σ j) ≫ e j) := by
  exact (congrArg (· ≫ _) (permuteTensor_refl f).symm).trans
    (permuteTensor_comp_of_equiv (Equiv.refl _) σ f e)

/-- The rearrangement is natural in its codomain family. -/
theorem permuteTensor_finTensorMap {m n : ℕ} (σ : Fin m ≃ Fin n) {A : Fin n → D}
    {B B' : Fin m → D} (e : ∀ j, A (σ j) ⟶ B j) (g : ∀ j, B j ⟶ B' j) :
    permuteTensor σ e ≫ finTensorMap g = permuteTensor σ (fun j => e j ≫ g j) := by
  exact (congrArg (_ ≫ ·) (permuteTensor_refl g).symm).trans
    (permuteTensor_comp_of_equiv σ (Equiv.refl _) e g)

/-- The bijection that fixes position zero and acts as `σ` on the others. -/
def equivExtendZero {m n : ℕ} (σ : Fin m ≃ Fin n) : Fin (m + 1) ≃ Fin (n + 1) where
  toFun i := Fin.cases 0 (fun j => (σ j).succ) i
  invFun i := Fin.cases 0 (fun j => (σ.symm j).succ) i
  left_inv i := by induction i using Fin.cases <;> simp
  right_inv i := by induction i using Fin.cases <;> simp

/-- The bijection `equivExtendZero σ` fixes position zero. -/
@[simp] lemma equivExtendZero_zero {m n : ℕ} (σ : Fin m ≃ Fin n) :
    equivExtendZero σ 0 = 0 := rfl

/-- The bijection `equivExtendZero σ` acts as `σ` on the positions after zero. -/
@[simp] lemma equivExtendZero_succ {m n : ℕ} (σ : Fin m ≃ Fin n) (j : Fin m) :
    equivExtendZero σ j.succ = (σ j).succ := rfl

/-- A bijection that fixes position zero rearranges the factors after the first. -/
theorem permuteTensor_equivExtendZero {m n : ℕ} (σ : Fin m ≃ Fin n) {A : Fin (n + 1) → D}
    {B : Fin (m + 1) → D} (e : ∀ j, A (equivExtendZero σ j) ⟶ B j) :
    permuteTensor (equivExtendZero σ) e =
      (e 0 ⊗ₘ permuteTensor σ (fun j => e j.succ) : finTensor A ⟶ finTensor B) := by
  rw [permuteTensor_succ, permuteTensor_congr _ σ (fun j => equivRemove_eq _ _ (by simp))]
  refine (Category.id_comp _).trans ?_
  congr 2
  funext j
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- A rearrangement of a single factor is its morphism. -/
theorem permuteTensor_fin_one (τ : Fin 1 ≃ Fin 1) {A B : Fin 1 → D} (e : ∀ j, A (τ j) ⟶ B j) :
    permuteTensor τ e = ((eqToHom (congrArg A (Subsingleton.elim _ _)) ≫ e 0) ⊗ₘ 𝟙 (𝟙_ D) :
      finTensor A ⟶ finTensor B) := by
  obtain rfl : τ = Equiv.refl _ := Subsingleton.elim _ _
  refine (permuteTensor_succ _ _).trans ((Category.id_comp _).trans ?_)
  exact congrArg (· ⊗ₘ 𝟙 (𝟙_ D)) (Category.id_comp (e 0)).symm

/-! ## The rearrangement of an injection -/

section Injective

/-- The injection `φ` with the position `q` of its domain and the position `φ q` of its
codomain removed. -/
def embRemove {m n : ℕ} (φ : Fin (m + 1) ↪ Fin (n + 1)) (q : Fin (m + 1)) : Fin m ↪ Fin n where
  toFun i := (finSuccAboveEquiv (φ q)).symm
    ⟨φ (q.succAbove i), φ.injective.ne (q.succAbove_ne i)⟩
  inj' i i' h := by
    have := congrArg (fun x => ((finSuccAboveEquiv (φ q)) x).1) h
    simp only [Equiv.apply_symm_apply] at this
    exact Fin.succAbove_right_injective (φ.injective this)

private lemma succAbove_embRemove {m n : ℕ} (φ : Fin (m + 1) ↪ Fin (n + 1)) (q : Fin (m + 1))
    (i : Fin m) : (φ q).succAbove (embRemove φ q i) = φ (q.succAbove i) := by
  have h := congrArg Subtype.val ((finSuccAboveEquiv (φ q)).apply_symm_apply
    ⟨φ (q.succAbove i), φ.injective.ne (q.succAbove_ne i)⟩)
  rw [finSuccAboveEquiv_apply] at h
  exact h

private lemma embRemove_eq {m n : ℕ} (φ : Fin (m + 1) ↪ Fin (n + 1)) (q : Fin (m + 1)) {i : Fin m}
    {j : Fin n} (h : (φ q).succAbove j = φ (q.succAbove i)) : embRemove φ q i = j :=
  Fin.succAbove_right_injective ((succAbove_embRemove φ q i).trans h.symm)

omit [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D] in
/-- The family `A` with `φ q` removed, read through `embRemove φ q`, is `A ∘ φ` with `q`
removed. -/
lemma removeAt_embRemove {m n : ℕ} (φ : Fin (m + 1) ↪ Fin (n + 1)) (A : Fin (n + 1) → D)
    (q : Fin (m + 1)) (i : Fin m) :
    removeAt (φ q) A (embRemove φ q i) = A (φ (q.succAbove i)) := by
  rw [removeAt_apply, succAbove_embRemove]

omit [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D] in
/-- The case `q = 0` of `removeAt_embRemove`. -/
lemma removeAt_embRemove_zero {m n : ℕ} (φ : Fin (m + 1) ↪ Fin (n + 1)) (A : Fin (n + 1) → D)
    (j : Fin m) : removeAt (φ 0) A (embRemove φ 0 j) = A (φ j.succ) :=
  removeAt_embRemove φ A 0 j

private lemma frontSwap_unit :
    frontSwap (𝟙_ D) (𝟙_ D) (𝟙_ D) ≫ (𝟙_ D ◁ (λ_ (𝟙_ D)).hom) =
      (𝟙_ D ◁ (λ_ (𝟙_ D)).hom : 𝟙_ D ⊗ (𝟙_ D ⊗ 𝟙_ D) ⟶ 𝟙_ D ⊗ 𝟙_ D) := by
  simp only [frontSwap, braiding_tensorUnit_left]
  monoidal

private lemma frontSwap_unit_assoc {Z : D} (h : 𝟙_ D ⊗ 𝟙_ D ⟶ Z) :
    frontSwap (𝟙_ D) (𝟙_ D) (𝟙_ D) ≫ (𝟙_ D ◁ (λ_ (𝟙_ D)).hom) ≫ h =
      (𝟙_ D ◁ (λ_ (𝟙_ D)).hom) ≫ h := by
  rw [← Category.assoc, frontSwap_unit]

variable (del : ∀ A : D, A ⟶ 𝟙_ D)

/-- The deletion of every factor of $\bigotimes_i A_i$, built from the deletion `del` of each
factor. -/
def deleteAll : {n : ℕ} → (A : Fin n → D) → (finTensor A ⟶ 𝟙_ D)
  | 0, _ => 𝟙 _
  | _ + 1, A => (del (A 0) ⊗ₘ deleteAll (fun i => A i.succ)) ≫ (λ_ _).hom

/-- The rearrangement of an injection followed by a family of morphisms. It moves the input
`φ 0` to the front, recurses on the remaining positions, and deletes the inputs outside the
image of `φ` with `del`. With identities for `e` it is WWM's rearrangement $[\varphi]_A$ of an
injection. -/
def injectTensor : {m n : ℕ} → (φ : Fin m ↪ Fin n) → {A : Fin n → D} → {B : Fin m → D} →
    (∀ j, A (φ j) ⟶ B j) → (finTensor A ⟶ finTensor B)
  | 0, _, _, A, _, _ => deleteAll del A
  | _ + 1, 0, φ, _, _, _ => (φ 0).elim0
  | _ + 1, _ + 1, φ, A, _, e =>
    extractAt (φ 0) A ≫ (e 0 ⊗ₘ injectTensor (embRemove φ 0)
      (fun j => eqToHom (removeAt_embRemove_zero φ A j) ≫ e j.succ))

/-- The rearrangement of the injection from the empty domain deletes every factor. -/
lemma injectTensor_zero {n : ℕ} (φ : Fin 0 ↪ Fin n) {A : Fin n → D} {B : Fin 0 → D}
    (e : ∀ j, A (φ j) ⟶ B j) : injectTensor del φ e = deleteAll del A := rfl

/-- The defining recursion of `injectTensor`: move the input `φ 0` to the front and rearrange
the rest. -/
lemma injectTensor_succ {m n : ℕ} (φ : Fin (m + 1) ↪ Fin (n + 1)) {A : Fin (n + 1) → D}
    {B : Fin (m + 1) → D} (e : ∀ j, A (φ j) ⟶ B j) :
    injectTensor del φ e = extractAt (φ 0) A ≫ (e 0 ⊗ₘ injectTensor del (embRemove φ 0)
      (fun j => eqToHom (removeAt_embRemove_zero φ A j) ≫ e j.succ)) := rfl

/-- Two injections that agree pointwise have the same rearrangement, up to the transport of
the family of morphisms. -/
lemma injectTensor_congr {m n : ℕ} (φ φ' : Fin m ↪ Fin n) (h : ∀ j, φ j = φ' j)
    {A : Fin n → D} {B : Fin m → D} (e : ∀ j, A (φ j) ⟶ B j) :
    injectTensor del φ e =
      injectTensor del φ' (fun j => eqToHom (congrArg A (h j).symm) ≫ e j) := by
  obtain rfl := Function.Embedding.ext h
  simp

private lemma eqToHom_injectTensor {m n : ℕ} (φ : Fin m ↪ Fin n) {A A' : Fin n → D} (h : A = A')
    {B : Fin m → D} (e : ∀ j, A' (φ j) ⟶ B j) :
    eqToHom (congrArg finTensor h) ≫ injectTensor del φ e =
      injectTensor del φ (fun j => eqToHom (congrFun h (φ j)) ≫ e j) := by
  subst h
  simp

/-- The rearrangements of two pointwise equal families of morphisms are equal. -/
lemma injectTensor_ext {m n : ℕ} (φ : Fin m ↪ Fin n) {A : Fin n → D} {B : Fin m → D}
    {e e' : ∀ j, A (φ j) ⟶ B j} (h : ∀ j, e j = e' j) :
    injectTensor del φ e = injectTensor del φ e' :=
  congrArg _ (funext h)

/-- The rearrangement of the identity injection is the product of the family of morphisms. -/
theorem injectTensor_refl : {n : ℕ} → {A B : Fin n → D} →
    (e : ∀ j, A (Function.Embedding.refl (Fin n) j) ⟶ B j) →
    injectTensor del (Function.Embedding.refl (Fin n)) e = finTensorMap (A := A) (B := B) e
  | 0, _, _, _ => rfl
  | n + 1, A, B, e => by
    refine (injectTensor_succ del (Function.Embedding.refl _) e).trans ?_
    rw [injectTensor_congr _ _ (Function.Embedding.refl _)
      (fun j => embRemove_eq _ _ (by simp)), injectTensor_refl]
    refine (Category.id_comp _).trans (Eq.trans ?_ (finTensorMap_succ (A := A) (B := B) e).symm)
    congr 2
    funext j
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

/-- The injection that fixes position zero and acts as `ψ` on the others. -/
def embExtendZero {m n : ℕ} (ψ : Fin m ↪ Fin n) : Fin (m + 1) ↪ Fin (n + 1) where
  toFun i := Fin.cases 0 (fun j => (ψ j).succ) i
  inj' i i' h := by
    induction i using Fin.cases <;> induction i' using Fin.cases <;>
      simp_all [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, ψ.injective.eq_iff]

/-- The injection `embExtendZero ψ` fixes position zero. -/
@[simp] lemma embExtendZero_zero {m n : ℕ} (ψ : Fin m ↪ Fin n) : embExtendZero ψ 0 = 0 := rfl

/-- The injection `embExtendZero ψ` acts as `ψ` on the positions after zero. -/
@[simp] lemma embExtendZero_succ {m n : ℕ} (ψ : Fin m ↪ Fin n) (j : Fin m) :
    embExtendZero ψ j.succ = (ψ j).succ := rfl

/-- The injection `ψ` followed by the shift of every position by one, which leaves position
zero out of the image. -/
def embShift {m n : ℕ} (ψ : Fin m ↪ Fin n) : Fin m ↪ Fin (n + 1) :=
  ψ.trans ⟨Fin.succ, Fin.succ_injective _⟩

/-- The injection `embShift ψ` sends `j` to the successor of `ψ j`. -/
@[simp] lemma embShift_apply {m n : ℕ} (ψ : Fin m ↪ Fin n) (j : Fin m) :
    embShift ψ j = (ψ j).succ := rfl

/-- An injection that fixes position zero rearranges the factors after the first. -/
theorem injectTensor_embExtendZero {m n : ℕ} (ψ : Fin m ↪ Fin n) {A : Fin (n + 1) → D}
    {B : Fin (m + 1) → D} (e : ∀ j, A (embExtendZero ψ j) ⟶ B j) :
    injectTensor del (embExtendZero ψ) e =
      (e 0 ⊗ₘ injectTensor del ψ (fun j => e j.succ) : finTensor A ⟶ finTensor B) := by
  rw [injectTensor_succ, injectTensor_congr _ _ ψ (fun j => embRemove_eq _ _
    (by simp only [embExtendZero_zero, Fin.zero_succAbove, embExtendZero_succ]))]
  refine (Category.id_comp _).trans ?_
  congr 2
  funext j
  erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

private lemma frontSwap_unit_left (Y Z : D) :
    frontSwap (𝟙_ D) Y Z ≫ (Y ◁ (λ_ Z).hom) = (λ_ (Y ⊗ Z)).hom := by
  simp only [frontSwap, braiding_tensorUnit_left]
  monoidal

private lemma frontSwap_delete_aux (X : D) {W Y Y' Z Z' : D} (x : W ⟶ Y ⊗ Z) (d : X ⟶ 𝟙_ D)
    (f : Y ⟶ Y') (g : Z ⟶ Z') :
    ((X ◁ x) ≫ frontSwap X Y Z) ≫ (f ⊗ₘ ((d ⊗ₘ g) ≫ (λ_ Z').hom)) =
      (d ⊗ₘ (x ≫ (f ⊗ₘ g))) ≫ (λ_ _).hom := by
  rw [tensorHom_comp_right d, Category.assoc, Category.assoc]
  congr 1
  rw [show f ⊗ₘ ((d ⊗ₘ g) ≫ (λ_ Z').hom) = (f ⊗ₘ (d ⊗ₘ g)) ≫ (Y' ◁ (λ_ Z').hom) by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id],
    ← frontSwap_naturality_assoc, frontSwap_unit_left]

/-- An injection that leaves position zero out of its image deletes the first factor and
rearranges the others. -/
theorem injectTensor_embShift : {m n : ℕ} → (ψ : Fin m ↪ Fin n) → {A : Fin (n + 1) → D} →
    {B : Fin m → D} → (e : ∀ j, A (embShift ψ j) ⟶ B j) →
    injectTensor del (embShift ψ) e =
      ((del (A 0) ⊗ₘ injectTensor del ψ e) ≫ (λ_ _).hom : finTensor A ⟶ finTensor B)
  | 0, _, _, _, _, _ => rfl
  | _ + 1, 0, ψ, _, _, _ => (ψ 0).elim0
  | m + 1, n + 1, ψ, A, B, e => by
    have hψ : ∀ j, embRemove (embShift ψ) 0 j = embShift (embRemove ψ 0) j := fun j =>
      embRemove_eq _ _ (by
        rw [embShift_apply, embShift_apply, embShift_apply, Fin.succ_succAbove_succ,
          succAbove_embRemove, Fin.zero_succAbove])
    rw [injectTensor_succ, injectTensor_congr _ _ _ hψ, injectTensor_embShift]
    refine Eq.trans (frontSwap_delete_aux (A 0) (extractAt (ψ 0) (fun i => A i.succ)) _ _ _)
      ?_
    congr 3
    congr 1
    apply injectTensor_ext
    intro j
    exact eqToHom_trans_assoc _ _ _

/-- The injective rearrangement of a bijection is its rearrangement. -/
theorem injectTensor_toEmbedding : {m n : ℕ} → (σ : Fin m ≃ Fin n) → {A : Fin n → D} →
    {B : Fin m → D} → (e : ∀ j, A (σ j) ⟶ B j) →
    injectTensor del σ.toEmbedding e = permuteTensor σ e
  | 0, 0, _, _, _, _ => rfl
  | 0, _ + 1, σ, _, _, _ => (σ.symm 0).elim0
  | _ + 1, 0, σ, _, _, _ => (σ 0).elim0
  | m + 1, n + 1, σ, A, B, e => by
    have h : ∀ j, embRemove σ.toEmbedding 0 j = (equivRemove σ 0).toEmbedding j := fun j =>
      embRemove_eq _ _ (by simp [succAbove_equivRemove])
    rw [injectTensor_succ, permuteTensor_succ, injectTensor_congr _ _ _ h, injectTensor_toEmbedding]
    congr 2
    apply permuteTensor_ext
    intro j
    exact eqToHom_trans_assoc _ _ _

variable {del} (hdel : ∀ {A B : D} (f : A ⟶ B), f ≫ del B = del A)
include hdel

omit [SymmetricCategory D] in
/-- The deletion of every factor absorbs a family of morphisms. -/
theorem finTensorMap_deleteAll : {n : ℕ} → {A B : Fin n → D} → (f : ∀ i, A i ⟶ B i) →
    finTensorMap f ≫ deleteAll del B = deleteAll del A
  | 0, _, _, _ => Category.id_comp _
  | n + 1, A, B, f => by
    change (f 0 ⊗ₘ finTensorMap (fun i => f i.succ)) ≫
      (del (B 0) ⊗ₘ deleteAll del (fun i => B i.succ)) ≫ (λ_ _).hom = _
    rw [tensorHom_comp_tensorHom_assoc, hdel]
    exact congrArg (fun k => (del (A 0) ⊗ₘ k) ≫ (λ_ _).hom) (finTensorMap_deleteAll _)

omit hdel in
/-- Moving a factor to the front and deleting every factor is deleting every factor. -/
theorem extractAt_deleteAll : {n : ℕ} → (p : Fin (n + 1)) → (A : Fin (n + 1) → D) →
    extractAt p A ≫ (del (A p) ⊗ₘ deleteAll del (removeAt p A)) ≫ (λ_ _).hom = deleteAll del A
  | n, p, A => by
    induction p using Fin.cases with
    | zero => exact Category.id_comp _
    | succ p =>
      cases n with
      | zero => exact p.elim0
      | succ k =>
      change ((A 0 ◁ extractAt p (fun i => A i.succ)) ≫ frontSwap _ _ _) ≫
          (del (A p.succ) ⊗ₘ ((del (A 0) ⊗ₘ deleteAll del (removeAt p (fun i => A i.succ))) ≫
            (λ_ _).hom)) ≫ (λ_ _).hom =
        (del (A 0) ⊗ₘ deleteAll del (fun i => A i.succ)) ≫ (λ_ _).hom
      rw [← extractAt_deleteAll p (fun i => A i.succ), tensorHom_comp_right (del (A 0)),
        Category.assoc, Category.assoc]
      congr 1
      set dA := deleteAll del (removeAt p (fun i => A i.succ))
      have e₁ : ∀ X : D, ∀ (g : A p.succ ⟶ X)
          (k : A 0 ⊗ finTensor (removeAt p (fun i => A i.succ)) ⟶
          𝟙_ D ⊗ 𝟙_ D), g ⊗ₘ (k ≫ (λ_ (𝟙_ D)).hom) = (g ⊗ₘ k) ≫ (X ◁ (λ_ (𝟙_ D)).hom) := by
        intro X g k
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
      rw [e₁, Category.assoc, ← frontSwap_naturality_assoc, frontSwap_unit_assoc,
        ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]

omit hdel in
/-- An injective rearrangement followed by moving output `q` to the front equals moving input
`φ q` to the front followed by the rearrangement of the remaining positions. -/
theorem injectTensor_extractAt : {m n : ℕ} → (φ : Fin (m + 1) ↪ Fin (n + 1)) →
    {A : Fin (n + 1) → D} → {B : Fin (m + 1) → D} → (e : ∀ j, A (φ j) ⟶ B j) →
    (q : Fin (m + 1)) →
    injectTensor del φ e ≫ extractAt q B = extractAt (φ q) A ≫ (e q ⊗ₘ
      injectTensor del (embRemove φ q) (fun i => eqToHom (removeAt_embRemove φ A q i) ≫
        e (q.succAbove i) ≫ eqToHom (removeAt_apply q B i).symm))
  | m, n, φ, A, B, e, q => by
    induction q using Fin.cases with
    | zero =>
      rw [injectTensor_succ]
      refine (Category.comp_id _).trans ?_
      congr 2
      apply injectTensor_ext
      intro i
      erw [eqToHom_refl, Category.comp_id]
      rfl
    | succ q =>
      cases m with
      | zero => exact q.elim0
      | succ k =>
      cases n with
      | zero =>
        exact absurd (φ.injective ((Fin.fin_one_eq_zero _).trans (Fin.fin_one_eq_zero _).symm))
          (Fin.succ_ne_zero q).symm
      | succ l =>
      have hr : (φ 0).succAbove (embRemove φ 0 q) = φ q.succ := succAbove_embRemove φ 0 q
      have hb : (φ q.succ).succAbove (embRemove φ q.succ 0) = φ 0 := by
        rw [succAbove_embRemove, Fin.succ_succAbove_zero]
      have h₁ : A (φ q.succ) = removeAt (φ 0) A (embRemove φ 0 q) :=
        (removeAt_embRemove φ A 0 q).symm
      have h₂ : removeAt (φ q.succ) A (embRemove φ q.succ 0) = A (φ 0) := by
        rw [removeAt_embRemove, Fin.succ_succAbove_zero]
      change (extractAt (φ 0) A ≫ (e 0 ⊗ₘ injectTensor del (embRemove φ 0) _)) ≫
          ((B 0 ◁ extractAt q (fun i => B i.succ)) ≫ frontSwap _ _ _) =
        extractAt (φ q.succ) A ≫ (e q.succ ⊗ₘ
          (extractAt (embRemove φ q.succ 0) (removeAt (φ q.succ) A) ≫
            (_ ⊗ₘ injectTensor del (embRemove (embRemove φ q.succ) 0) _)))
      rw [Category.assoc, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, Category.comp_id, injectTensor_extractAt,
        tensorHom_comp_right, Category.assoc, frontSwap_naturality,
        reassoc_of% (extractAt_extractAt _ _ _ _ A hr hb h₁ h₂ (removeAt_removeAt hr hb A)),
        tensorHom_comp_right]
      have hψ : ∀ i, embRemove (embRemove φ 0) q i =
          embRemove (embRemove φ q.succ) 0 i := by
        intro i
        apply embRemove_eq
        apply Fin.succAbove_right_injective (p := φ 0)
        rw [succAbove_embRemove φ 0 (q.succAbove i), ← succAbove_succAbove_comm hr hb,
          succAbove_embRemove (embRemove φ q.succ) 0 i, succAbove_embRemove φ q.succ]
        simp
      congr 2
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      congr 1
      · simp
      · congr 1
        · exact eqToHom_conj_left e (Fin.succ_succAbove_zero q).symm _ _ _
        · rw [eqToHom_injectTensor _ _ (removeAt_removeAt hr hb A),
            injectTensor_congr _ _ _ hψ]
          apply injectTensor_ext
          intro i
          simp only [Category.assoc, eqToHom_trans_assoc]
          exact eqToHom_conj e (Fin.succ_succAbove_succ q i).symm _ _ _ _

/-- An injective rearrangement followed by deleting every factor is deleting every factor. -/
theorem injectTensor_deleteAll : {m n : ℕ} → (φ : Fin m ↪ Fin n) → {A : Fin n → D} →
    {B : Fin m → D} → (e : ∀ j, A (φ j) ⟶ B j) →
    injectTensor del φ e ≫ deleteAll del B = deleteAll del A
  | 0, _, _, _, _, _ => Category.comp_id _
  | _ + 1, 0, φ, _, _, _ => (φ 0).elim0
  | m + 1, n + 1, φ, A, B, e => by
    change (extractAt (φ 0) A ≫ (e 0 ⊗ₘ injectTensor del (embRemove φ 0) _)) ≫
      ((del (B 0) ⊗ₘ deleteAll del (fun i => B i.succ)) ≫ (λ_ _).hom) = _
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, hdel, injectTensor_deleteAll,
      extractAt_deleteAll]

/-- The injective rearrangement is contravariant in the injection, with the families of
morphisms composed. -/
theorem injectTensor_comp : {k m n : ℕ} → (φ : Fin m ↪ Fin n) → (ψ : Fin k ↪ Fin m) →
    {A : Fin n → D} → {B : Fin m → D} → {C : Fin k → D} →
    (e : ∀ j, A (φ j) ⟶ B j) → (e' : ∀ l, B (ψ l) ⟶ C l) →
    injectTensor del φ e ≫ injectTensor del ψ e' =
      injectTensor del (ψ.trans φ) (fun l => e (ψ l) ≫ e' l)
  | 0, _, _, φ, _, _, _, _, e, _ => injectTensor_deleteAll hdel φ e
  | _ + 1, 0, _, _, ψ, _, _, _, _, _ => (ψ 0).elim0
  | _ + 1, _ + 1, 0, φ, _, _, _, _, _, _ => (φ 0).elim0
  | k + 1, m + 1, n + 1, φ, ψ, A, B, C, e, e' => by
    change injectTensor del φ e ≫ (extractAt (ψ 0) B ≫
        (e' 0 ⊗ₘ injectTensor del (embRemove ψ 0) _)) =
      extractAt (φ (ψ 0)) A ≫ ((e (ψ 0) ≫ e' 0) ⊗ₘ injectTensor del (embRemove (ψ.trans φ) 0) _)
    rw [← Category.assoc, injectTensor_extractAt, Category.assoc, tensorHom_comp_tensorHom,
      injectTensor_comp]
    have hψ : ∀ i, ((embRemove ψ 0).trans (embRemove φ (ψ 0))) i =
        embRemove (ψ.trans φ) 0 i := by
      intro i
      symm
      apply embRemove_eq
      simp only [Function.Embedding.trans_apply, succAbove_embRemove]
    rw [injectTensor_congr _ _ _ hψ]
    congr 2
    apply injectTensor_ext
    intro i
    exact eqToHom_conj_comp e (j := ψ i.succ) (succAbove_embRemove ψ 0 i) _ _ _ _ _ _

/-- The injective rearrangement is natural in its domain family. -/
theorem finTensorMap_injectTensor {m n : ℕ} (φ : Fin m ↪ Fin n) {A A' : Fin n → D}
    {B : Fin m → D} (f : ∀ i, A i ⟶ A' i) (e : ∀ j, A' (φ j) ⟶ B j) :
    finTensorMap f ≫ injectTensor del φ e = injectTensor del φ (fun j => f (φ j) ≫ e j) :=
  (congrArg (· ≫ _) (injectTensor_refl del f).symm).trans
    (injectTensor_comp hdel (Function.Embedding.refl _) φ f e)

/-- The injective rearrangement is natural in its codomain family. -/
theorem injectTensor_finTensorMap {m n : ℕ} (φ : Fin m ↪ Fin n) {A : Fin n → D}
    {B B' : Fin m → D} (e : ∀ j, A (φ j) ⟶ B j) (g : ∀ j, B j ⟶ B' j) :
    injectTensor del φ e ≫ finTensorMap g = injectTensor del φ (fun j => e j ≫ g j) :=
  (congrArg (_ ≫ ·) (injectTensor_refl del g).symm).trans
    (injectTensor_comp hdel φ (Function.Embedding.refl _) e g)

end Injective

end Symmetric

end LeanNCD
