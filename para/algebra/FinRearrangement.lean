/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Pi.Monoidal
import Mathlib.Tactic.FinCases
import para.data_structure.Contravariant

/-!
# Rearrangements as the image of Fin maps

A rearrangement of *Weaves, Wires, and Morphisms* (WWM, `deep_sections/3StrideBroadcasted_pure.tex`,
the lift $[X; \eta] = \mathrm{Sp} \circ [\eta]_{(X)} \circ \mathrm{Jn}$) and of *Models are
Morphisms* (the paper, the glued transfer
$[\mu_{s,t}]_{(X_0, \dots, P, \dots, X_{n-1})}$) is written $[\varphi]_{(A_i)}$. The map
$\varphi : \mathrm{Fin}\,m \to \mathrm{Fin}\,n$ says that output $j$ reads input $\varphi(j)$,
and $[\varphi]_A : \bigotimes_{i<n} A_i \to \bigotimes_{j<m} A_{\varphi(j)}$. the diagram library's counterpart
is `Rearrangement` of `data_structure/ProductCategory.py`, formalized as
`data_structure/BroadcastedCategory.lean:Rearrangement`.

Which Fin maps have an image depends on the structure of the category. A bijection needs a
symmetric category, an injection needs a natural deletion as well (a Markov category), and an
arbitrary function needs a natural copy (a cartesian category). `FinMapLevel` names the three
levels and `RearrangementStructure` is a choice of images at one level.

A `RearrangementStructure` asks for functoriality in Fin and naturality in the family, one
arity at a time. It asks for no compatibility with the monoidal product across arities: the
image of a block sum $\varphi \sqcup \psi$ on a concatenated family need not be the
product of the images of $\varphi$ and $\psi$. Its arities are therefore independent. In
vector spaces, for example, multiplying the image of every bijection of `Fin 3` by the sign of
the bijection still gives a rearrangement structure. `para/algebra/TapedRearrangement.lean`
pins the images down with its own hypotheses `FinAction.GeneratedByBraiding` and
`FinAction.GeneratedByDeletion`, which fix the image of every adjacent exchange and of every
deletion of a last factor.

`SymmetricHasBijectionRearrangements` and `NaturalDeletionHasInjectionRearrangements` state
that a symmetric monoidal category has a structure at the bijection level, and that one with a
natural deletion has a structure at the injection level. Both are proved in
`para/algebra/SymmetricActionRearrangement.lean`, which imports this file, by
`symmetricHasBijectionRearrangements` and `naturalDeletionHasInjectionRearrangements`.

On a reverse chain the category is $\mathcal{C}^{\mathrm{op}}$, so a rearrangement of the chain
read in $\mathcal{C}$ points the other way. The image of the copy is a merge
$A \otimes A \to A$ and the image of the deletion is a creation $\mathbf{1} \to A$
(`reverseMerge`, `reverseCreate`).

A taped object is a family of objects, one on each chain, and its product is formed on each
chain. `chainwiseRearrange` applies one Fin map on every chain, each chain reading it with its
own variance.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory Opposite

universe w v u

section FinTensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The ordered product $\bigotimes_{i<n} A_i = A_0 \otimes (A_1 \otimes (\cdots \otimes
\mathbf{1}))$ of a family of objects. -/
def finTensor {n : ℕ} (A : Fin n → C) : C :=
  match n, A with
  | 0, _ => 𝟙_ C
  | _ + 1, A => A 0 ⊗ finTensor (fun i => A i.succ)

/-- The ordered product of the empty family is the unit. -/
@[simp]
theorem finTensor_zero (A : Fin 0 → C) : finTensor A = 𝟙_ C := rfl

/-- The ordered product of a family of length `n + 1` is its first object times the product of
the rest. -/
theorem finTensor_succ {n : ℕ} (A : Fin (n + 1) → C) :
    finTensor A = A 0 ⊗ finTensor (fun i => A i.succ) := rfl

/-- The ordered product $\bigotimes_{i<n} f_i$ of a family of morphisms. -/
def finTensorMap {n : ℕ} {A B : Fin n → C} (f : ∀ i, A i ⟶ B i) : finTensor A ⟶ finTensor B :=
  match n, A, B, f with
  | 0, _, _, _ => 𝟙 _
  | _ + 1, _, _, f => f 0 ⊗ₘ finTensorMap (fun i => f i.succ)

/-- The ordered product of a family of morphisms of length `n + 1` is its first morphism times
the product of the rest. -/
theorem finTensorMap_succ {n : ℕ} {A B : Fin (n + 1) → C} (f : ∀ i, A i ⟶ B i) :
    finTensorMap f = f 0 ⊗ₘ finTensorMap (fun i => f i.succ) := rfl

/-- The ordered product of identities is the identity. -/
@[simp]
theorem finTensorMap_id {n : ℕ} (A : Fin n → C) :
    finTensorMap (fun i => 𝟙 (A i)) = 𝟙 (finTensor A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finTensorMap_succ, ih]
    exact id_tensorHom_id _ _

/-- The ordered product of composites is the composite of the ordered products. -/
theorem finTensorMap_comp {n : ℕ} {A B D : Fin n → C} (f : ∀ i, A i ⟶ B i)
    (g : ∀ i, B i ⟶ D i) : finTensorMap (fun i => f i ≫ g i) = finTensorMap f ≫ finTensorMap g := by
  induction n with
  | zero => exact (Category.comp_id _).symm
  | succ n ih =>
    rw [finTensorMap_succ, finTensorMap_succ, finTensorMap_succ, ih (fun i => f i.succ)
      (fun i => g i.succ)]
    exact (tensorHom_comp_tensorHom _ _ _ _).symm

end FinTensor

/-- The three sub-categories of Fin whose maps a rearrangement can be the image of: the
bijections, the injections and all functions. -/
inductive FinMapLevel
  | bijections
  | injections
  | functions
  deriving DecidableEq, Repr

namespace FinMapLevel

/-- The Fin maps of a level. -/
def admits : FinMapLevel → ∀ {m n : ℕ}, (Fin m → Fin n) → Prop
  | bijections, _, _, φ => Function.Bijective φ
  | injections, _, _, φ => Function.Injective φ
  | functions, _, _, _ => True

/-- Every level admits the identity. -/
theorem admits_id (L : FinMapLevel) (n : ℕ) : L.admits (fun i : Fin n => i) := by
  cases L
  exacts [Function.bijective_id, Function.injective_id, trivial]

/-- Every level admits the composite of two maps it admits. -/
theorem admits_comp (L : FinMapLevel) {k m n : ℕ} {φ : Fin m → Fin n} {ψ : Fin k → Fin m}
    (hφ : L.admits φ) (hψ : L.admits ψ) : L.admits (fun l => φ (ψ l)) := by
  cases L
  exacts [hφ.comp hψ, hφ.comp hψ, trivial]

/-- The levels are ordered, bijections below injections below functions. -/
theorem admits_mono {m n : ℕ} {φ : Fin m → Fin n} :
    (bijections.admits φ → injections.admits φ) ∧ (injections.admits φ → functions.admits φ) :=
  ⟨fun h => h.1, fun _ => trivial⟩

end FinMapLevel

/-- The Fin map `swap : 2 → 2`, whose image is the braiding. -/
def swapFinMap : Fin 2 → Fin 2 := ![1, 0]

/-- The Fin map `! : 0 → 1`, whose image is the deletion. -/
def deleteFinMap : Fin 0 → Fin 1 := Fin.elim0

/-- The Fin map `∇ : 2 → 1`, whose image is the copy. -/
def copyFinMap : Fin 2 → Fin 1 := fun _ => 0

/-- The swap is a bijection. -/
theorem swapFinMap_bijective : Function.Bijective swapFinMap := by
  constructor
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [swapFinMap]
  · intro b
    fin_cases b
    exacts [⟨1, rfl⟩, ⟨0, rfl⟩]

/-- The map `! : 0 → 1` is injective. -/
theorem deleteFinMap_injective : Function.Injective deleteFinMap := fun a => a.elim0

/-- The map `∇ : 2 → 1` is not injective, so the injection level does not admit it. -/
theorem copyFinMap_not_injective : ¬ Function.Injective copyFinMap := fun h =>
  absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide)

/-- The map `! : 0 → 1` is not surjective, so the bijection level does not admit it. -/
theorem deleteFinMap_not_surjective : ¬ Function.Surjective deleteFinMap := fun h =>
  (h 0).elim fun a _ => a.elim0

section Structure

variable (L : FinMapLevel) (D : Type u) [Category.{v} D] [MonoidalCategory D]

/-- A choice of rearrangement $[\varphi]_A : \bigotimes_i A_i \to \bigotimes_j A_{\varphi(j)}$
for every Fin map of the level `L`, contravariant in Fin and natural in the family. WWM states
both laws for the lift of a reindexing, $[X; \rho \circ \eta] = [X; \eta] \circ [X; \rho]$ and
$[f; Q] \circ [Y; \eta] = [X; \eta] \circ [f; P]$
(`deep_sections/3StrideBroadcasted_pure.tex`, the proposition after the definition of the
array category).

The laws hold one arity at a time. The structure asks for no compatibility with the monoidal
product: the image of a block sum $\varphi \sqcup \psi$ on a concatenated family is not
required to be the product of the images. Its arities are therefore independent, so that in
vector spaces the images of the bijections of `Fin 3` can be multiplied by the sign of the
bijection and still form a structure. `para/algebra/TapedRearrangement.lean` fixes the images
of the generators with the hypotheses `FinAction.GeneratedByBraiding` and
`FinAction.GeneratedByDeletion`. -/
structure RearrangementStructure where
  /-- The rearrangement $[\varphi]_A$. -/
  map : ∀ {m n : ℕ} (φ : Fin m → Fin n), L.admits φ → ∀ A : Fin n → D,
    finTensor A ⟶ finTensor (fun j => A (φ j))
  map_id : ∀ {n : ℕ} (A : Fin n → D), map (fun i => i) (L.admits_id n) A = 𝟙 _
  map_comp : ∀ {k m n : ℕ} (φ : Fin m → Fin n) (ψ : Fin k → Fin m) (hφ : L.admits φ)
    (hψ : L.admits ψ) (A : Fin n → D),
    map (fun l => φ (ψ l)) (L.admits_comp hφ hψ) A = map φ hφ A ≫ map ψ hψ (fun j => A (φ j))
  naturality : ∀ {m n : ℕ} (φ : Fin m → Fin n) (hφ : L.admits φ) {A B : Fin n → D}
    (f : ∀ i, A i ⟶ B i),
    finTensorMap f ≫ map φ hφ B = map φ hφ A ≫ finTensorMap (fun j => f (φ j))

variable {L D}

/-- A rearrangement structure restricts to every lower level. -/
def RearrangementStructure.restrict {L' : FinMapLevel}
    (h : ∀ {m n : ℕ} (φ : Fin m → Fin n), L'.admits φ → L.admits φ)
    (R : RearrangementStructure L D) : RearrangementStructure L' D where
  map φ hφ A := R.map φ (h φ hφ) A
  map_id A := R.map_id A
  map_comp φ ψ hφ hψ A := R.map_comp φ ψ (h φ hφ) (h ψ hψ) A
  naturality φ hφ _ _ f := R.naturality φ (h φ hφ) f

/-- The image of `deleteFinMap` at an object, $A \otimes \mathbf{1} \to \mathbf{1}$. -/
def RearrangementStructure.delete (R : RearrangementStructure L D)
    (h : L.admits deleteFinMap) (A : D) : A ⊗ 𝟙_ D ⟶ 𝟙_ D :=
  R.map deleteFinMap h (fun _ : Fin 1 => A)

/-- A rearrangement structure that has the image of `! : 0 → 1` has a natural deletion, so the
monoidal unit is the codomain of a natural transformation from every object. A Markov
category has this property and a symmetric category need not. -/
theorem RearrangementStructure.delete_natural (R : RearrangementStructure L D)
    (h : L.admits deleteFinMap) {A B : D} (f : A ⟶ B) :
    (f ▷ 𝟙_ D) ≫ R.delete h B = R.delete h A := by
  have := R.naturality deleteFinMap h (A := (fun _ : Fin 1 => A)) (B := (fun _ : Fin 1 => B))
    (fun _ => f)
  simp only [finTensorMap_succ, finTensor_zero] at this
  rw [← tensorHom_id]
  exact this.trans (Category.comp_id _)

/-- The image of `copyFinMap` at an object, $A \otimes \mathbf{1} \to A \otimes (A \otimes
\mathbf{1})$. -/
def RearrangementStructure.copy (R : RearrangementStructure L D)
    (h : L.admits copyFinMap) (A : D) : A ⊗ 𝟙_ D ⟶ A ⊗ (A ⊗ 𝟙_ D) :=
  R.map copyFinMap h (fun _ : Fin 1 => A)

/-- A rearrangement structure that has the image of `∇ : 2 → 1` has a copy natural in every
morphism. Fox's theorem makes a symmetric category cartesian when it has a natural copy and
deletion that are counital, coassociative and compatible with the monoidal product. The
structure gives the naturality, and the counit law by `copy_counit`. It does not give the
compatibility with the monoidal product, since its arities are independent, so the structure
alone does not make the category cartesian. -/
theorem RearrangementStructure.copy_natural (R : RearrangementStructure L D)
    (h : L.admits copyFinMap) {A B : D} (f : A ⟶ B) :
    (f ⊗ₘ 𝟙 (𝟙_ D)) ≫ R.copy h B = R.copy h A ≫ (f ⊗ₘ (f ⊗ₘ 𝟙 (𝟙_ D))) :=
  R.naturality copyFinMap h (A := (fun _ : Fin 1 => A)) (B := (fun _ : Fin 1 => B)) (fun _ => f)

/-- The copy is counital: deleting the second copy, the image of the Fin map $0 \mapsto 0$
from $1$ to $2$, gives the identity, since the composite Fin map is the identity. -/
theorem RearrangementStructure.copy_counit (R : RearrangementStructure L D)
    (h : L.admits copyFinMap) (h₀ : L.admits (fun _ : Fin 1 => (0 : Fin 2))) (A : D) :
    R.copy h A ≫ R.map (fun _ : Fin 1 => (0 : Fin 2)) h₀ (fun _ : Fin 2 => A) = 𝟙 _ := by
  have hid : (fun l : Fin 1 => copyFinMap ((fun _ : Fin 1 => (0 : Fin 2)) l)) = fun l => l := by
    funext l
    exact (Subsingleton.elim _ _)
  unfold RearrangementStructure.copy
  refine (R.map_comp copyFinMap (fun _ : Fin 1 => (0 : Fin 2)) h h₀
    (fun _ : Fin 1 => A)).symm.trans ?_
  have key : ∀ (ψ : Fin 1 → Fin 1) (hψ : L.admits ψ), ψ = (fun l => l) →
      R.map ψ hψ (fun _ : Fin 1 => A) = 𝟙 _ := by
    rintro ψ hψ rfl
    exact R.map_id _
  exact key _ _ hid

end Structure

section Cartesian

open CartesianMonoidalCategory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The projection $\pi_i : \bigotimes_{k<n} A_k \to A_i$ of a cartesian category. -/
def finProj {n : ℕ} (A : Fin n → C) (i : Fin n) : finTensor A ⟶ A i :=
  match n, A, i with
  | 0, _, i => i.elim0
  | _ + 1, A, i => Fin.cases (motive := fun i => finTensor A ⟶ A i) (fst _ _)
      (fun i => snd _ _ ≫ finProj (fun k => A k.succ) i) i

/-- The projection onto position zero is the first projection. -/
@[simp]
theorem finProj_zero {n : ℕ} (A : Fin (n + 1) → C) : finProj A 0 = fst _ _ := rfl

/-- The projection onto a later position factors through the second projection. -/
@[simp]
theorem finProj_succ {n : ℕ} (A : Fin (n + 1) → C) (i : Fin n) :
    finProj A i.succ = snd _ _ ≫ finProj (fun k => A k.succ) i := rfl

/-- The morphism into $\bigotimes_{k<n} A_k$ with components $g_k$. -/
def finLift {n : ℕ} {Z : C} {A : Fin n → C} (g : ∀ i, Z ⟶ A i) : Z ⟶ finTensor A :=
  match n, A, g with
  | 0, _, _ => toUnit Z
  | _ + 1, _, g => lift (g 0) (finLift (fun i => g i.succ))

/-- The position `i` of `finLift g` is `g i`. -/
@[reassoc (attr := simp)]
theorem finLift_proj {n : ℕ} {Z : C} {A : Fin n → C} (g : ∀ i, Z ⟶ A i) (i : Fin n) :
    finLift g ≫ finProj A i = g i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · exact lift_fst _ _
    · change lift _ _ ≫ (snd _ _ ≫ finProj _ i) = _
      rw [← Category.assoc, lift_snd]
      exact ih _ i

/-- Two morphisms into an ordered product of a cartesian category agree when every projection
agrees. -/
theorem finHom_ext {n : ℕ} {Z : C} {A : Fin n → C} {f g : Z ⟶ finTensor A}
    (h : ∀ i, f ≫ finProj A i = g ≫ finProj A i) : f = g := by
  induction n with
  | zero => exact toUnit_unique f g
  | succ n ih =>
    apply CartesianMonoidalCategory.hom_ext
    · exact h 0
    · refine ih (fun i => ?_)
      exact (Category.assoc _ _ _).trans ((h i.succ).trans (Category.assoc _ _ _).symm)

/-- The ordered product of morphisms acts on each position. -/
@[reassoc (attr := simp)]
theorem finTensorMap_proj {n : ℕ} {A B : Fin n → C} (f : ∀ i, A i ⟶ B i) (i : Fin n) :
    finTensorMap f ≫ finProj B i = finProj A i ≫ f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · exact tensorHom_fst _ _
    · change (f 0 ⊗ₘ finTensorMap (fun k => f k.succ)) ≫ (snd _ _ ≫ finProj (fun k => B k.succ) i) =
        (snd _ _ ≫ finProj (fun k => A k.succ) i) ≫ f i.succ
      rw [← Category.assoc, tensorHom_snd, Category.assoc, ih, Category.assoc]

/-- The rearrangement $[\varphi]_A$ of a cartesian category, the morphism whose $j$-th
projection is $\pi_{\varphi(j)}$. It exists for every function `φ`. At a constant family it
is the reindexing `reindex φ` of `algebra/LiftFin.lean`, by `reindex_eq_rearrange` of
`para/algebra/LiftRearrangement.lean`. -/
def rearrange {m n : ℕ} (φ : Fin m → Fin n) (A : Fin n → C) :
    finTensor A ⟶ finTensor (fun j => A (φ j)) :=
  finLift (fun j => finProj A (φ j))

/-- The position `j` of the rearrangement of `φ` is the position `φ j` of its input. -/
@[reassoc (attr := simp)]
theorem rearrange_proj {m n : ℕ} (φ : Fin m → Fin n) (A : Fin n → C) (j : Fin m) :
    rearrange φ A ≫ finProj _ j = finProj A (φ j) :=
  finLift_proj _ j

/-- The rearrangement of the identity is the identity. -/
theorem rearrange_id {n : ℕ} (A : Fin n → C) : rearrange (fun i => i) A = 𝟙 (finTensor A) :=
  finHom_ext (fun i => (rearrange_proj _ A i).trans (Category.id_comp _).symm)

/-- The rearrangement is contravariant in Fin, $[\varphi \circ \psi]_A = [\varphi]_A ≫
[\psi]_{A \circ \varphi}$. -/
theorem rearrange_comp {k m n : ℕ} (φ : Fin m → Fin n) (ψ : Fin k → Fin m) (A : Fin n → C) :
    rearrange (fun l => φ (ψ l)) A = rearrange φ A ≫ rearrange ψ (fun j => A (φ j)) :=
  finHom_ext (fun i => by simp)

/-- The rearrangement is natural in the family, $\bigotimes f ≫ [\varphi]_B = [\varphi]_A ≫
\bigotimes (f \circ \varphi)$. -/
theorem rearrange_natural {m n : ℕ} (φ : Fin m → Fin n) {A B : Fin n → C}
    (f : ∀ i, A i ⟶ B i) :
    finTensorMap f ≫ rearrange φ B = rearrange φ A ≫ finTensorMap (fun j => f (φ j)) :=
  finHom_ext (fun i => by simp)

variable (C) in
/-- A cartesian category has a rearrangement structure at every level. -/
def cartesianRearrangement (L : FinMapLevel) : RearrangementStructure L C where
  map φ _ A := rearrange φ A
  map_id A := rearrange_id A
  map_comp φ ψ _ _ A := rearrange_comp φ ψ A
  naturality φ _ _ _ f := rearrange_natural φ f

/-- The image of `swapFinMap` in a cartesian category is the braiding. -/
theorem rearrange_swap [BraidedCategory C] (A B : C) :
    rearrange swapFinMap ![A, B] = (A ◁ (ρ_ B).hom) ≫ (β_ A B).hom ≫ (B ◁ (ρ_ A).inv) := by
  apply finHom_ext
  intro i
  fin_cases i
  · rw [rearrange_proj]
    change snd _ _ ≫ fst _ _ = (A ◁ (ρ_ B).hom ≫ (β_ A B).hom ≫ B ◁ (ρ_ A).inv) ≫ fst _ _
    simp [rightUnitor_hom]
  · rw [rearrange_proj]
    change fst _ _ = (A ◁ (ρ_ B).hom ≫ (β_ A B).hom ≫ B ◁ (ρ_ A).inv) ≫ (snd _ _ ≫ fst _ _)
    simp [rightUnitor_hom]

/-- The image of `deleteFinMap` in a cartesian category is the unique map to the unit. -/
theorem rearrange_delete (A : C) : rearrange deleteFinMap (fun _ : Fin 1 => A) = toUnit _ :=
  toUnit_unique _ _

/-- The image of `copyFinMap` in a cartesian category is the diagonal. -/
theorem rearrange_copy (A : C) :
    rearrange copyFinMap (fun _ : Fin 1 => A) =
      (ρ_ A).hom ≫ lift (𝟙 A) (𝟙 A) ≫ (A ◁ (ρ_ A).inv) := by
  apply finHom_ext
  intro i
  fin_cases i
  · rw [rearrange_proj]
    change fst _ _ = ((ρ_ A).hom ≫ lift (𝟙 A) (𝟙 A) ≫ A ◁ (ρ_ A).inv) ≫ fst _ _
    simp [rightUnitor_hom]
  · rw [rearrange_proj]
    change fst _ _ = ((ρ_ A).hom ≫ lift (𝟙 A) (𝟙 A) ≫ A ◁ (ρ_ A).inv) ≫ (snd _ _ ≫ fst _ _)
    simp [rightUnitor_hom]

end Cartesian

section Symmetric

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]

/-- The swap is an involution. -/
theorem swapFinMap_involutive (i : Fin 2) : swapFinMap (swapFinMap i) = i := by
  fin_cases i <;> rfl

/-- The image of `swapFinMap` in a symmetric category, the braiding of $A$ and $B$ inside the
ordered product $A \otimes (B \otimes \mathbf{1})$. -/
def symmetricSwap [BraidedCategory D] (A B : D) : A ⊗ (B ⊗ 𝟙_ D) ⟶ B ⊗ (A ⊗ 𝟙_ D) :=
  (A ◁ (ρ_ B).hom) ≫ (β_ A B).hom ≫ (B ◁ (ρ_ A).inv)

/-- In a symmetric category the image of the swap is an involution, as `swapFinMap` is. -/
theorem symmetricSwap_involutive [SymmetricCategory D] (A B : D) :
    symmetricSwap A B ≫ symmetricSwap B A = 𝟙 _ := by
  simp [symmetricSwap]

end Symmetric

section SymmetricLevels

/-- The bijection level of the correspondence: a symmetric category has a rearrangement
structure for the bijections whose image of `swapFinMap` is the braiding. The construction
moves the input $\varphi(0)$ to the front with braidings and recurses. The statement is
proved by `symmetricHasBijectionRearrangements` of
`para/algebra/SymmetricActionRearrangement.lean`, which imports this file. The statement fixes
only the image of the swap of `Fin 2`. Since the arities of a `RearrangementStructure` are
independent, the statement says nothing about the images of the other bijections, although
the structure that the proof builds is the usual one. -/
def SymmetricHasBijectionRearrangements : Prop :=
  ∀ (D : Type u) [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D],
    ∃ R : RearrangementStructure .bijections D, ∀ A B : D,
      R.map swapFinMap swapFinMap_bijective ![A, B] =
        (A ◁ (ρ_ B).hom) ≫ (β_ A B).hom ≫ (B ◁ (ρ_ A).inv)

/-- The injection level of the correspondence: a symmetric category with a deletion natural in
every morphism, such as a Markov category, has a rearrangement structure for the injections
whose image of `deleteFinMap` is the deletion. The statement is proved by
`naturalDeletionHasInjectionRearrangements` of
`para/algebra/SymmetricActionRearrangement.lean`, which imports this file. The statement fixes
only the image of `! : 0 → 1`. -/
def NaturalDeletionHasInjectionRearrangements : Prop :=
  ∀ (D : Type u) [Category.{v} D] [MonoidalCategory D] [SymmetricCategory D]
    (del : ∀ A : D, A ⟶ 𝟙_ D), (∀ {A B : D} (f : A ⟶ B), f ≫ del B = del A) →
    ∃ R : RearrangementStructure .injections D, ∀ A : D,
      R.map deleteFinMap deleteFinMap_injective (fun _ : Fin 1 => A) = del A ▷ 𝟙_ D ≫ (λ_ _).hom

end SymmetricLevels

section Reverse

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A rearrangement structure of a chain of direction `d`, a structure on `C` for a forward
chain and on `Cᵒᵖ` for a reverse chain. -/
abbrev ChainRearrangement (L : FinMapLevel) (d : CovariantOrContravariant) (C : Type u)
    [Category.{v} C] [MonoidalCategory C] :=
  RearrangementStructure L (Directed d C)

/-- The image of `∇ : 2 → 1` on a reverse chain, read as a morphism of `C`. It runs from
$A \otimes (A \otimes \mathbf{1})$ to $A \otimes \mathbf{1}$, against the copy. -/
def reverseCopy {L : FinMapLevel} (R : ChainRearrangement L .contravariant C)
    (h : L.admits copyFinMap) (A : C) : A ⊗ (A ⊗ 𝟙_ C) ⟶ A ⊗ 𝟙_ C :=
  (R.map copyFinMap h (fun _ : Fin 1 => op A)).unop

/-- The copy of a reverse chain read in `C` commutes with every morphism of `C`. -/
theorem reverseCopy_natural {L : FinMapLevel} (R : ChainRearrangement L .contravariant C)
    (h : L.admits copyFinMap) {A B : C} (f : A ⟶ B) :
    reverseCopy R h A ≫ (f ⊗ₘ 𝟙 (𝟙_ C)) = (f ⊗ₘ (f ⊗ₘ 𝟙 (𝟙_ C))) ≫ reverseCopy R h B :=
  congrArg Quiver.Hom.unop
    (R.naturality copyFinMap h (A := fun _ : Fin 1 => op B) (B := fun _ : Fin 1 => op A)
      (fun _ => f.op))

/-- The copy of a reverse chain read in `C`, the merge $A \otimes (A \otimes \mathbf{1}) \to A$.
The image of `∇ : 2 → 1` on the chain is a morphism of $\mathcal{C}^{\mathrm{op}}$, so in
$\mathcal{C}$ it runs from two copies of $A$ to one. In backpropagation the merge is the sum
of two gradients. -/
def reverseMerge {L : FinMapLevel} (R : ChainRearrangement L .contravariant C)
    (h : L.admits copyFinMap) (A : C) : A ⊗ (A ⊗ 𝟙_ C) ⟶ A :=
  reverseCopy R h A ≫ (ρ_ A).hom

/-- The merge of a reverse chain commutes with every morphism of `C`, which is the
naturality of the copy of the chain read in `C`. For gradients, applying a morphism after the
sum equals the sum of the morphism applied to each, so the morphisms of the reverse chain
are additive. -/
theorem reverseMerge_natural {L : FinMapLevel} (R : ChainRearrangement L .contravariant C)
    (h : L.admits copyFinMap) {A B : C} (f : A ⟶ B) :
    reverseMerge R h A ≫ f = (f ⊗ₘ (f ⊗ₘ 𝟙 (𝟙_ C))) ≫ reverseMerge R h B := by
  unfold reverseMerge
  rw [Category.assoc, ← rightUnitor_naturality, ← tensorHom_id, ← Category.assoc,
    reverseCopy_natural, Category.assoc]

/-- The image of `! : 0 → 1` on a reverse chain, read as a morphism of `C`. -/
def reverseDelete {L : FinMapLevel} (R : ChainRearrangement L .contravariant C)
    (h : L.admits deleteFinMap) (A : C) : 𝟙_ C ⟶ A ⊗ 𝟙_ C :=
  (R.map deleteFinMap h (fun _ : Fin 1 => op A)).unop

/-- The deletion of a reverse chain read in `C` commutes with every morphism of `C`. -/
theorem reverseDelete_natural {L : FinMapLevel} (R : ChainRearrangement L .contravariant C)
    (h : L.admits deleteFinMap) {A B : C} (f : A ⟶ B) :
    reverseDelete R h A ≫ (f ⊗ₘ 𝟙 (𝟙_ C)) = 𝟙 _ ≫ reverseDelete R h B :=
  congrArg Quiver.Hom.unop
    (R.naturality deleteFinMap h (A := fun _ : Fin 1 => op B) (B := fun _ : Fin 1 => op A)
      (fun _ => f.op))

/-- The deletion of a reverse chain read in `C`, the creation $\eta_A : \mathbf{1} \to A$. -/
def reverseCreate {L : FinMapLevel} (R : ChainRearrangement L .contravariant C)
    (h : L.admits deleteFinMap) (A : C) : 𝟙_ C ⟶ A :=
  reverseDelete R h A ≫ (ρ_ A).hom

/-- The creation of a reverse chain is natural, $\eta_A ≫ f = \eta_B$. A reverse chain has the
deletion of the injection level only when its category has such a natural element, as the
zero gradient. -/
theorem reverseCreate_natural {L : FinMapLevel} (R : ChainRearrangement L .contravariant C)
    (h : L.admits deleteFinMap) {A B : C} (f : A ⟶ B) :
    reverseCreate R h A ≫ f = reverseCreate R h B := by
  unfold reverseCreate
  rw [Category.assoc, ← rightUnitor_naturality, ← tensorHom_id, ← Category.assoc,
    reverseDelete_natural, Category.id_comp]

end Reverse

section Chainwise

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]
variable {d : I → CovariantOrContravariant} {L : FinMapLevel}

/-- The chainwise product of a family of taped objects, $\bigotimes_{k<n} A_k$ formed on each
chain. The product of the taped category is chainwise (the paper,
appendix "Monoidal Products of Taped Expressions"). -/
def chainwiseTensor {n : ℕ} (A : Fin n → ∀ i, Directed (d i) (C i)) :
    ∀ i, Directed (d i) (C i) :=
  fun i => finTensor (fun k => A k i)

/-- The chainwise product equals the ordered product in the product category. -/
theorem finTensor_pi {n : ℕ} (A : Fin n → ∀ i, Directed (d i) (C i)) :
    finTensor A = chainwiseTensor A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [finTensor_succ, ih]
    rfl

/-- The chainwise product of a family of base morphisms. -/
def chainwiseTensorMap {n : ℕ} {A B : Fin n → ∀ i, Directed (d i) (C i)}
    (f : ∀ k, A k ⟶ B k) : chainwiseTensor A ⟶ chainwiseTensor B :=
  fun i => finTensorMap (fun k => f k i)

/-- The rearrangement of a taped object given by one Fin map `φ`, applied on every chain and
read with the variance of each chain. On a reverse chain it is the rearrangement of
$\mathcal{C}_i^{\mathrm{op}}$, so a copy there is a merge of $\mathcal{C}_i$. -/
def chainwiseRearrange (R : ∀ i, ChainRearrangement L (d i) (C i)) {m n : ℕ}
    (φ : Fin m → Fin n) (hφ : L.admits φ) (A : Fin n → ∀ i, Directed (d i) (C i)) :
    chainwiseTensor A ⟶ chainwiseTensor (fun j => A (φ j)) :=
  fun i => (R i).map φ hφ (fun k => A k i)

/-- The chainwise rearrangement of the identity is the identity. -/
theorem chainwiseRearrange_id (R : ∀ i, ChainRearrangement L (d i) (C i)) {n : ℕ}
    (A : Fin n → ∀ i, Directed (d i) (C i)) :
    chainwiseRearrange R (fun i => i) (L.admits_id n) A = 𝟙 _ :=
  funext fun i => (R i).map_id _

/-- The chainwise rearrangement is contravariant in Fin. -/
theorem chainwiseRearrange_comp (R : ∀ i, ChainRearrangement L (d i) (C i)) {k m n : ℕ}
    (φ : Fin m → Fin n) (ψ : Fin k → Fin m) (hφ : L.admits φ) (hψ : L.admits ψ)
    (A : Fin n → ∀ i, Directed (d i) (C i)) :
    chainwiseRearrange R (fun l => φ (ψ l)) (L.admits_comp hφ hψ) A =
      chainwiseRearrange R φ hφ A ≫ chainwiseRearrange R ψ hψ (fun j => A (φ j)) :=
  funext fun i => (R i).map_comp φ ψ hφ hψ _

/-- The chainwise rearrangement is natural with respect to base morphisms, families of
morphisms of the chains. -/
theorem chainwiseRearrange_natural (R : ∀ i, ChainRearrangement L (d i) (C i)) {m n : ℕ}
    (φ : Fin m → Fin n) (hφ : L.admits φ) {A B : Fin n → ∀ i, Directed (d i) (C i)}
    (f : ∀ k, A k ⟶ B k) :
    chainwiseTensorMap f ≫ chainwiseRearrange R φ hφ B =
      chainwiseRearrange R φ hφ A ≫ chainwiseTensorMap (fun j => f (φ j)) :=
  funext fun i => (R i).naturality φ hφ (fun k => f k i)

/-- The level of the taped category is the meet of the levels of its chains: one Fin map can
be applied chainwise only when every chain admits it. -/
def chainwiseRestrict {Lc : I → FinMapLevel} (R : ∀ i, ChainRearrangement (Lc i) (d i) (C i))
    (h : ∀ i {m n : ℕ} (φ : Fin m → Fin n), L.admits φ → (Lc i).admits φ) :
    ∀ i, ChainRearrangement L (d i) (C i) :=
  fun i => (R i).restrict (h i)

end Chainwise

end LeanNCD
