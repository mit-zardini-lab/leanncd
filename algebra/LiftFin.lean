/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import algebra.Lift
import data_structure.FinReindexing
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Opposites
import Mathlib.Algebra.Group.End

/-!
# Reindexings of Fin acting on a lift

*Weaves, Wires, and Morphisms* defines the reindexing morphism $[X; \eta] : [X; Q] \to [X; P]$
of a morphism $\eta : P \to Q$ of the indexing category
(`deep_sections/3StrideBroadcasted_pure.tex`, Definition "Batch Lifting and Reindexing
Morphisms"), and states in the Lemma "Compositional Properties of the Array Monoidal
Category" that $[X; \rho ; \eta] = [X; \eta] ; [X; \rho]$ and that
$[f; Q] ; [Y; \eta] = [X; \eta] ; [f; P]$ when $f$ is deterministic.

With Fin as the category of reindexings, a function $\varphi : \mathrm{Fin}\ m \to
\mathrm{Fin}\ n$ acts on the lift `liftFunctor C n` of `algebra/Lift.lean` as `reindex φ`,
whose output position `j` reads the input position `φ j`. An arbitrary function copies
and deletes positions, so this file works in a cartesian monoidal category, where every
morphism is deterministic. The permutations of `Fin n` act by isomorphisms, and the lift
of a morphism commutes with them, which is the equivariance of a broadcast.

The weaker structures act through smaller classes of functions. A symmetric monoidal
category carries the bijections, and a semicartesian one, whose deletion is natural, also
carries the order-preserving injections, which delete positions without moving the others.
`Thinning.reindexMono` builds the order-preserving injections in a semicartesian category
and proves them functorial and natural. `SymmetricReindexingConjecture` states the action of
the bijections in a symmetric category, and `InjectiveReindexingConjecture` states the action
of the injections in a semicartesian symmetric one. This file proves both for a cartesian
category (`symmetricReindexing_of_cartesian`, `injectiveReindexing_of_cartesian`).

Both statements are proved in general in `algebra/SymmetricActionLift.lean`, which imports
this file, so this file cannot cite the proofs as declarations. `symmetricReindexing` proves
`SymmetricReindexingConjecture C` for every symmetric monoidal category, and
`injectiveReindexing` proves `InjectiveReindexingConjecture C` for every semicartesian
symmetric monoidal category. The same file states the stronger `InjectiveReindexingStrong`,
which adds the clause on a kept last position, and proves it (`injectiveReindexingStrong`).
The word "Conjecture" stays in the two names because the statements were made before their
proofs and the notes and the draft cite them by these names.

The reindexings of this file agree with the rearrangements `rearrange` of
`para/algebra/FinRearrangement.lean` at a constant family, by `reindex_eq_rearrange` of
`para/algebra/LiftRearrangement.lean`.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe v u

section Cartesian

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

open CartesianMonoidalCategory (fst snd toUnit)

/-- The projection of the lift $[X; n]$ onto its position `i`. -/
def liftProj : (n : ℕ) → (X : C) → Fin n → ((liftFunctor C n).obj X ⟶ X)
  | 0, _, i => i.elim0
  | n + 1, X, i => Fin.lastCases (snd _ _) (fun j => fst _ _ ≫ liftProj n X j) i

/-- The morphism into the lift $[X; n]$ whose position `i` is `g i`. -/
def liftTuple : (n : ℕ) → {X Y : C} → (Fin n → (Y ⟶ X)) → (Y ⟶ (liftFunctor C n).obj X)
  | 0, _, Y, _ => toUnit Y
  | n + 1, _, _, g =>
    CartesianMonoidalCategory.lift (liftTuple n (fun j => g j.castSucc)) (g (Fin.last n))

/-- The projection onto the last position of $[X; n + 1]$ is the second projection. -/
@[simp] lemma liftProj_last (n : ℕ) (X : C) :
    liftProj (n + 1) X (Fin.last n) = snd _ _ := by
  simp [liftProj]

/-- The projection onto an earlier position of $[X; n + 1]$ factors through the first
projection onto $[X; n]$. -/
@[simp] lemma liftProj_castSucc (n : ℕ) (X : C) (j : Fin n) :
    liftProj (n + 1) X j.castSucc = fst _ _ ≫ liftProj n X j := by
  simp [liftProj]

/-- The position `i` of `liftTuple n g` is `g i`. -/
@[reassoc (attr := simp)]
lemma liftTuple_liftProj : (n : ℕ) → {X Y : C} → (g : Fin n → (Y ⟶ X)) → (i : Fin n) →
    liftTuple n g ≫ liftProj n X i = g i
  | 0, _, _, _, i => i.elim0
  | n + 1, X, Y, g, i => by
    induction i using Fin.lastCases with
    | last => simp [liftTuple]
    | cast j => simp [liftTuple, liftTuple_liftProj n]

/-- Two morphisms into a lift agree when they agree at every position. -/
lemma liftHom_ext : (n : ℕ) → {X Y : C} → {f g : Y ⟶ (liftFunctor C n).obj X} →
    (∀ i, f ≫ liftProj n X i = g ≫ liftProj n X i) → f = g
  | 0, _, _, _, _, _ => CartesianMonoidalCategory.toUnit_unique _ _
  | n + 1, X, _, f, g, h => by
    apply CartesianMonoidalCategory.hom_ext
    · exact liftHom_ext n fun j => by
        have := h j.castSucc
        simp only [liftProj_castSucc] at this
        exact (Category.assoc _ _ _).trans (this.trans (Category.assoc _ _ _).symm)
    · simpa using h (Fin.last n)

/-- The lift of a morphism acts on every position: $[f; n] ; \pi_i = \pi_i ; f$. -/
@[reassoc (attr := simp)]
lemma lift_liftProj : (n : ℕ) → {X Y : C} → (f : X ⟶ Y) → (i : Fin n) →
    lift n f ≫ liftProj n Y i = liftProj n X i ≫ f
  | 0, _, _, _, i => i.elim0
  | n + 1, X, Y, f, i => by
    induction i using Fin.lastCases with
    | last => simp [CartesianMonoidalCategory.tensorHom_snd]
    | cast j =>
      simp only [liftProj_castSucc]
      change ((liftFunctor C n).map f ⊗ₘ f) ≫ fst _ _ ≫ liftProj n Y j =
        (fst _ _ ≫ liftProj n X j) ≫ f
      rw [CartesianMonoidalCategory.tensorHom_fst_assoc, lift_liftProj n, Category.assoc]

/-- The reindexing morphism $[X; \varphi] : [X; n] \to [X; m]$ of a function
$\varphi : \mathrm{Fin}\ m \to \mathrm{Fin}\ n$, WWM's $[X; \eta]$ with Fin as the
category of reindexings. Its output position `j` reads the input position `φ j`. At the
constant family it is the rearrangement `rearrange φ` of `para/algebra/FinRearrangement.lean`,
by `reindex_eq_rearrange` of `para/algebra/LiftRearrangement.lean`. -/
def reindex {m n : ℕ} (φ : Fin m → Fin n) (X : C) :
    (liftFunctor C n).obj X ⟶ (liftFunctor C m).obj X :=
  liftTuple m (fun j => liftProj n X (φ j))

/-- The position `j` of the reindexing of `φ` is the position `φ j` of its input. -/
@[reassoc (attr := simp)]
lemma reindex_liftProj {m n : ℕ} (φ : Fin m → Fin n) (X : C) (j : Fin m) :
    reindex φ X ≫ liftProj m X j = liftProj n X (φ j) :=
  liftTuple_liftProj _ _ _

/-- The identity function reindexes by the identity. -/
@[simp] theorem reindex_id (n : ℕ) (X : C) : reindex (id : Fin n → Fin n) X = 𝟙 _ :=
  liftHom_ext n fun i => by simp

/-- Reindexing is contravariant: $[X; \psi \circ \varphi] = [X; \psi] ; [X; \varphi]$, WWM's
$[X; \rho ; \eta] = [X; \eta] ; [X; \rho]$. -/
theorem reindex_comp {l m n : ℕ} (φ : Fin l → Fin m) (ψ : Fin m → Fin n) (X : C) :
    reindex (ψ ∘ φ) X = reindex ψ X ≫ reindex φ X :=
  liftHom_ext l fun i => by simp

/-- Lifting is natural in the reindexings of Fin: $[f; n] ; [Y; \varphi] = [X; \varphi] ;
[f; m]$. It is WWM's sliding of a lift through a reindexing, which holds for every morphism
of a cartesian category since every such morphism is deterministic. -/
@[reassoc]
theorem lift_reindex {m n : ℕ} (φ : Fin m → Fin n) {X Y : C} (f : X ⟶ Y) :
    lift n f ≫ reindex φ Y = reindex φ X ≫ lift m f :=
  liftHom_ext m fun j => by simp

/-- The reindexing of `φ` as a natural transformation between the lifts over `n` and `m`. -/
@[simps]
def reindexNatTrans {m n : ℕ} (φ : Fin m → Fin n) : liftFunctor C n ⟶ liftFunctor C m where
  app X := reindex φ X
  naturality _ _ f := lift_reindex φ f

/-- The lifts and the reindexings form one functor from the opposite of Fin to the
endofunctors of `C`: an object `n` goes to the lift over `n`, and a function goes to its
reindexing. Its functoriality is `reindex_id` and `reindex_comp`, and the naturality of
each component is `lift_reindex`. -/
@[simps]
def liftFinFunctor : FinCatᵒᵖ ⥤ (C ⥤ C) where
  obj n := liftFunctor C n.unop.n
  map φ := reindexNatTrans φ.unop
  map_id n := by ext X; exact reindex_id _ X
  map_comp φ ψ := by ext X; exact reindex_comp ψ.unop φ.unop X

/-- The reindexing of a bijection of `Fin n` is an isomorphism of the lift, with the
reindexing of the inverse as its inverse. -/
@[simps]
def reindexIso {n : ℕ} (σ : Equiv.Perm (Fin n)) (X : C) :
    (liftFunctor C n).obj X ≅ (liftFunctor C n).obj X where
  hom := reindex σ X
  inv := reindex σ.symm X
  hom_inv_id := by rw [← reindex_comp]; simp
  inv_hom_id := by rw [← reindex_comp]; simp

/-- The permutations of `Fin n` act on the lift: the product of permutations reindexes as
the composite in the reverse order. -/
theorem reindex_perm_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (X : C) :
    reindex (σ * τ : Equiv.Perm (Fin n)) X = reindex σ X ≫ reindex τ X :=
  reindex_comp τ σ X

/-- Equivariance of a broadcast: the lift of `f` commutes with every permutation of the
positions of the axis. -/
@[reassoc]
theorem lift_equivariant {n : ℕ} (σ : Equiv.Perm (Fin n)) {X Y : C} (f : X ⟶ Y) :
    lift n f ≫ (reindexIso σ Y).hom = (reindexIso σ X).hom ≫ lift n f :=
  lift_reindex σ f

/-- Equivariance stated as conjugation: permuting the positions, lifting, and permuting
back is the lift. -/
theorem lift_eq_conj_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) {X Y : C} (f : X ⟶ Y) :
    (reindexIso σ X).hom ≫ lift n f ≫ (reindexIso σ Y).inv = lift n f := by
  rw [← lift_equivariant_assoc, Iso.hom_inv_id, Category.comp_id]

end Cartesian

universe v' u'

section Semicartesian

variable {C : Type u'} [Category.{v'} C] [SemiCartesianMonoidalCategory C]

open SemiCartesianMonoidalCategory (fst toUnit)

/-- Deleting the second factor is natural in a semicartesian category, since every morphism
followed by the deletion is the deletion. -/
@[reassoc]
lemma semicartesian_tensorHom_fst {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (f ⊗ₘ g) ≫ fst X' Y' = fst X Y ≫ f := by
  simp only [SemiCartesianMonoidalCategory.fst_def, tensorHom_def, Category.assoc,
    ← whiskerLeft_comp_assoc]
  rw [Limits.IsTerminal.comp_from, ← whisker_exchange_assoc, rightUnitor_naturality]

end Semicartesian

/-- An order-preserving injection `Fin m → Fin n`, read from the last position back:
`keep` sends the last position of the domain to the last of the codomain, and `skip`
leaves the last position of the codomain out of the image. A reindexing of this kind
deletes positions and moves none, so it acts on a lift with deletion alone. -/
inductive Thinning : ℕ → ℕ → Type
  | nil : Thinning 0 0
  | keep {m n : ℕ} : Thinning m n → Thinning (m + 1) (n + 1)
  | skip {m n : ℕ} : Thinning m n → Thinning m (n + 1)
  deriving DecidableEq, Repr

namespace Thinning

/-- The function `Fin m → Fin n` of a thinning. -/
def toFun : {m n : ℕ} → Thinning m n → Fin m → Fin n
  | _, _, nil, i => i
  | _, _, keep t, i => Fin.lastCases (Fin.last _) (fun j => (toFun t j).castSucc) i
  | _, _, skip t, i => (toFun t i).castSucc

/-- The identity thinning, which keeps every position. -/
def id : (n : ℕ) → Thinning n n
  | 0 => nil
  | n + 1 => keep (id n)

/-- The composite of thinnings `t : l → m` and `u : m → n`, whose function is
`u.toFun ∘ t.toFun`. -/
def comp : {l m n : ℕ} → Thinning l m → Thinning m n → Thinning l n
  | _, _, _, t, skip u => skip (comp t u)
  | _, _, _, keep t, keep u => keep (comp t u)
  | _, _, _, skip t, keep u => skip (comp t u)
  | _, _, _, nil, nil => nil

/-- The function of the identity thinning is the identity. -/
@[simp] lemma toFun_id : (n : ℕ) → (id n).toFun = _root_.id
  | 0 => rfl
  | n + 1 => by
    funext i
    induction i using Fin.lastCases with
    | last => simp [id, toFun]
    | cast j => simp [id, toFun, toFun_id n]

/-- The function of a composite thinning is the composite of the functions. -/
@[simp] lemma toFun_comp : {l m n : ℕ} → (t : Thinning l m) → (u : Thinning m n) →
    (comp t u).toFun = u.toFun ∘ t.toFun
  | _, _, _, t, skip u => by funext i; simp [comp, toFun, toFun_comp t u]
  | _, _, _, keep t, keep u => by
    funext i
    induction i using Fin.lastCases with
    | last => simp [comp, toFun]
    | cast j => simp [comp, toFun, toFun_comp t u]
  | _, _, _, skip t, keep u => by funext i; simp [comp, toFun, toFun_comp t u]
  | _, _, _, nil, nil => rfl

/-- The function of a thinning is injective. -/
theorem toFun_injective : {m n : ℕ} → (t : Thinning m n) → Function.Injective t.toFun
  | _, _, nil => fun _ _ h => h
  | _, _, keep t => by
    intro i i'
    induction i using Fin.lastCases with
    | last =>
      induction i' using Fin.lastCases with
      | last => intro; rfl
      | cast j' => simp [toFun, Fin.ext_iff, Fin.val_last]; omega
    | cast j =>
      induction i' using Fin.lastCases with
      | last => simp [toFun, Fin.ext_iff, Fin.val_last]; omega
      | cast j' =>
        simp only [toFun, Fin.lastCases_castSucc, Fin.castSucc_inj]
        exact fun h => toFun_injective t h
  | _, _, skip t => by
    intro i i' h
    simp only [toFun, Fin.castSucc_inj] at h
    exact toFun_injective t h

variable {C : Type u'} [Category.{v'} C] [SemiCartesianMonoidalCategory C]

open SemiCartesianMonoidalCategory (fst)

/-- The reindexing morphism $[X; t] : [X; n] \to [X; m]$ of a thinning, built from deletion
alone: `keep` passes the last position through and `skip` deletes it. It needs neither
copying nor the symmetry, so it exists in every semicartesian monoidal category. -/
def reindexMono : {m n : ℕ} → Thinning m n → (X : C) →
    ((liftFunctor C n).obj X ⟶ (liftFunctor C m).obj X)
  | _, _, nil, _ => 𝟙 _
  | _, _, keep t, X => reindexMono t X ⊗ₘ 𝟙 X
  | _, _, skip t, X => fst _ _ ≫ reindexMono t X

/-- The identity thinning reindexes by the identity. -/
@[simp] theorem reindexMono_id : (n : ℕ) → (X : C) → reindexMono (id n) X = 𝟙 _
  | 0, _ => rfl
  | n + 1, X => by
    simp only [id, reindexMono, reindexMono_id n]
    exact id_tensorHom_id _ _

/-- Reindexing by thinnings is contravariant: $[X; t ; u] = [X; u] ; [X; t]$. -/
theorem reindexMono_comp : {l m n : ℕ} → (t : Thinning l m) → (u : Thinning m n) → (X : C) →
    reindexMono (comp t u) X = reindexMono u X ≫ reindexMono t X
  | _, _, _, t, skip u, X => by
    simp only [comp, reindexMono, reindexMono_comp t u]
    exact (Category.assoc _ _ _).symm
  | _, _, _, keep t, keep u, X => by
    simp only [comp, reindexMono, reindexMono_comp t u]
    change (reindexMono u X ≫ reindexMono t X) ⊗ₘ 𝟙 X =
      (reindexMono u X ⊗ₘ 𝟙 X) ≫ (reindexMono t X ⊗ₘ 𝟙 X)
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  | _, _, _, skip t, keep u, X => by
    simp only [comp, reindexMono, reindexMono_comp t u]
    exact (semicartesian_tensorHom_fst_assoc _ _ _).symm
  | _, _, _, nil, nil, X => by simp [comp, reindexMono]

/-- Lifting is natural in the thinnings in every semicartesian monoidal category:
$[f; n] ; [Y; t] = [X; t] ; [f; m]$. The deletion of a semicartesian category is natural for
every morphism, so no morphism need be deterministic. -/
theorem lift_reindexMono : {m n : ℕ} → (t : Thinning m n) → {X Y : C} → (f : X ⟶ Y) →
    lift n f ≫ reindexMono t Y = reindexMono t X ≫ lift m f
  | _, _, nil, _, _, _ => by simp [reindexMono]
  | _, _, keep t, X, Y, f => by
    change (lift _ f ⊗ₘ f) ≫ (reindexMono t Y ⊗ₘ 𝟙 Y) = (reindexMono t X ⊗ₘ 𝟙 X) ≫ (lift _ f ⊗ₘ f)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, lift_reindexMono t f]
    simp
  | _, _, skip t, X, Y, f => by
    change (lift _ f ⊗ₘ f) ≫ fst _ _ ≫ reindexMono t Y = (fst _ _ ≫ reindexMono t X) ≫ lift _ f
    rw [semicartesian_tensorHom_fst_assoc, lift_reindexMono t f, Category.assoc]

/-- In a cartesian monoidal category the reindexing of a thinning, built from deletion alone,
is the reindexing of its function. -/
theorem reindexMono_eq_reindex {C : Type u'} [Category.{v'} C] [CartesianMonoidalCategory C] :
    {m n : ℕ} → (t : Thinning m n) → (X : C) → reindexMono t X = reindex t.toFun X
  | _, _, nil, _ => liftHom_ext 0 fun i => i.elim0
  | _, _, keep t, X => liftHom_ext _ fun i => by
    induction i using Fin.lastCases with
    | last =>
      rw [reindex_liftProj, liftProj_last]
      change (reindexMono t X ⊗ₘ 𝟙 X) ≫ CartesianMonoidalCategory.snd _ _ = _
      simp [toFun]
    | cast j =>
      rw [reindex_liftProj, liftProj_castSucc]
      change (reindexMono t X ⊗ₘ 𝟙 X) ≫ (CartesianMonoidalCategory.fst _ _ ≫ liftProj _ X j) = _
      rw [CartesianMonoidalCategory.tensorHom_fst_assoc, reindexMono_eq_reindex t X]
      simp [toFun]
  | _, _, skip t, X => liftHom_ext _ fun j => by
    change (CartesianMonoidalCategory.fst _ _ ≫ reindexMono t X) ≫ liftProj _ X j = _
    rw [reindexMono_eq_reindex t X, reindex_liftProj, Category.assoc, reindex_liftProj]
    simp only [toFun, liftProj_castSucc]

end Thinning

/-! ## Bijections in a symmetric monoidal category -/

/-- The bijection of `Fin (n + 1)` that applies `σ` to the first `n` positions and fixes the
last. -/
def permExtendLast {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun i := Fin.lastCases (Fin.last n) (fun j => (σ j).castSucc) i
  invFun i := Fin.lastCases (Fin.last n) (fun j => (σ.symm j).castSucc) i
  left_inv i := by induction i using Fin.lastCases <;> simp
  right_inv i := by induction i using Fin.lastCases <;> simp

/-- The bijection of `Fin (n + 2)` that exchanges the last two positions. -/
def swapLastTwo (n : ℕ) : Equiv.Perm (Fin (n + 2)) :=
  Equiv.swap (Fin.last (n + 1)) (Fin.last n).castSucc

/-- In a cartesian monoidal category the exchange of the last two positions reindexes as the
braiding of the last two copies of `X`. -/
theorem reindex_swapLastTwo {C : Type u'} [Category.{v'} C] [CartesianMonoidalCategory C]
    [BraidedCategory C] (n : ℕ) (X : C) :
    reindex (swapLastTwo n) X =
      (α_ ((liftFunctor C n).obj X) X X).hom ≫ ((liftFunctor C n).obj X ◁ (β_ X X).hom) ≫
        (α_ ((liftFunctor C n).obj X) X X).inv := by
  apply liftHom_ext
  intro i
  rw [reindex_liftProj]
  induction i using Fin.lastCases with
  | last =>
    rw [liftProj_last]
    change _ = ((α_ _ X X).hom ≫ (_ ◁ (β_ X X).hom) ≫ (α_ _ X X).inv) ≫
      CartesianMonoidalCategory.snd _ _
    simp [swapLastTwo]
  | cast j =>
    induction j using Fin.lastCases with
    | last =>
      rw [liftProj_castSucc, liftProj_last]
      change _ = ((α_ _ X X).hom ≫ (_ ◁ (β_ X X).hom) ≫ (α_ _ X X).inv) ≫
        CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.snd _ _
      simp [swapLastTwo]
    | cast k =>
      rw [liftProj_castSucc, liftProj_castSucc]
      change _ = ((α_ _ X X).hom ≫ (_ ◁ (β_ X X).hom) ≫ (α_ _ X X).inv) ≫
        CartesianMonoidalCategory.fst _ _ ≫ CartesianMonoidalCategory.fst _ _ ≫ liftProj n X k
      have h1 : (k.castSucc.castSucc : Fin (n + 2)) ≠ Fin.last (n + 1) :=
        Fin.ne_of_lt (Fin.castSucc_lt_last _)
      have h2 : (k.castSucc.castSucc : Fin (n + 2)) ≠ (Fin.last n).castSucc :=
        fun h => (Fin.castSucc_lt_last k).ne (Fin.castSucc_injective _ h)
      simp [swapLastTwo, Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- The conjectured action of the bijections on a lift in a symmetric monoidal category.
It asks for a natural automorphism of the lift over `n` for each bijection of `Fin n`, with
three properties: the action is functorial; a bijection that fixes the last position acts
as its restriction whiskered by `X`; and the exchange of the last two positions acts by the
braiding of the last two copies of `X`. The naturality of each automorphism is the
equivariance of every lifted morphism. The statement is the coherence theorem of symmetric
monoidal categories for the lift. `symmetricReindexing_of_cartesian` proves it in a cartesian
monoidal category. `symmetricReindexing` of `algebra/SymmetricActionLift.lean` proves it in
every symmetric monoidal category, so the statement is no longer open. The name keeps the
word "Conjecture" because the notes and the draft cite it. -/
def SymmetricReindexingConjecture (C : Type u') [Category.{v'} C] [MonoidalCategory C]
    [SymmetricCategory C] : Prop :=
  ∃ act : ∀ n : ℕ, Equiv.Perm (Fin n) → (liftFunctor C n ⟶ liftFunctor C n),
    (∀ n, act n 1 = 𝟙 _) ∧
    (∀ n (σ τ : Equiv.Perm (Fin n)), act n (σ * τ) = act n σ ≫ act n τ) ∧
    (∀ n (σ : Equiv.Perm (Fin n)) (X : C),
      (act (n + 1) (permExtendLast σ)).app X = (act n σ).app X ▷ X) ∧
    (∀ n (X : C), (act (n + 2) (swapLastTwo n)).app X =
      (α_ ((liftFunctor C n).obj X) X X).hom ≫ ((liftFunctor C n).obj X ◁ (β_ X X).hom) ≫
        (α_ ((liftFunctor C n).obj X) X X).inv)

/-- In a cartesian monoidal category the reindexings of the bijections satisfy the
conjectured action of `SymmetricReindexingConjecture`. -/
theorem symmetricReindexing_of_cartesian (C : Type u') [Category.{v'} C]
    [CartesianMonoidalCategory C] [BraidedCategory C] : SymmetricReindexingConjecture C := by
  refine ⟨fun n σ => reindexNatTrans σ, ?_, ?_, ?_, ?_⟩
  · intro n
    ext X
    exact reindex_id n X
  · intro n σ τ
    ext X
    exact reindex_perm_mul σ τ X
  · intro n σ X
    apply liftHom_ext
    intro i
    induction i using Fin.lastCases with
    | last =>
      rw [reindexNatTrans_app, reindex_liftProj, liftProj_last]
      change _ = (reindex σ X ▷ X) ≫ CartesianMonoidalCategory.snd _ _
      simp [permExtendLast]
    | cast j =>
      rw [reindexNatTrans_app, reindex_liftProj, liftProj_castSucc]
      change _ = (reindex σ X ▷ X) ≫ CartesianMonoidalCategory.fst _ _ ≫ liftProj n X j
      simp [permExtendLast]
  · intro n X
    exact reindex_swapLastTwo n X

/-- The conjectured action of the injections on a lift in a semicartesian symmetric
monoidal category, whose deletion is natural. Every injection `Fin m ↪ Fin n` is a bijection
followed by a thinning, so the action is asked to be functorial, to agree with `reindexMono`
on the thinnings, and to act on the exchange of the last two positions by the braiding.
`injectiveReindexing_of_cartesian` proves it in a cartesian monoidal category.
`injectiveReindexing` of `algebra/SymmetricActionLift.lean` proves it in every semicartesian
symmetric monoidal category, so the statement is no longer open. The clauses do not ask an
injection extended by a kept last position to act as the injection whiskered by `X`, the
analogue of the clause on `permExtendLast` in `SymmetricReindexingConjecture`.
`InjectiveReindexingStrong` of the same file adds that clause and is proved there as well
(`injectiveReindexingStrong`). The name keeps the word "Conjecture" because the notes and the
draft cite it. -/
def InjectiveReindexingConjecture (C : Type u') [Category.{v'} C]
    [SemiCartesianMonoidalCategory C] [SymmetricCategory C] : Prop :=
  ∃ act : ∀ m n : ℕ, (Fin m ↪ Fin n) → (liftFunctor C n ⟶ liftFunctor C m),
    (∀ n, act n n (Function.Embedding.refl _) = 𝟙 _) ∧
    (∀ l m n (φ : Fin l ↪ Fin m) (ψ : Fin m ↪ Fin n), act l n (φ.trans ψ) = act m n ψ ≫ act l m φ) ∧
    (∀ m n (t : Thinning m n) (X : C),
      (act m n ⟨t.toFun, t.toFun_injective⟩).app X = Thinning.reindexMono t X) ∧
    (∀ n (X : C), (act (n + 2) (n + 2) (swapLastTwo n).toEmbedding).app X =
      (α_ ((liftFunctor C n).obj X) X X).hom ≫ ((liftFunctor C n).obj X ◁ (β_ X X).hom) ≫
        (α_ ((liftFunctor C n).obj X) X X).inv)

/-- In a cartesian monoidal category the reindexings of the injections satisfy the
conjectured action of `InjectiveReindexingConjecture`. -/
theorem injectiveReindexing_of_cartesian (C : Type u') [Category.{v'} C]
    [CartesianMonoidalCategory C] [BraidedCategory C] : InjectiveReindexingConjecture C := by
  refine ⟨fun m n φ => reindexNatTrans φ, ?_, ?_, ?_, ?_⟩
  · intro n
    ext X
    exact reindex_id n X
  · intro l m n φ ψ
    ext X
    exact reindex_comp φ ψ X
  · intro m n t X
    exact (Thinning.reindexMono_eq_reindex t X).symm
  · intro n X
    exact reindex_swapLastTwo n X

end LeanNCD
