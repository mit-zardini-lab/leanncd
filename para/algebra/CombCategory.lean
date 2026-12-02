/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.algebra.PhaseGlue

/-!
# The category of combs over a cartesian category

`para/algebra/PhaseGlue.lean` reads the glue of the multidirectional heterogeneous taped
category as a comb, one phase after another, and states as the conjecture
`ThreePhaseGlueFactorsThroughCombs` that the three-phase category, forward before reverse
before update, maps into 3-combs. This file proves the conjecture over a cartesian symmetric
monoidal category.

## Combs over a cartesian category are causal families

Over a cartesian category every phase can copy its residual and its input into the next
residual. A comb is then the same as a causal family: one morphism per phase, from the
inputs of that phase and of every earlier phase to the output of the phase.

- `Causal M ps` is a causal family over the residual `M` with the phases `ps`.
- `CombHom.causalEquiv` proves that combs with any number of phases are causal families.
  It is the comb form of the comparison of optics and lenses in
  `para/data_structure/Optic.lean`.
- `Causal.comp` composes causal families phase by phase, and `CombHom.causalEquiv_comp`
  proves that it is the composite of combs `CombHom.comp`.
- The tactic `cartesian_simp` writes every structural morphism of a cartesian category as a
  pairing of projections and simplifies. It proves the coherence goals of this file.

## The three-phase causal category

`ThreePhaseCausal C` is the category of three-phase causal maps: a forward phase
`fwd X ⟶ fwd Y`, a reverse phase `fwd X ⊗ rev Y ⟶ rev X` and an update phase
`(fwd X ⊗ rev Y) ⊗ upd X ⟶ upd Y`. It is a monoidal category with the chainwise product, and
`ThreePhaseCausal.base` is a strict monoidal functor from the families of chain objects.
The lift principle of `para/data_structure/MultidirectionalTaped.lean` then gives the strong
monoidal functor `ThreePhase.toCausal` out of the three-phase category, with the transfers
sent to the causal families of `ThreePhase.transferComb`. The map into 3-combs is
`ThreePhase.comb`, and the product of 3-combs `ThreePhase.combTensor` is the product of
three-phase causal maps read through `CombHom.causalEquiv`.

## The results

- `threePhaseGlueFactorsThroughCombs`: the conjecture of `para/algebra/PhaseGlue.lean`, over a
  cartesian symmetric monoidal category.
- `threePhaseGlueFactorsThroughCombsMonoidal`: the stronger statement that also sends a
  product of morphisms to the product of combs `ThreePhase.combTensor`. With the product
  clause the map is unique, by `ThreePhase.comb_unique`.
- `ThreePhase.ev_comb`: the realisation of the comb of a morphism runs the forward pass, then
  the reverse pass, then the update pass.
- `CombHom.opticEquiv_comp` and `MultidirectionalCategory.phaseComb_comp_comb`: for two
  phases the composite of combs on classes is the composite of optics, and the phase glue of
  the two-chain category preserves composition in the shape of the conjecture.

The conjecture over a symmetric monoidal category that is not cartesian stays open: a comb
there is no causal family, and a monoidal structure on combs would have to be built on the
classes under sliding.

the diagram library has no combs. Its counterpart of the glue is `para/algebra/tie_tapes.py`.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory Opposite CovariantOrContravariant
  CartesianMonoidalCategory

universe v u

section LiftForm

variable {T : Type u} [Category.{v} T] [CartesianMonoidalCategory T]

/-- In a cartesian category, $f \triangleright Z$ is the pairing of $\pi_1 ; f$ and
$\pi_2$. -/
theorem whiskerRight_eq_lift {X Y : T} (f : X ⟶ Y) (Z : T) :
    f ▷ Z = lift (fst _ _ ≫ f) (snd _ _) := by ext <;> simp

/-- In a cartesian category, $X \triangleleft f$ is the pairing of $\pi_1$ and
$\pi_2 ; f$. -/
theorem whiskerLeft_eq_lift (X : T) {Y Z : T} (f : Y ⟶ Z) :
    X ◁ f = lift (fst _ _) (snd _ _ ≫ f) := by ext <;> simp

/-- In a cartesian category, $f \otimes g$ is the pairing of $\pi_1 ; f$ and $\pi_2 ; g$. -/
theorem tensorHom_eq_lift {X Y X' Y' : T} (f : X ⟶ Y) (g : X' ⟶ Y') :
    f ⊗ₘ g = lift (fst _ _ ≫ f) (snd _ _ ≫ g) := by ext <;> simp

/-- The associator of a cartesian category as a pairing of projections. -/
theorem associator_hom_eq_lift (X Y Z : T) :
    (α_ X Y Z).hom = lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _)) := by
  ext <;> simp

/-- The inverse associator of a cartesian category as a pairing of projections. -/
theorem associator_inv_eq_lift (X Y Z : T) :
    (α_ X Y Z).inv = lift (lift (fst _ _) (snd _ _ ≫ fst _ _)) (snd _ _ ≫ snd _ _) := by
  ext <;> simp

/-- The inverse left unitor of a cartesian category as a pairing. -/
theorem leftUnitor_inv_eq_lift (X : T) : (λ_ X).inv = lift (toUnit X) (𝟙 X) := by
  ext; simp

/-- The inverse right unitor of a cartesian category as a pairing. -/
theorem rightUnitor_inv_eq_lift (X : T) : (ρ_ X).inv = lift (𝟙 X) (toUnit X) := by
  ext; simp

/-- The braiding of a cartesian category swaps the two projections. -/
theorem braiding_hom_eq_lift [BraidedCategory T] (X Y : T) :
    (β_ X Y).hom = lift (snd _ _) (fst _ _) := by ext <;> simp

/-- The tactic `cartesian_simp` rewrites every structural morphism of a cartesian category,
the whiskerings, products, associators, unitors and braiding, as a pairing of projections
with the lemmas of this section, and then simplifies. Two morphisms of a cartesian category
built from pairings and projections are equal when they agree on each projection, so the
tactic closes most coherence goals of this file. -/
macro "cartesian_simp" : tactic =>
  `(tactic| simp [whiskerRight_eq_lift, whiskerLeft_eq_lift, tensorHom_eq_lift,
    associator_hom_eq_lift, associator_inv_eq_lift, leftUnitor_inv_eq_lift,
    rightUnitor_inv_eq_lift, leftUnitor_hom, rightUnitor_hom, braiding_hom_eq_lift,
    comp_lift_assoc, -lift_fst_comp_snd_comp, -lift_snd_comp_fst_comp])

end LiftForm

section Causal

variable {T : Type u} [Category.{v} T] [CartesianMonoidalCategory T]

/-- A causal family over the residual `M`, with one entry `(A, B)` per phase: a morphism
`M ⊗ A₁ ⊗ ⋯ ⊗ Aₖ ⟶ Bₖ` for each phase `k`, nested to the left. The output of each phase
depends on the residual and on the inputs of that phase and of every earlier phase. Over a
cartesian category a comb is a causal family, as `CombHom.causalEquiv` proves, in the way
that an optic over a cartesian category is a lens. -/
inductive Causal : T → List (T × T) → Type (max u v)
  | nil {M : T} : Causal M []
  | cons {M A B : T} {ps : List (T × T)} (g : M ⊗ A ⟶ B) (rest : Causal (M ⊗ A) ps) :
      Causal M ((A, B) :: ps)

namespace Causal

/-- The causal family `c` read from the residual `M'` through `h : M' ⟶ M`. -/
def precomp {M M' : T} (h : M' ⟶ M) : ∀ {ps : List (T × T)}, Causal M ps → Causal M' ps
  | _, nil => nil
  | _, cons g r => cons (h ▷ _ ≫ g) (precomp (h ▷ _) r)

@[simp]
theorem precomp_nil {M M' : T} (h : M' ⟶ M) : (nil : Causal M []).precomp h = nil := rfl

@[simp]
theorem precomp_cons {M M' A B : T} {ps : List (T × T)} (h : M' ⟶ M) (g : M ⊗ A ⟶ B)
    (r : Causal (M ⊗ A) ps) :
    (cons g r).precomp h = cons (h ▷ A ≫ g) (r.precomp (h ▷ A)) := rfl

@[simp]
theorem precomp_id {M : T} : ∀ {ps : List (T × T)} (c : Causal M ps), c.precomp (𝟙 M) = c
  | _, nil => rfl
  | _, cons g r => by simp [precomp_id r]

@[simp]
theorem precomp_precomp {M M' M'' : T} (h : M' ⟶ M) (k : M'' ⟶ M') :
    ∀ {ps : List (T × T)} (c : Causal M ps), (c.precomp h).precomp k = c.precomp (k ≫ h)
  | _, nil => rfl
  | _, cons g r => by simp [precomp_precomp _ _ r]

end Causal

namespace CombFrom

open Causal

/-- The causal family of a comb tail. The first phase `f : M ⊗ A ⟶ B ⊗ N` gives its output
`f ≫ fst`, and the rest of the comb is read from `M ⊗ A` through the residual `f ≫ snd`. -/
def toCausal : ∀ {M : T} {ps : List (T × T)}, CombFrom T M ps → Causal M ps
  | _, _, cap _ => nil
  | _, _, step _ B N f r => cons (f ≫ fst B N) ((toCausal r).precomp (f ≫ snd B N))

/-- The comb tail of a causal family. Each phase copies its residual and its input into the
next residual. -/
def ofCausal : ∀ {M : T} {ps : List (T × T)}, Causal M ps → CombFrom T M ps
  | M, _, nil => cap (toUnit M)
  | M, _, cons (A := A) (B := B) g r => step A B (M ⊗ A) (lift g (𝟙 _)) (ofCausal r)

/-- Reading a comb tail through `h` before taking its causal family is reading the causal
family through `h`. -/
theorem toCausal_precomp {M M' : T} (h : M ⟶ M') :
    ∀ {ps : List (T × T)} (c : CombFrom T M' ps), (c.precomp h).toCausal = c.toCausal.precomp h
  | _, cap _ => rfl
  | _, step A B N f r => by
      simp [precomp, toCausal]

/-- Two comb tails related by one slide have the same causal family. -/
theorem toCausal_slide {M : T} {ps : List (T × T)} {c c' : CombFrom T M ps}
    (hc : Slide c c') : c.toCausal = c'.toCausal := by
  induction hc with
  | head h f r => simp [toCausal, toCausal_precomp]
  | tail f _ ih => simp [toCausal, ih]

/-- The causal family of the comb tail of a causal family is that family. -/
theorem toCausal_ofCausal : ∀ {M : T} {ps : List (T × T)} (c : Causal M ps),
    (ofCausal c).toCausal = c
  | _, _, nil => rfl
  | _, _, cons g r => by simp [ofCausal, toCausal, toCausal_ofCausal r]

/-- The comb tail of a causal family read through `h` is, up to sliding, the comb tail read
through `h`. -/
theorem ofCausal_precomp {M M' : T} (h : M' ⟶ M) : ∀ {ps : List (T × T)} (c : Causal M ps),
    (ofCausal (c.precomp h)).toHom = ((ofCausal c).precomp h).toHom
  | _, nil => by
      simp only [Causal.precomp_nil, ofCausal, precomp]
      congr 2
      exact toUnit_unique _ _
  | _, cons (A := A) (B := B) g r => by
      simp only [Causal.precomp_cons, ofCausal, precomp_step]
      refine (step_toHom_congr _ (ofCausal_precomp (h ▷ A) r)).trans ?_
      refine (Quot.sound (Slide.head (h ▷ A) _ (ofCausal r))).symm.trans ?_
      congr 2
      ext <;> simp

/-- Every comb tail is, up to sliding, the comb tail of its causal family. -/
theorem ofCausal_toCausal : ∀ {M : T} {ps : List (T × T)} (c : CombFrom T M ps),
    (ofCausal c.toCausal).toHom = c.toHom
  | _, _, cap e => by
      simp only [toCausal, ofCausal]
      congr 2
      exact toUnit_unique _ _
  | _, _, step A B N f r => by
      simp only [toCausal, ofCausal]
      refine (step_toHom_congr _ (ofCausal_precomp _ _)).trans ?_
      refine (step_toHom_congr _ (precomp_toHom_congr _ (ofCausal_toCausal r))).trans ?_
      refine (Quot.sound (Slide.head (f ≫ snd B N) _ r)).symm.trans ?_
      congr 2
      ext <;> simp

end CombFrom

/-- A comb over a cartesian category is a causal family. The equivalence sends the class of
a comb to the causal family of any representative. -/
def CombHom.causalEquiv (M : T) (ps : List (T × T)) : CombHom T M ps ≃ Causal M ps where
  toFun := Quot.lift CombFrom.toCausal (fun _ _ h => CombFrom.toCausal_slide h)
  invFun c := (CombFrom.ofCausal c).toHom
  left_inv := by
    rintro ⟨c⟩
    exact CombFrom.ofCausal_toCausal c
  right_inv := CombFrom.toCausal_ofCausal

/-- `CombHom.causalEquiv` sends the class of a representative to its causal family. -/
theorem CombHom.causalEquiv_toHom {M : T} {ps : List (T × T)} (c : CombFrom T M ps) :
    CombHom.causalEquiv M ps c.toHom = c.toCausal := rfl

section CausalComposition

open CombFrom Causal

/-- The composite of two causal families, phase by phase, as `CombFrom.comp` composes combs.
On a covariant phase the output of the first family is the input of the second. On a
contravariant phase the output of the second family is the input of the first. The rest of
the composite is read from the residual of the phase through the pairing of the two
residuals. -/
def Causal.comp : ∀ (qs : PhaseObjects T) {M N : T}, Causal M qs.first →
    Causal N qs.second → Causal (M ⊗ N) qs.outer
  | [], _, _, nil, nil => nil
  | (covariant, _, _, _) :: qs, _, _, cons f F, cons g G =>
      cons (lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ f) ≫ g)
        ((Causal.comp qs F G).precomp
          (lift (lift (fst _ _ ≫ fst _ _) (snd _ _))
            (lift (fst _ _ ≫ snd _ _) (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ f))))
  | (contravariant, _, _, _) :: qs, _, _, cons f F, cons g G =>
      cons (lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ g) ≫ f)
        ((Causal.comp qs F G).precomp
          (lift (lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ g))
            (lift (fst _ _ ≫ snd _ _) (snd _ _))))

/-- The composite of two causal families read through `p` and `q` is their composite read
through $p \otimes q$. -/
theorem Causal.comp_precomp : ∀ (qs : PhaseObjects T) {M M' N N' : T} (p : M' ⟶ M)
    (q : N' ⟶ N) (F : Causal M qs.first) (G : Causal N qs.second),
    Causal.comp qs (F.precomp p) (G.precomp q) = (Causal.comp qs F G).precomp (p ⊗ₘ q)
  | [], _, _, _, _, _, _, nil, nil => rfl
  | (covariant, _, _, _) :: qs, _, _, _, _, p, q, cons f F, cons g G => by
      simp only [precomp_cons, Causal.comp, comp_precomp, precomp_precomp]
      congr 1
      · cartesian_simp
      · congr 1
        cartesian_simp
  | (contravariant, _, _, _) :: qs, _, _, _, _, p, q, cons f F, cons g G => by
      simp only [precomp_cons, Causal.comp, comp_precomp, precomp_precomp]
      congr 1
      · cartesian_simp
      · congr 1
        cartesian_simp

variable [BraidedCategory T]

/-- The causal family of a composite of comb tails is the composite `Causal.comp` of their
causal families. -/
theorem CombFrom.toCausal_comp : ∀ (qs : PhaseObjects T) {M N : T}
    (F : CombFrom T M qs.first) (G : CombFrom T N qs.second),
    (CombFrom.comp qs F G).toCausal = Causal.comp qs F.toCausal G.toCausal
  | [], _, _, cap e, cap e' => rfl
  | (covariant, X, _, Z) :: qs, M, N, step _ _ N₁ f r, step _ _ N₂ g r' => by
      rw [comp_covariant]
      simp only [toCausal, Causal.comp, Causal.comp_precomp, precomp_precomp,
        toCausal_comp qs r r']
      congr 1
      · cartesian_simp
      · congr 1
        cartesian_simp
  | (contravariant, X, _, Z) :: qs, M, N, step _ _ N₁ f r, step _ _ N₂ g r' => by
      rw [comp_contravariant]
      simp only [toCausal, Causal.comp, Causal.comp_precomp, precomp_precomp,
        toCausal_comp qs r r']
      congr 1
      · cartesian_simp
      · congr 1
        cartesian_simp

/-- Over a cartesian category the composite of combs is the composite of their causal
families, read from the unit residual. -/
theorem CombHom.causalEquiv_comp (qs : PhaseObjects T) (F : CombHom T (𝟙_ T) qs.first)
    (G : CombHom T (𝟙_ T) qs.second) :
    CombHom.causalEquiv _ _ (CombHom.comp qs F G) =
      (Causal.comp qs (CombHom.causalEquiv _ _ F) (CombHom.causalEquiv _ _ G)).precomp
        (λ_ (𝟙_ T)).inv := by
  induction F using Quot.inductionOn
  induction G using Quot.inductionOn
  rename_i F G
  change (CombRep.comp qs F G).toCausal = _
  rw [CombRep.comp, toCausal_precomp, toCausal_comp]
  rfl

end CausalComposition

end Causal

section ThreePhaseCausalCategory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The family of chain objects of the three-phase category, forward before reverse before
update. -/
abbrev Chains (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] :=
  ∀ i : ThreePhase, Directed (ThreePhase.variance i) C

namespace ThreePhaseCausal

section ChainHoms

variable {X Y Z W : Chains C}

/-- The object of the forward chain of a family, as an object of `C`. -/
def fwdObj (X : Chains C) : C := X .forward

/-- The object of the reverse chain of a family, read in `C`. -/
def revObj (X : Chains C) : C := unop (X .reverse : Cᵒᵖ)

/-- The object of the update chain of a family, as an object of `C`. -/
def updObj (X : Chains C) : C := X .update

/-- The component of a family of morphisms on the forward chain, as a morphism of `C`. -/
def fwdHom (f : X ⟶ Y) : fwdObj X ⟶ fwdObj Y := f .forward

/-- The component of a family of morphisms on the reverse chain, read in `C`. -/
def revHom (f : X ⟶ Y) : revObj Y ⟶ revObj X :=
  (f .reverse : (X .reverse : Cᵒᵖ) ⟶ Y .reverse).unop

/-- The component of a family of morphisms on the update chain, as a morphism of `C`. -/
def updHom (f : X ⟶ Y) : updObj X ⟶ updObj Y := f .update

@[simp] theorem fwdHom_id : fwdHom (𝟙 X) = 𝟙 _ := rfl
@[simp] theorem revHom_id : revHom (𝟙 X) = 𝟙 _ := rfl
@[simp] theorem updHom_id : updHom (𝟙 X) = 𝟙 _ := rfl

@[simp] theorem fwdHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : fwdHom (f ≫ g) = fwdHom f ≫ fwdHom g :=
  rfl
@[simp] theorem revHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : revHom (f ≫ g) = revHom g ≫ revHom f :=
  rfl
@[simp] theorem updHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) : updHom (f ≫ g) = updHom f ≫ updHom g :=
  rfl

@[simp] theorem fwdHom_tensorHom (f : X ⟶ Y) (g : Z ⟶ W) :
    fwdHom (f ⊗ₘ g) = (fwdHom f ⊗ₘ fwdHom g : fwdObj X ⊗ fwdObj Z ⟶ _) := rfl
@[simp] theorem revHom_tensorHom (f : X ⟶ Y) (g : Z ⟶ W) :
    revHom (f ⊗ₘ g) = (revHom f ⊗ₘ revHom g :
      (revObj Y ⊗ revObj W : C) ⟶ _) := rfl
@[simp] theorem updHom_tensorHom (f : X ⟶ Y) (g : Z ⟶ W) :
    updHom (f ⊗ₘ g) = (updHom f ⊗ₘ updHom g : updObj X ⊗ updObj Z ⟶ _) := rfl

@[simp] theorem fwdHom_whiskerLeft (f : Y ⟶ Z) :
    fwdHom (X ◁ f) = (fwdObj X ◁ fwdHom f : fwdObj X ⊗ fwdObj Y ⟶ _) := rfl
@[simp] theorem revHom_whiskerLeft (f : Y ⟶ Z) :
    revHom (X ◁ f) = (revObj X ◁ revHom f :
      (revObj X ⊗ revObj Z : C) ⟶ _) := rfl
@[simp] theorem updHom_whiskerLeft (f : Y ⟶ Z) :
    updHom (X ◁ f) = (updObj X ◁ updHom f : updObj X ⊗ updObj Y ⟶ _) := rfl

@[simp] theorem fwdHom_whiskerRight (f : X ⟶ Y) :
    fwdHom (f ▷ Z) = (fwdHom f ▷ fwdObj Z : fwdObj X ⊗ fwdObj Z ⟶ _) := rfl
@[simp] theorem revHom_whiskerRight (f : X ⟶ Y) :
    revHom (f ▷ Z) = (revHom f ▷ revObj Z :
      (revObj Y ⊗ revObj Z : C) ⟶ _) := rfl
@[simp] theorem updHom_whiskerRight (f : X ⟶ Y) :
    updHom (f ▷ Z) = (updHom f ▷ updObj Z : updObj X ⊗ updObj Z ⟶ _) := rfl

@[simp] theorem fwdHom_associator_hom :
    fwdHom (α_ X Y Z).hom = (α_ (fwdObj X) (fwdObj Y) (fwdObj Z)).hom := rfl
@[simp] theorem fwdHom_associator_inv :
    fwdHom (α_ X Y Z).inv = (α_ (fwdObj X) (fwdObj Y) (fwdObj Z)).inv := rfl
@[simp] theorem revHom_associator_hom :
    revHom (α_ X Y Z).hom = (α_ (revObj X) (revObj Y)
      (revObj Z)).inv := rfl
@[simp] theorem revHom_associator_inv :
    revHom (α_ X Y Z).inv = (α_ (revObj X) (revObj Y)
      (revObj Z)).hom := rfl
@[simp] theorem updHom_associator_hom :
    updHom (α_ X Y Z).hom = (α_ (updObj X) (updObj Y) (updObj Z)).hom := rfl
@[simp] theorem updHom_associator_inv :
    updHom (α_ X Y Z).inv = (α_ (updObj X) (updObj Y) (updObj Z)).inv := rfl

@[simp] theorem fwdHom_leftUnitor_hom : fwdHom (λ_ X).hom = (λ_ (fwdObj X)).hom := rfl
@[simp] theorem fwdHom_leftUnitor_inv : fwdHom (λ_ X).inv = (λ_ (fwdObj X)).inv := rfl
@[simp] theorem revHom_leftUnitor_hom :
    revHom (λ_ X).hom = (λ_ (revObj X)).inv := rfl
@[simp] theorem revHom_leftUnitor_inv :
    revHom (λ_ X).inv = (λ_ (revObj X)).hom := rfl
@[simp] theorem updHom_leftUnitor_hom : updHom (λ_ X).hom = (λ_ (updObj X)).hom := rfl
@[simp] theorem updHom_leftUnitor_inv : updHom (λ_ X).inv = (λ_ (updObj X)).inv := rfl

@[simp] theorem fwdHom_rightUnitor_hom : fwdHom (ρ_ X).hom = (ρ_ (fwdObj X)).hom := rfl
@[simp] theorem fwdHom_rightUnitor_inv : fwdHom (ρ_ X).inv = (ρ_ (fwdObj X)).inv := rfl
@[simp] theorem revHom_rightUnitor_hom :
    revHom (ρ_ X).hom = (ρ_ (revObj X)).inv := rfl
@[simp] theorem revHom_rightUnitor_inv :
    revHom (ρ_ X).inv = (ρ_ (revObj X)).hom := rfl
@[simp] theorem updHom_rightUnitor_hom : updHom (ρ_ X).hom = (ρ_ (updObj X)).hom := rfl
@[simp] theorem updHom_rightUnitor_inv : updHom (ρ_ X).inv = (ρ_ (updObj X)).inv := rfl

@[simp] theorem fwdObj_tensorObj : fwdObj (X ⊗ Y) = fwdObj X ⊗ fwdObj Y := rfl
@[simp] theorem revObj_tensorObj : revObj (X ⊗ Y) = revObj X ⊗ revObj Y := rfl
@[simp] theorem updObj_tensorObj : updObj (X ⊗ Y) = updObj X ⊗ updObj Y := rfl
@[simp] theorem fwdObj_tensorUnit : fwdObj (𝟙_ (Chains C)) = 𝟙_ C := rfl
@[simp] theorem revObj_tensorUnit : revObj (𝟙_ (Chains C)) = 𝟙_ C := rfl
@[simp] theorem updObj_tensorUnit : updObj (𝟙_ (Chains C)) = 𝟙_ C := rfl

end ChainHoms

end ThreePhaseCausal

variable (C)

/-- The objects of the category of three-phase causal maps: the object of the forward chain,
the object of the reverse chain read in `C`, and the object of the update chain. -/
@[ext]
structure ThreePhaseCausal where
  /-- The object of the forward chain. -/
  fwd : C
  /-- The object of the reverse chain, read in `C`. -/
  rev : C
  /-- The object of the update chain. -/
  upd : C

namespace ThreePhaseCausal

variable {C}

/-- A three-phase causal map `X ⟶ Y`: the forward phase maps `fwd X` to `fwd Y`, the reverse
phase maps `fwd X ⊗ rev Y` to `rev X`, and the update phase maps
`(fwd X ⊗ rev Y) ⊗ upd X` to `upd Y`. Each phase reads every input of the phases before it.
It is the 3-comb of `para/algebra/PhaseGlue.lean` read through `CombHom.causalEquiv`. -/
@[ext]
structure Hom (X Y : ThreePhaseCausal C) where
  /-- The forward phase. -/
  forward : X.fwd ⟶ Y.fwd
  /-- The reverse phase. -/
  reverse : X.fwd ⊗ Y.rev ⟶ X.rev
  /-- The update phase. -/
  update : (X.fwd ⊗ Y.rev) ⊗ X.upd ⟶ Y.upd

/-- Three-phase causal maps compose phase by phase. The forward phases compose in order, the
reverse phases in the opposite order, and the update phases in order. -/
instance category : Category.{v} (ThreePhaseCausal C) where
  Hom := Hom
  id X := ⟨𝟙 _, snd _ _, snd _ _⟩
  comp f g :=
    ⟨f.forward ≫ g.forward,
      lift (fst _ _) (lift (fst _ _ ≫ f.forward) (snd _ _) ≫ g.reverse) ≫ f.reverse,
      lift (lift (fst _ _ ≫ fst _ _ ≫ f.forward) (fst _ _ ≫ snd _ _))
          (lift (lift (fst _ _ ≫ fst _ _)
              (lift (fst _ _ ≫ fst _ _ ≫ f.forward) (fst _ _ ≫ snd _ _) ≫ g.reverse))
            (snd _ _) ≫ f.update) ≫ g.update⟩
  id_comp f := by apply Hom.ext <;> cartesian_simp
  comp_id f := by apply Hom.ext <;> cartesian_simp
  assoc f g h := by apply Hom.ext <;> cartesian_simp

@[simp] theorem id_forward (X : ThreePhaseCausal C) : (𝟙 X : X ⟶ X).forward = 𝟙 _ := rfl
@[simp] theorem id_reverse (X : ThreePhaseCausal C) : (𝟙 X : X ⟶ X).reverse = snd _ _ := rfl
@[simp] theorem id_update (X : ThreePhaseCausal C) : (𝟙 X : X ⟶ X).update = snd _ _ := rfl

section Comp

variable {X Y Z : ThreePhaseCausal C} (f : X ⟶ Y) (g : Y ⟶ Z)

@[simp] theorem comp_forward : (f ≫ g).forward = f.forward ≫ g.forward := rfl
@[simp] theorem comp_reverse : (f ≫ g).reverse =
    lift (fst _ _) (lift (fst _ _ ≫ f.forward) (snd _ _) ≫ g.reverse) ≫ f.reverse := rfl
@[simp] theorem comp_update : (f ≫ g).update =
    lift (lift (fst _ _ ≫ fst _ _ ≫ f.forward) (fst _ _ ≫ snd _ _))
      (lift (lift (fst _ _ ≫ fst _ _)
          (lift (fst _ _ ≫ fst _ _ ≫ f.forward) (fst _ _ ≫ snd _ _) ≫ g.reverse))
        (snd _ _) ≫ f.update) ≫ g.update := rfl

end Comp

@[ext]
theorem hom_ext {X Y : ThreePhaseCausal C} {f g : X ⟶ Y} (h₁ : f.forward = g.forward)
    (h₂ : f.reverse = g.reverse) (h₃ : f.update = g.update) : f = g :=
  Hom.ext h₁ h₂ h₃

/-- A structural morphism: a morphism on the forward chain, one on the reverse chain read in
`C`, and one on the update chain. The reverse and update phases ignore the inputs of the
earlier phases. -/
def structural {X Y : ThreePhaseCausal C} (a : X.fwd ⟶ Y.fwd) (b : Y.rev ⟶ X.rev)
    (c : X.upd ⟶ Y.upd) : X ⟶ Y :=
  ⟨a, snd _ _ ≫ b, snd _ _ ≫ c⟩

section Structural

variable {X Y : ThreePhaseCausal C} (a : X.fwd ⟶ Y.fwd) (b : Y.rev ⟶ X.rev)
  (c : X.upd ⟶ Y.upd)

@[simp] theorem structural_forward : (structural a b c).forward = a := rfl
@[simp] theorem structural_reverse : (structural a b c).reverse = snd _ _ ≫ b := rfl
@[simp] theorem structural_update : (structural a b c).update = snd _ _ ≫ c := rfl

end Structural

/-- The structural isomorphism of three isomorphisms of `C`. -/
@[simps]
def structuralIso {X Y : ThreePhaseCausal C} (a : X.fwd ≅ Y.fwd) (b : Y.rev ≅ X.rev)
    (c : X.upd ≅ Y.upd) : X ≅ Y where
  hom := structural a.hom b.hom c.hom
  inv := structural a.inv b.inv c.inv
  hom_inv_id := by ext <;> cartesian_simp
  inv_hom_id := by ext <;> cartesian_simp

section Monoidal

/-- The chainwise product of two objects. -/
abbrev tensorObj (X Y : ThreePhaseCausal C) : ThreePhaseCausal C :=
  ⟨X.fwd ⊗ Y.fwd, X.rev ⊗ Y.rev, X.upd ⊗ Y.upd⟩

/-- The product of two three-phase causal maps: each phase of the product runs the two phases
side by side, each on its own part of the inputs. -/
def tensorHom {X Y X' Y' : ThreePhaseCausal C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    tensorObj X X' ⟶ tensorObj Y Y' where
  forward := f.forward ⊗ₘ g.forward
  reverse := lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ f.reverse)
      (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ g.reverse)
  update := lift
      (lift (lift (fst _ _ ≫ fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _ ≫ fst _ _))
        (snd _ _ ≫ fst _ _) ≫ f.update)
      (lift (lift (fst _ _ ≫ fst _ _ ≫ snd _ _) (fst _ _ ≫ snd _ _ ≫ snd _ _))
        (snd _ _ ≫ snd _ _) ≫ g.update)

section TensorHom

variable {X Y X' Y' : ThreePhaseCausal C} (f : X ⟶ Y) (g : X' ⟶ Y')

@[simp] theorem tensorHom_forward : (tensorHom f g).forward = f.forward ⊗ₘ g.forward := rfl
@[simp] theorem tensorHom_reverse : (tensorHom f g).reverse =
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _ ≫ fst _ _) ≫ f.reverse)
      (lift (fst _ _ ≫ snd _ _) (snd _ _ ≫ snd _ _) ≫ g.reverse) := rfl
@[simp] theorem tensorHom_update : (tensorHom f g).update =
    lift
      (lift (lift (fst _ _ ≫ fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _ ≫ fst _ _))
        (snd _ _ ≫ fst _ _) ≫ f.update)
      (lift (lift (fst _ _ ≫ fst _ _ ≫ snd _ _) (fst _ _ ≫ snd _ _ ≫ snd _ _))
        (snd _ _ ≫ snd _ _) ≫ g.update) := rfl

end TensorHom

instance monoidalCategoryStruct : MonoidalCategoryStruct (ThreePhaseCausal C) where
  tensorObj := tensorObj
  tensorHom := tensorHom
  whiskerLeft X _ _ g := tensorHom (𝟙 X) g
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorUnit := ⟨𝟙_ C, 𝟙_ C, 𝟙_ C⟩
  associator X Y Z := structuralIso (α_ X.fwd Y.fwd Z.fwd) (α_ X.rev Y.rev Z.rev).symm
    (α_ X.upd Y.upd Z.upd)
  leftUnitor X := structuralIso (λ_ X.fwd) (λ_ X.rev).symm (λ_ X.upd)
  rightUnitor X := structuralIso (ρ_ X.fwd) (ρ_ X.rev).symm (ρ_ X.upd)

@[simp] theorem tensorHom_def {X Y X' Y' : ThreePhaseCausal C} (f : X ⟶ Y) (g : X' ⟶ Y') :
    f ⊗ₘ g = tensorHom f g := rfl
@[simp] theorem whiskerLeft_def (X : ThreePhaseCausal C) {Y Z : ThreePhaseCausal C}
    (g : Y ⟶ Z) : X ◁ g = tensorHom (𝟙 X) g := rfl
@[simp] theorem whiskerRight_def {X Y : ThreePhaseCausal C} (f : X ⟶ Y) (Z : ThreePhaseCausal C) :
    f ▷ Z = tensorHom f (𝟙 Z) := rfl
@[simp] theorem associator_def (X Y Z : ThreePhaseCausal C) :
    α_ X Y Z = structuralIso (α_ X.fwd Y.fwd Z.fwd) (α_ X.rev Y.rev Z.rev).symm
      (α_ X.upd Y.upd Z.upd) := rfl
@[simp] theorem leftUnitor_def (X : ThreePhaseCausal C) :
    λ_ X = structuralIso (λ_ X.fwd) (λ_ X.rev).symm (λ_ X.upd) := rfl
@[simp] theorem rightUnitor_def (X : ThreePhaseCausal C) :
    ρ_ X = structuralIso (ρ_ X.fwd) (ρ_ X.rev).symm (ρ_ X.upd) := rfl

section Objects

variable (X Y : ThreePhaseCausal C)

@[simp] theorem fwd_tensorObj : (X ⊗ Y).fwd = X.fwd ⊗ Y.fwd := rfl
@[simp] theorem rev_tensorObj : (X ⊗ Y).rev = X.rev ⊗ Y.rev := rfl
@[simp] theorem upd_tensorObj : (X ⊗ Y).upd = X.upd ⊗ Y.upd := rfl
@[simp] theorem fwd_tensorUnit : (𝟙_ (ThreePhaseCausal C)).fwd = 𝟙_ C := rfl
@[simp] theorem rev_tensorUnit : (𝟙_ (ThreePhaseCausal C)).rev = 𝟙_ C := rfl
@[simp] theorem upd_tensorUnit : (𝟙_ (ThreePhaseCausal C)).upd = 𝟙_ C := rfl

end Objects

/-- The category of three-phase causal maps is monoidal, with the chainwise product. -/
instance monoidalCategory : MonoidalCategory (ThreePhaseCausal C) :=
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => by ext <;> cartesian_simp)
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun _ _ _ _ => by ext <;> cartesian_simp)
    (associator_naturality := fun _ _ _ => by ext <;> cartesian_simp)
    (leftUnitor_naturality := fun _ => by ext <;> cartesian_simp)
    (rightUnitor_naturality := fun _ => by ext <;> cartesian_simp)
    (pentagon := fun _ _ _ _ => by ext <;> cartesian_simp)
    (triangle := fun _ _ => by ext <;> cartesian_simp)

end Monoidal

/-- The base functor: a family of morphisms acts on each phase by its component, and the
reverse and update phases ignore the inputs of the earlier phases. -/
def base : Chains C ⥤ ThreePhaseCausal C where
  obj X := ⟨fwdObj X, revObj X, updObj X⟩
  map f := structural (fwdHom f) (revHom f) (updHom f)
  map_id X := by ext <;> cartesian_simp
  map_comp f g := by ext <;> cartesian_simp


/-- The base functor sends a family of morphisms to the structural map of its components. -/
theorem base_map {X Y : Chains C} (f : X ⟶ Y) :
    base.map f = structural (fwdHom f) (revHom f) (updHom f) := rfl

/-- The base functor is strict monoidal. -/
instance base_monoidal : (base (C := C)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f X' => by
        simp only [Iso.refl_hom]
        erw [Category.comp_id, Category.id_comp]
        ext <;> dsimp only [base, structural] <;> cartesian_simp
      μIso_hom_natural_right := fun X' f => by
        simp only [Iso.refl_hom]
        erw [Category.comp_id, Category.id_comp]
        ext <;> dsimp only [base, structural] <;> cartesian_simp
      associativity := fun X Y Z => by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, Category.id_comp, Category.id_comp,
          MonoidalCategory.whiskerLeft_id, Category.comp_id, Category.comp_id]
        ext <;> dsimp only [base, associator_def, structuralIso, structural] <;> cartesian_simp
      left_unitality := fun X => by
        simp only [Iso.refl_hom]
        erw [id_whiskerRight, Category.id_comp, Category.id_comp]
        ext <;> dsimp only [base, leftUnitor_def, structuralIso, structural] <;> cartesian_simp
      right_unitality := fun X => by
        simp only [Iso.refl_hom]
        erw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.id_comp]
        ext <;> dsimp only [base, rightUnitor_def, structuralIso, structural] <;> cartesian_simp }

section Combs

open Causal

/-- The causal family of a three-phase causal map, read from the unit residual. -/
def Hom.toCausal {X Y : ThreePhaseCausal C} (f : X ⟶ Y) :
    Causal (𝟙_ C) [(X.fwd, Y.fwd), (Y.rev, X.rev), (X.upd, Y.upd)] :=
  cons ((λ_ _).hom ≫ f.forward) (cons ((λ_ _).hom ▷ _ ≫ f.reverse)
    (cons (((λ_ _).hom ▷ _) ▷ _ ≫ f.update) nil))

/-- The three-phase causal map of a causal family read from the unit residual. -/
def Hom.ofCausal {X Y : ThreePhaseCausal C} :
    Causal (𝟙_ C) [(X.fwd, Y.fwd), (Y.rev, X.rev), (X.upd, Y.upd)] → (X ⟶ Y)
  | cons a (cons b (cons c nil)) =>
      ⟨(λ_ _).inv ≫ a, (λ_ _).inv ▷ _ ≫ b, ((λ_ _).inv ▷ _) ▷ _ ≫ c⟩

/-- A three-phase causal map is recovered from its causal family. -/
theorem Hom.ofCausal_toCausal {X Y : ThreePhaseCausal C} (f : X ⟶ Y) :
    Hom.ofCausal f.toCausal = f := by
  ext <;> simp [Hom.ofCausal, Hom.toCausal, ← comp_whiskerRight_assoc]

/-- A causal family over the unit with three phases is recovered from its three-phase causal
map. -/
theorem Hom.toCausal_ofCausal {X Y : ThreePhaseCausal C}
    (c : Causal (𝟙_ C) [(X.fwd, Y.fwd), (Y.rev, X.rev), (X.upd, Y.upd)]) :
    (Hom.ofCausal c : X ⟶ Y).toCausal = c := by
  rcases c with _ | ⟨a, _ | ⟨b, _ | ⟨c, ⟨⟩⟩⟩⟩
  simp [Hom.ofCausal, Hom.toCausal, ← comp_whiskerRight_assoc]

/-- The phases of two composable three-phase causal maps `X ⟶ Y ⟶ Z`. -/
abbrev phaseObjects (X Y Z : ThreePhaseCausal C) : PhaseObjects C :=
  [(covariant, X.fwd, Y.fwd, Z.fwd), (contravariant, X.rev, Y.rev, Z.rev),
    (covariant, X.upd, Y.upd, Z.upd)]

/-- The composite of three-phase causal maps is the composite of their causal families,
`Causal.comp`, which is the composite of combs `CombFrom.comp` read through
`CombHom.causalEquiv`. -/
theorem Hom.toCausal_comp {X Y Z : ThreePhaseCausal C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toCausal =
      (Causal.comp (phaseObjects X Y Z) f.toCausal g.toCausal).precomp (λ_ (𝟙_ C)).inv := by
  simp only [Hom.toCausal, Causal.comp, precomp_cons, precomp_nil]
  congr 1
  · cartesian_simp
  congr 1
  · cartesian_simp
  congr 1
  cartesian_simp

/-- The realisation of the comb of a three-phase causal map runs the forward phase, then the
reverse phase, then the update phase. The input is the unit residual, the forward input
`x₁`, the reverse input `y₂` and the update input `x₃`. The outputs are
`y₁ = forward x₁`, `x₂ = reverse (x₁, y₂)` and `y₃ = update ((x₁, y₂), x₃)`. -/
theorem Hom.ev_ofCausal {X Y : ThreePhaseCausal C} (f : X ⟶ Y) :
    (CombFrom.ofCausal f.toCausal).ev =
      lift (snd _ _ ≫ fst _ _ ≫ f.forward)
        (lift (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _) ≫ f.reverse)
          (lift (lift (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _))
              (snd _ _ ≫ snd _ _ ≫ snd _ _ ≫ fst _ _) ≫ f.update)
            (toUnit _))) := by
  simp only [Hom.toCausal, CombFrom.ofCausal, CombFrom.ev, CombFrom.inputs, CombFrom.outputs]
  ext <;> cartesian_simp

end Combs

end ThreePhaseCausal

end ThreePhaseCausalCategory

section ThreePhaseGlue

open FreeDirectedTapedCategory ThreePhaseCausal

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The three-phase causal map of a transfer: the causal family of the 3-comb
`ThreePhase.transferComb` of `para/algebra/PhaseGlue.lean`. -/
def ThreePhaseCausal.transferImage : ∀ {X Y : Chains C},
    (VariantTapedData.threePhase C).Transfer X Y → (base.obj X ⟶ base.obj Y)
  | _, _, .mk _ s t P Q h => Hom.ofCausal (ThreePhase.transferComb s t P Q h).toCausal

/-- The functor from the three-phase category into three-phase causal maps given by the lift
principle: base morphisms go through `ThreePhaseCausal.base` and transfers through
`ThreePhaseCausal.transferImage`. It is strong monoidal. -/
def ThreePhase.toCausal : ThreePhaseTaped C ⥤ ThreePhaseCausal C :=
  FreeDirectedTapedCategory.lift base transferImage

instance : (ThreePhase.toCausal (C := C)).Monoidal :=
  FreeDirectedTapedCategory.lift_monoidal _ _

/-- The map `Ψ` from morphisms of the three-phase category to 3-combs: the comb whose causal
family is the image of the morphism in three-phase causal maps. -/
def ThreePhase.comb {X Y : ThreePhaseTaped C} (F : X ⟶ Y) :
    CombHom C (𝟙_ C) (ThreePhase.signature X Y) :=
  (CombHom.causalEquiv (𝟙_ C) (ThreePhase.signature X Y)).symm
    (ThreePhase.toCausal.map F).toCausal

/-- The causal family of `ThreePhase.comb F` is the causal family of the image of `F` in
three-phase causal maps. -/
theorem ThreePhase.causalEquiv_comb {X Y : ThreePhaseTaped C} (F : X ⟶ Y) :
    CombHom.causalEquiv _ _ (ThreePhase.comb F) = (ThreePhase.toCausal.map F).toCausal :=
  Equiv.apply_symm_apply _ _

/-- `ThreePhase.comb` sends a base morphism to `ThreePhase.baseComb`. -/
theorem ThreePhase.comb_baseHom {X Y : ThreePhaseTaped C} (f : X.chains ⟶ Y.chains) :
    ThreePhase.comb (baseHom (X := X) (Y := Y) f) = (ThreePhase.baseComb f).toHom := by
  refine (Equiv.symm_apply_eq _).mpr ?_
  change Hom.toCausal (base.map f) = (ThreePhase.baseComb f).toCausal
  simp only [Hom.toCausal, ThreePhase.baseComb, CombFrom.toCausal, Causal.precomp_cons,
    Causal.precomp_nil]
  congr 1
  · change (λ_ (fwdObj X.chains)).hom ≫ fwdHom f =
      ((λ_ (fwdObj X.chains)).hom ≫ fwdHom f ≫ (ρ_ (fwdObj Y.chains)).inv) ≫ fst _ _
    cartesian_simp
  congr 1
  · change (λ_ (fwdObj X.chains)).hom ▷ revObj Y.chains ≫ (snd _ _ ≫ revHom f) =
      (((λ_ (fwdObj X.chains)).hom ≫ fwdHom f ≫ (ρ_ (fwdObj Y.chains)).inv) ≫ snd _ _) ▷
          revObj Y.chains ≫
        ((λ_ (revObj Y.chains)).hom ≫ revHom f ≫ (ρ_ (revObj X.chains)).inv) ≫ fst _ _
    cartesian_simp
  congr 1
  change (λ_ (fwdObj X.chains)).hom ▷ revObj Y.chains ▷ updObj X.chains ≫ (snd _ _ ≫ updHom f) =
    (((λ_ (fwdObj X.chains)).hom ≫ fwdHom f ≫ (ρ_ (fwdObj Y.chains)).inv) ≫ snd _ _) ▷
        revObj Y.chains ▷ updObj X.chains ≫
      (((λ_ (revObj Y.chains)).hom ≫ revHom f ≫ (ρ_ (revObj X.chains)).inv) ≫ snd _ _) ▷
          updObj X.chains ≫
        ((λ_ (updObj X.chains)).hom ≫ updHom f ≫ (ρ_ (updObj Y.chains)).inv) ≫ fst _ _
  cartesian_simp

/-- `ThreePhase.comb` sends a transfer to `ThreePhase.transferComb`. -/
theorem ThreePhase.comb_transfer (α : UID) (s t : ThreePhase)
    (P : Directed (ThreePhase.variance s) C) (Q : Directed (ThreePhase.variance t) C)
    (h : (VariantTapedData.threePhase C).link s t P Q) :
    ThreePhase.comb (VariantTaped.transfer _ α s t P Q h) =
      (ThreePhase.transferComb s t P Q h).toHom := by
  refine (Equiv.symm_apply_eq _).mpr ?_
  exact Hom.toCausal_ofCausal _

/-- The product of two 3-combs over a cartesian category: each phase of the product runs the
two phases side by side, each on its own part of the inputs and of the residual. It is the
product `ThreePhaseCausal.tensorHom` of three-phase causal maps, read through
`CombHom.causalEquiv`. -/
def ThreePhase.combTensor {X Y X' Y' : ThreePhaseTaped C}
    (F : CombHom C (𝟙_ C) (ThreePhase.signature X Y))
    (G : CombHom C (𝟙_ C) (ThreePhase.signature X' Y')) :
    CombHom C (𝟙_ C) (ThreePhase.signature (X ⊗ X') (Y ⊗ Y')) :=
  (CombHom.causalEquiv (𝟙_ C) (ThreePhase.signature (X ⊗ X') (Y ⊗ Y'))).symm
    (tensorHom (X := ThreePhase.toCausal.obj X) (Y := ThreePhase.toCausal.obj Y)
      (X' := ThreePhase.toCausal.obj X') (Y' := ThreePhase.toCausal.obj Y')
      (Hom.ofCausal (CombHom.causalEquiv (𝟙_ C) (ThreePhase.signature X Y) F))
      (Hom.ofCausal (CombHom.causalEquiv (𝟙_ C) (ThreePhase.signature X' Y') G))).toCausal

/-- `ThreePhase.toCausal` sends a product of morphisms to the product of their three-phase
causal maps. -/
theorem ThreePhase.toCausal_map_tensorHom {X Y X' Y' : ThreePhaseTaped C} (F : X ⟶ Y)
    (G : X' ⟶ Y') :
    ThreePhase.toCausal.map (F ⊗ₘ G) = ThreePhaseCausal.tensorHom (ThreePhase.toCausal.map F)
      (ThreePhase.toCausal.map G) := by
  change (FreeDirectedTapedCategory.lift ThreePhaseCausal.base transferImage).map (F ⊗ₘ G) = _
  rw [lift_map_tensorHom]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- `ThreePhase.comb` sends a product of morphisms to the product of combs
`ThreePhase.combTensor`. -/
theorem ThreePhase.comb_tensorHom {X Y X' Y' : ThreePhaseTaped C} (F : X ⟶ Y) (G : X' ⟶ Y') :
    ThreePhase.comb (F ⊗ₘ G) = ThreePhase.combTensor (ThreePhase.comb F) (ThreePhase.comb G) := by
  rw [ThreePhase.combTensor, ThreePhase.causalEquiv_comb, ThreePhase.causalEquiv_comb,
    Hom.ofCausal_toCausal, Hom.ofCausal_toCausal, ThreePhase.comb,
    ThreePhase.toCausal_map_tensorHom]
  rfl

/-- The phase glue of a morphism `F` of the three-phase category, the realisation of its
3-comb, is the forward pass, then the reverse pass, then the update pass of its three-phase
causal map. -/
theorem ThreePhase.ev_comb {X Y : ThreePhaseTaped C} (F : X ⟶ Y) :
    (ThreePhase.comb F).ev =
      lift (snd _ _ ≫ fst _ _ ≫ (ThreePhase.toCausal.map F).forward)
        (lift (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _) ≫
            (ThreePhase.toCausal.map F).reverse)
          (lift (lift (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _))
              (snd _ _ ≫ snd _ _ ≫ snd _ _ ≫ fst _ _) ≫ (ThreePhase.toCausal.map F).update)
            (toUnit _))) :=
  Hom.ev_ofCausal _

variable [BraidedCategory C]

/-- Two maps into 3-combs that agree on base morphisms and transfers and preserve composites
and products are equal, since every morphism of the three-phase category is the class of an
expression built from base morphisms and transfers by composites and products. -/
theorem ThreePhase.comb_unique
    (Ψ₁ Ψ₂ : ∀ {X Y : ThreePhaseTaped C}, (X ⟶ Y) → CombHom C (𝟙_ C) (ThreePhase.signature X Y))
    (hbase : ∀ {X Y : ThreePhaseTaped C} (f : X.chains ⟶ Y.chains),
      Ψ₁ (baseHom (X := X) (Y := Y) f) = Ψ₂ (baseHom (X := X) (Y := Y) f))
    (htransfer : ∀ (α : UID) (s t : ThreePhase) (P : Directed (ThreePhase.variance s) C)
        (Q : Directed (ThreePhase.variance t) C) (h : (VariantTapedData.threePhase C).link s t P Q),
      Ψ₁ (VariantTaped.transfer _ α s t P Q h) = Ψ₂ (VariantTaped.transfer _ α s t P Q h))
    (hcomp₁ : ∀ {X Y Z : ThreePhaseTaped C} (F : X ⟶ Y) (G : Y ⟶ Z),
      Ψ₁ (F ≫ G) = CombHom.comp (ThreePhase.objects X Y Z) (Ψ₁ F) (Ψ₁ G))
    (hcomp₂ : ∀ {X Y Z : ThreePhaseTaped C} (F : X ⟶ Y) (G : Y ⟶ Z),
      Ψ₂ (F ≫ G) = CombHom.comp (ThreePhase.objects X Y Z) (Ψ₂ F) (Ψ₂ G))
    (htensor₁ : ∀ {X Y X' Y' : ThreePhaseTaped C} (F : X ⟶ Y) (G : X' ⟶ Y'),
      Ψ₁ (F ⊗ₘ G) = ThreePhase.combTensor (Ψ₁ F) (Ψ₁ G))
    (htensor₂ : ∀ {X Y X' Y' : ThreePhaseTaped C} (F : X ⟶ Y) (G : X' ⟶ Y'),
      Ψ₂ (F ⊗ₘ G) = ThreePhase.combTensor (Ψ₂ F) (Ψ₂ G))
    {X Y : ThreePhaseTaped C} (F : X ⟶ Y) : Ψ₁ F = Ψ₂ F := by
  induction F using Quotient.inductionOn with
  | h e =>
    induction e with
    | base f => exact hbase f
    | transfer τ =>
        cases τ with
        | mk α s t P Q h => exact htransfer α s t P Q h
    | comp f g ihf ihg =>
        change Ψ₁ (homOf f ≫ homOf g) = Ψ₂ (homOf f ≫ homOf g)
        rw [hcomp₁, hcomp₂]
        exact congrArg₂ _ ihf ihg
    | tensor f g ihf ihg =>
        change Ψ₁ (homOf f ⊗ₘ homOf g) = Ψ₂ (homOf f ⊗ₘ homOf g)
        rw [htensor₁, htensor₂]
        exact congrArg₂ _ ihf ihg

/-- `ThreePhase.comb` sends a composite to the composite of combs `CombHom.comp`. The proof
reads both sides through `CombHom.causalEquiv`, where the composite of combs is
`Causal.comp`, by `CombHom.causalEquiv_comp`. -/
theorem ThreePhase.comb_comp {X Y Z : ThreePhaseTaped C} (F : X ⟶ Y) (G : Y ⟶ Z) :
    ThreePhase.comb (F ≫ G) =
      CombHom.comp (ThreePhase.objects X Y Z) (ThreePhase.comb F) (ThreePhase.comb G) := by
  apply (CombHom.causalEquiv _ _).injective
  refine Eq.trans ?_ (CombHom.causalEquiv_comp (ThreePhase.objects X Y Z) (ThreePhase.comb F)
    (ThreePhase.comb G)).symm
  refine (ThreePhase.causalEquiv_comb _).trans ?_
  rw [Functor.map_comp, Hom.toCausal_comp]
  erw [ThreePhase.causalEquiv_comb, ThreePhase.causalEquiv_comb]
  rfl

end ThreePhaseGlue

section Conjecture

open FreeDirectedTapedCategory

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] [SymmetricCategory C]

/-- `ThreePhaseGlueFactorsThroughCombs` of `para/algebra/PhaseGlue.lean` holds over a
cartesian symmetric monoidal category. The map is `ThreePhase.comb`. The statement does not
fix the map on products of morphisms. `threePhaseGlueFactorsThroughCombsMonoidal` proves the
stronger statement, which does. -/
theorem threePhaseGlueFactorsThroughCombs : ThreePhaseGlueFactorsThroughCombs C :=
  ⟨ThreePhase.comb, ThreePhase.comb_baseHom, ThreePhase.comb_transfer, ThreePhase.comb_comp⟩

/-- The statement that gluing the three-phase category factors through 3-combs, with the
product of morphisms included. There is a map `Ψ` into 3-combs that sends a base morphism to
`ThreePhase.baseComb`, a transfer to `ThreePhase.transferComb`, a composite to the composite
of combs and a product to the product of combs `ThreePhase.combTensor`. The clause on
products fixes `Ψ` on every morphism, as `ThreePhase.comb_unique` proves, where
`ThreePhaseGlueFactorsThroughCombs` leaves it free on products. It is stated over a cartesian
category because `ThreePhase.combTensor` is. -/
def ThreePhaseGlueFactorsThroughCombsMonoidal : Prop :=
  ∃ Ψ : ∀ {X Y : ThreePhaseTaped C}, (X ⟶ Y) → CombHom C (𝟙_ C) (ThreePhase.signature X Y),
    (∀ {X Y : ThreePhaseTaped C} (f : X.chains ⟶ Y.chains),
      Ψ (baseHom (X := X) (Y := Y) f) = (ThreePhase.baseComb f).toHom) ∧
    (∀ (α : UID) (s t : ThreePhase) (P : Directed (ThreePhase.variance s) C)
        (Q : Directed (ThreePhase.variance t) C) (h : (VariantTapedData.threePhase C).link s t P Q),
      Ψ (VariantTaped.transfer _ α s t P Q h) = (ThreePhase.transferComb s t P Q h).toHom) ∧
    (∀ {X Y Z : ThreePhaseTaped C} (F : X ⟶ Y) (G : Y ⟶ Z),
      Ψ (F ≫ G) = CombHom.comp (ThreePhase.objects X Y Z) (Ψ F) (Ψ G)) ∧
    (∀ {X Y X' Y' : ThreePhaseTaped C} (F : X ⟶ Y) (G : X' ⟶ Y'),
      Ψ (F ⊗ₘ G) = ThreePhase.combTensor (Ψ F) (Ψ G))

/-- The statement with products implies the statement of `para/algebra/PhaseGlue.lean`. -/
theorem ThreePhaseGlueFactorsThroughCombsMonoidal.toFactorsThroughCombs
    (h : ThreePhaseGlueFactorsThroughCombsMonoidal C) : ThreePhaseGlueFactorsThroughCombs C :=
  let ⟨Ψ, hb, ht, hc, _⟩ := h
  ⟨Ψ, hb, ht, hc⟩

/-- Gluing the three-phase category factors through 3-combs, products included, over a
cartesian symmetric monoidal category. -/
theorem threePhaseGlueFactorsThroughCombsMonoidal :
    ThreePhaseGlueFactorsThroughCombsMonoidal C :=
  ⟨ThreePhase.comb, ThreePhase.comb_baseHom, ThreePhase.comb_transfer, ThreePhase.comb_comp,
    ThreePhase.comb_tensorHom⟩

end Conjecture

section TwoPhase

open CombFrom

variable {T : Type u} [Category.{v} T] [MonoidalCategory T] [BraidedCategory T]

/-- The composite of 2-combs, forward then reverse, is the composite of optics. This checks
`CombHom.comp` on classes against the composition of `Optic T`. -/
theorem CombHom.opticEquiv_comp {X W Y Z U V : T}
    (F : CombHom T (𝟙_ T) [(X, Y), (Z, W)]) (G : CombHom T (𝟙_ T) [(Y, U), (V, Z)]) :
    CombHom.opticEquiv X U V W (CombHom.comp [(covariant, X, Y, U), (contravariant, W, Z, V)] F G) =
      CombHom.opticEquiv X Y Z W F ≫ CombHom.opticEquiv Y U V Z G := by
  obtain ⟨A, rfl⟩ := (CombHom.opticEquiv X Y Z W).symm.surjective F
  obtain ⟨B, rfl⟩ := (CombHom.opticEquiv Y U V Z).symm.surjective G
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  induction A using Quot.inductionOn with
  | h R =>
    induction B using Quot.inductionOn with
    | h S =>
      change ((CombRep.comp [(covariant, X, Y, U), (contravariant, W, Z, V)] (ofOpticRep R)
        (ofOpticRep S)).toOpticRep).toHom = (R.comp S).toHom
      rw [CombRep.comp_ofOpticRep]

end TwoPhase

section TwoChainComb

open MultidirectionalCategory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- The phase glue of the two-chain category as 2-combs preserves composition, in the shape
of `ThreePhaseGlueFactorsThroughCombs`: the comb of a composite is the composite of combs
`CombHom.comp`. -/
theorem MultidirectionalCategory.phaseComb_comp_comb {A B D : MultidirectionalCategory C}
    (F : A ⟶ B) (G : B ⟶ D) :
    phaseComb (F ≫ G) =
      CombHom.comp [(covariant, fwdObj A.chains, fwdObj B.chains, fwdObj D.chains),
        (contravariant, revObj A.chains, revObj B.chains, revObj D.chains)]
        (phaseComb F) (phaseComb G) := by
  apply (CombHom.opticEquiv _ _ _ _).injective
  rw [phaseComb_comp, CombHom.opticEquiv_comp]

end TwoChainComb

end LeanNCD
