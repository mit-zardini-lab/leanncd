/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
Cleaned up by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import para.algebra.GlueCoherence
import para.data_structure.MultidirectionalTaped

/-!
# The braided and symmetric heterogeneous taped category

The authors ruled on 2026-11-25 (recorded in `lean/the project notes) that the heterogeneous taped
category has the naturality properties its chains share, and that the naturality of the
rearrangements with respect to transfers is the relation that makes the structure hold.
This file states that relation and proves its consequences for the braiding.
the paper says that the heterogeneous taped category forms
an SMC. The free construction of `para/data_structure/Taped.lean` does not form one.

The definition schema is `FreeDirectedTapedCategory.TapedQuotient ρ`, stated once for the
free construction of `para/data_structure/FreeTaped.lean`. It is the free taped category
modulo the smallest monoidal congruence in which every rearrangement of the family `ρ` is
natural at every transfer. A `RearrangementFamily` is a family $\rho_A : S(A) \to T(A)$
between two functors $S$ and $T$. `MonoidalQuotient r` is the quotient of a monoidal
category by the monoidal congruence that a relation `r` generates, and it is monoidal.

* `FreeDirectedTapedCategory.BraidedDirectedTaped C Transfer` takes for `ρ` the chainwise
  braiding beside each object $Z$, on either side. It is braided when every chain is braided
  (`braidedCategory`) and symmetric when every chain is symmetric (`symmetricCategory`). The
  functor `base` into it is braided (`baseQuotient_braided`).
* `FreeTapedCategory.BraidedTaped C link` is the same quotient of the free taped category,
  which is the case of `FreeDirectedTapedCategory` whose transfers have the type
  `onChain s P ⟶ onChain t Q`. The namespace `FreeTapedCategory` exports the names of the
  general development and restates `quotient_induction`, `lift_respects_braidingRelation`
  and `liftBraided` with the transfers given by slot, chains and objects.
* `lift_respects_braidingRelation` shows that the relation is sound. A functor given by the
  lift principle from a braided base functor factors through `BraidedTaped`, whatever
  the images of the transfers (`liftBraided`). The glue factors through `BraidedTaped` when
  the product of the chains is braided (`glueBraided`). The product of the chains is braided
  over every symmetric target, by `chainProduct_preservesBraiding` of
  `para/algebra/TapedRearrangement.lean`, and `glueSymmetric` of that file is the resulting
  factorisation of the glue.
* `taped_transfer_not_braidingNatural` shows that the relation is needed. In the two-chain
  taped category over the symmetric category `Width`, a transfer does not commute with the
  chainwise braiding. `free_taped_not_braided` concludes that the chainwise braiding does not
  braid the free taped category.
* `liftBraidedDirected` is the factorisation of `FreeDirectedTapedCategory.lift` through
  `BraidedDirectedTaped`.
* `para/algebra/TapedMarkov.lean` gives the Markov level.

The authors ruled on 2026-11-26 that the chains and the target of the heterogeneous taped
category are symmetric monoidal. `HTC` of `para/data_structure/HTC.lean` is the definition
that carries this requirement: it is `FreeTapedCategory.BraidedTaped C (heterogeneousLink F)`
over symmetric chains and target, with functors that preserve the braiding. The statements of
this file keep their weaker hypotheses, braided chains and a braided target, since they hold
there.

Two statements remain open. `chain_symmetry_of_symmetry` proves that every chain is
symmetric when the braiding of `BraidedTaped` is symmetric, under the assumption that `base`
into `BraidedTaped` is faithful, and that faithfulness is not proved. That `liftBraided` and
`glueBraided` are braided monoidal functors is not stated.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe w v u v' u'

section MonoidalQuotient

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]

/-- The closure of a relation on morphisms under whiskering on either side. Its closure
under composition, which `CategoryTheory.Quotient` takes, is then a monoidal congruence. -/
inductive WhiskerClosure (r : HomRel M) : HomRel M
  | of {X Y : M} {f g : X ⟶ Y} : r f g → WhiskerClosure r f g
  | whiskerLeft (Z : M) {X Y : M} {f g : X ⟶ Y} :
      WhiskerClosure r f g → WhiskerClosure r (Z ◁ f) (Z ◁ g)
  | whiskerRight (Z : M) {X Y : M} {f g : X ⟶ Y} :
      WhiskerClosure r f g → WhiskerClosure r (f ▷ Z) (g ▷ Z)

/-- The quotient of a monoidal category by the smallest monoidal congruence that contains
the relation `r`. -/
abbrev MonoidalQuotient (r : HomRel M) := CategoryTheory.Quotient (WhiskerClosure r)

namespace MonoidalQuotient

variable {r : HomRel M}

theorem compClosure_whiskerLeft (Z : M) {X Y : M} {f g : X ⟶ Y}
    (h : HomRel.CompClosure (WhiskerClosure r) f g) :
    HomRel.CompClosure (WhiskerClosure r) (Z ◁ f) (Z ◁ g) := by
  obtain ⟨a, b, f, m₁, m₂, g, hm⟩ := h
  simpa only [MonoidalCategory.whiskerLeft_comp] using
    HomRel.CompClosure.intro _ _ (Z ◁ f) (Z ◁ m₁) (Z ◁ m₂) (Z ◁ g) (hm.whiskerLeft Z)

theorem compClosure_whiskerRight (Z : M) {X Y : M} {f g : X ⟶ Y}
    (h : HomRel.CompClosure (WhiskerClosure r) f g) :
    HomRel.CompClosure (WhiskerClosure r) (f ▷ Z) (g ▷ Z) := by
  obtain ⟨a, b, f, m₁, m₂, g, hm⟩ := h
  simpa only [MonoidalCategory.comp_whiskerRight] using
    HomRel.CompClosure.intro _ _ (f ▷ Z) (m₁ ▷ Z) (m₂ ▷ Z) (g ▷ Z) (hm.whiskerRight Z)

/-- The class of a morphism of `M`. -/
abbrev mk {X Y : M} (f : X ⟶ Y) : (⟨X⟩ : MonoidalQuotient r) ⟶ ⟨Y⟩ :=
  (Quotient.functor (WhiskerClosure r)).map f

theorem mk_comp {X Y Z : M} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mk (r := r) (f ≫ g) = mk f ≫ mk g := rfl

theorem mk_id (X : M) : mk (r := r) (𝟙 X) = 𝟙 _ := rfl

theorem mk_eq_mk_of_rel {X Y : M} {f g : X ⟶ Y} (h : r f g) : mk (r := r) f = mk g :=
  CategoryTheory.Quotient.sound _ (WhiskerClosure.of h)

/-- Whiskering on the left in the quotient. -/
def whiskerLeftHom (X : MonoidalQuotient r) {Y Z : MonoidalQuotient r} (f : Y ⟶ Z) :
    (⟨X.as ⊗ Y.as⟩ : MonoidalQuotient r) ⟶ ⟨X.as ⊗ Z.as⟩ :=
  Quot.map (X.as ◁ ·) (fun _ _ h => compClosure_whiskerLeft X.as h) f

/-- Whiskering on the right in the quotient. -/
def whiskerRightHom {X Y : MonoidalQuotient r} (f : X ⟶ Y) (Z : MonoidalQuotient r) :
    (⟨X.as ⊗ Z.as⟩ : MonoidalQuotient r) ⟶ ⟨Y.as ⊗ Z.as⟩ :=
  Quot.map (· ▷ Z.as) (fun _ _ h => compClosure_whiskerRight Z.as h) f

/-- The monoidal structure of the quotient, inherited from `M`. -/
instance monoidalCategoryStruct : MonoidalCategoryStruct (MonoidalQuotient r) where
  tensorObj X Y := ⟨X.as ⊗ Y.as⟩
  whiskerLeft := whiskerLeftHom
  whiskerRight := whiskerRightHom
  tensorHom f g := whiskerRightHom f _ ≫ whiskerLeftHom _ g
  tensorUnit := ⟨𝟙_ M⟩
  associator X Y Z := (Quotient.functor _).mapIso (α_ X.as Y.as Z.as)
  leftUnitor X := (Quotient.functor _).mapIso (λ_ X.as)
  rightUnitor X := (Quotient.functor _).mapIso (ρ_ X.as)

theorem mk_whiskerLeft (X : M) {Y Z : M} (f : Y ⟶ Z) :
    mk (r := r) (X ◁ f) = (⟨X⟩ : MonoidalQuotient r) ◁ mk f := rfl

theorem mk_whiskerRight {X Y : M} (f : X ⟶ Y) (Z : M) :
    mk (r := r) (f ▷ Z) = mk f ▷ (⟨Z⟩ : MonoidalQuotient r) := rfl

theorem mk_tensorHom {X Y X' Y' : M} (f : X ⟶ Y) (g : X' ⟶ Y') :
    mk (r := r) (f ⊗ₘ g) = (mk f ⊗ₘ mk g : (⟨X ⊗ X'⟩ : MonoidalQuotient r) ⟶ ⟨Y ⊗ Y'⟩) := by
  rw [tensorHom_def]
  rfl

theorem associator_hom_eq (X Y Z : MonoidalQuotient r) :
    (α_ X Y Z).hom = mk (α_ X.as Y.as Z.as).hom := rfl

theorem leftUnitor_hom_eq (X : MonoidalQuotient r) : (λ_ X).hom = mk (λ_ X.as).hom := rfl

theorem rightUnitor_hom_eq (X : MonoidalQuotient r) : (ρ_ X).hom = mk (ρ_ X.as).hom := rfl

/-- The quotient of a monoidal category by a monoidal congruence is monoidal. -/
instance monoidalCategory : MonoidalCategory (MonoidalQuotient r) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := by
    change mk (𝟙 X.as ▷ Y.as) ≫ mk (X.as ◁ 𝟙 Y.as) = mk (𝟙 (X.as ⊗ Y.as))
    rw [← mk_comp, id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.comp_id]
  tensorHom_comp_tensorHom := by
    rintro ⟨X₁⟩ ⟨Y₁⟩ ⟨Z₁⟩ ⟨X₂⟩ ⟨Y₂⟩ ⟨Z₂⟩ ⟨f₁⟩ ⟨f₂⟩ ⟨g₁⟩ ⟨g₂⟩
    change (mk f₁ ⊗ₘ mk f₂) ≫ (mk g₁ ⊗ₘ mk g₂) = mk (f₁ ≫ g₁) ⊗ₘ mk (f₂ ≫ g₂)
    rw [← mk_tensorHom, ← mk_tensorHom, ← mk_tensorHom, ← mk_comp, tensorHom_comp_tensorHom]
  whiskerLeft_id X Y := congrArg mk (MonoidalCategory.whiskerLeft_id X.as Y.as)
  id_whiskerRight X Y := congrArg mk (id_whiskerRight X.as Y.as)
  associator_naturality := by
    rintro ⟨X₁⟩ ⟨X₂⟩ ⟨X₃⟩ ⟨Y₁⟩ ⟨Y₂⟩ ⟨Y₃⟩ ⟨f₁⟩ ⟨f₂⟩ ⟨f₃⟩
    change ((mk f₁ ⊗ₘ mk f₂) ⊗ₘ mk f₃) ≫ mk (α_ Y₁ Y₂ Y₃).hom =
      mk (α_ X₁ X₂ X₃).hom ≫ (mk f₁ ⊗ₘ (mk f₂ ⊗ₘ mk f₃))
    rw [← mk_tensorHom, ← mk_tensorHom, ← mk_tensorHom, ← mk_tensorHom, ← mk_comp,
      ← mk_comp, associator_naturality]
  leftUnitor_naturality := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩
    exact congrArg mk (leftUnitor_naturality f)
  rightUnitor_naturality := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨f⟩
    exact congrArg mk (rightUnitor_naturality f)
  pentagon W X Y Z := congrArg mk (pentagon W.as X.as Y.as Z.as)
  triangle X Y := congrArg mk (triangle X.as Y.as)

/-- The quotient functor is strict monoidal. -/
instance functor_monoidal : (Quotient.functor (WhiskerClosure r)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => by
        simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
        rfl
      μIso_hom_natural_right := fun _ _ => by
        simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
        rfl
      associativity := fun _ _ _ => by
        simp only [Iso.refl_hom, Category.id_comp, Category.comp_id, id_whiskerRight,
          MonoidalCategory.whiskerLeft_id]
        rfl
      left_unitality := fun _ => by
        simp only [Iso.refl_hom, Category.id_comp, id_whiskerRight]
        rfl
      right_unitality := fun _ => by
        simp only [Iso.refl_hom, Category.id_comp, MonoidalCategory.whiskerLeft_id]
        rfl }

section Lift

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

/-- A monoidal functor that identifies the two sides of every instance of `r` factors
through the quotient by the monoidal congruence that `r` generates. -/
def lift (F : M ⥤ D) [F.Monoidal]
    (H : ∀ {X Y : M} (f g : X ⟶ Y), r f g → F.map f = F.map g) : MonoidalQuotient r ⥤ D :=
  CategoryTheory.Quotient.lift _ F (fun _ _ f g h => by
    induction h with
    | of h => exact H _ _ h
    | whiskerLeft Z _ ih =>
        rw [Functor.Monoidal.map_whiskerLeft, Functor.Monoidal.map_whiskerLeft, ih]
    | whiskerRight Z _ ih =>
        rw [Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_whiskerRight, ih])

theorem lift_spec (F : M ⥤ D) [F.Monoidal]
    (H : ∀ {X Y : M} (f g : X ⟶ Y), r f g → F.map f = F.map g) :
    Quotient.functor _ ⋙ lift F H = F :=
  CategoryTheory.Quotient.lift_spec _ _ _

end Lift

end MonoidalQuotient

end MonoidalQuotient

section RearrangementFamily

variable (M : Type u) [Category.{v} M]

/-- A rearrangement of the heterogeneous taped category, given by its family of components,
in the sense of the authors' ruling of 2026-11-25 recorded in `lean/the project notes. It is a family
of morphisms $\rho_A : S(A) \to T(A)$ indexed by the objects, between two functors `S` and
`T`, with no naturality asked. The
braiding beside an object $Z$ has $S = - \otimes Z$ and $T = Z \otimes -$. The deletion has
$S$ the identity and $T$ constant at the unit. The copy has $T(A) = A \otimes A$. -/
structure RearrangementFamily where
  /-- The functor $S$ that gives the domain of each component. -/
  source : M ⥤ M
  /-- The functor $T$ that gives the codomain of each component. -/
  target : M ⥤ M
  /-- The component $\rho_A : S(A) \to T(A)$. -/
  component : ∀ A : M, source.obj A ⟶ target.obj A

variable {M}

/-- The naturality of an indexed collection `ρ` of rearrangements at a class of generating
morphisms, as a relation on morphisms. For each rearrangement $\rho$ of the collection and
each generator $t : A \to B$, it relates $S(t) \mathbin{;} \rho_B$ to
$\rho_A \mathbin{;} T(t)$. -/
inductive NaturalAt (generator : ∀ {A B : M}, (A ⟶ B) → Prop) {ι : Type*}
    (ρ : ι → RearrangementFamily M) : HomRel M
  | intro (i : ι) {A B : M} (t : A ⟶ B) (ht : generator t) :
      NaturalAt generator ρ ((ρ i).source.map t ≫ (ρ i).component B)
        ((ρ i).component A ≫ (ρ i).target.map t)

end RearrangementFamily

section BraidingClosure

variable {M : Type u} [Category.{v} M] [MonoidalCategory M]
variable (β : ∀ X Y : M, X ⊗ Y ⟶ Y ⊗ X)

/-- A morphism `f` commutes with the family `β` on both sides. -/
def BraidingNatural {X Y : M} (f : X ⟶ Y) : Prop :=
  (∀ Z : M, f ▷ Z ≫ β Y Z = β X Z ≫ Z ◁ f) ∧ (∀ Z : M, Z ◁ f ≫ β Z Y = β Z X ≫ f ▷ Z)

variable {β}

theorem BraidingNatural.comp {X Y Z : M} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : BraidingNatural β f)
    (hg : BraidingNatural β g) : BraidingNatural β (f ≫ g) := by
  refine ⟨fun W => ?_, fun W => ?_⟩
  · rw [comp_whiskerRight, Category.assoc, hg.1 W, reassoc_of% (hf.1 W),
      MonoidalCategory.whiskerLeft_comp]
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg.2 W, reassoc_of% (hf.2 W),
      comp_whiskerRight]

variable (hexL : ∀ X Y Z : M, β (X ⊗ Y) Z =
  (α_ X Y Z).hom ≫ X ◁ β Y Z ≫ (α_ X Z Y).inv ≫ β X Z ▷ Y ≫ (α_ Z X Y).hom)
variable (hexR : ∀ X Y Z : M, β X (Y ⊗ Z) =
  (α_ X Y Z).inv ≫ β X Y ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ β X Z ≫ (α_ Y Z X).inv)

include hexL hexR in
theorem BraidingNatural.whiskerLeft (W : M) {Y Y' : M} {f : Y ⟶ Y'}
    (hf : BraidingNatural β f) : BraidingNatural β (W ◁ f) := by
  refine ⟨fun Z => ?_, fun Z => ?_⟩
  · rw [hexL, hexL, associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, hf.1 Z,
      whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right]
    simp only [Category.assoc]
  · rw [hexR, hexR, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
      associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, hf.2 Z,
      whiskerLeft_comp_assoc, associator_inv_naturality_middle]
    simp only [Category.assoc]

include hexL hexR in
theorem BraidingNatural.whiskerRight {Y Y' : M} {f : Y ⟶ Y'} (hf : BraidingNatural β f)
    (W : M) : BraidingNatural β (f ▷ W) := by
  refine ⟨fun Z => ?_, fun Z => ?_⟩
  · rw [hexL, hexL, associator_naturality_left_assoc, ← whisker_exchange_assoc,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, hf.1 Z,
      comp_whiskerRight_assoc, associator_naturality_middle]
    simp only [Category.assoc]
  · rw [hexR, hexR, associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
      hf.2 Z, comp_whiskerRight_assoc, associator_naturality_left_assoc,
      ← whisker_exchange_assoc, associator_inv_naturality_left]
    simp only [Category.assoc]

include hexL hexR in
theorem BraidingNatural.tensorHom {X Y X' Y' : M} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (hf : BraidingNatural β f) (hg : BraidingNatural β g) : BraidingNatural β (f ⊗ₘ g) := by
  rw [tensorHom_def]
  exact (hf.whiskerRight hexL hexR _).comp (hg.whiskerLeft hexL hexR _)

end BraidingClosure

section BraidedFunctor

variable {E : Type*} [Category E] [MonoidalCategory E] [BraidedCategory E]
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]

/-- A strong monoidal functor that preserves the braiding sends the braiding of `E` to the
braiding of `D` conjugated by its structure isomorphisms. -/
theorem PreservesBraiding.map_braiding {B : E ⥤ D} [B.Monoidal] (hB : PreservesBraiding B)
    (X Y : E) :
    B.map (β_ X Y).hom = Functor.OplaxMonoidal.δ B X Y ≫ (β_ (B.obj X) (B.obj Y)).hom ≫
      Functor.LaxMonoidal.μ B Y X := by
  rw [← hB, Functor.Monoidal.δ_μ_assoc]

end BraidedFunctor

namespace FreeDirectedTapedCategory

universe z

variable {I : Type w} {C : I → Type u}
variable [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]
variable {Transfer : (∀ i, C i) → (∀ i, C i) → Type z}

/-- The transfers among the morphisms of the free taped category. -/
inductive IsTransfer : ∀ {A B : FreeDirectedTapedCategory C Transfer}, (A ⟶ B) → Prop
  | intro {X Y : ∀ i, C i} (τ : Transfer X Y) : IsTransfer (transfer τ)

/-- The free taped category modulo the naturality at transfers of the rearrangements `ρ`.
This is the definition schema: the taped category over chains with a structure is the free
taped category modulo the naturality at transfers of the rearrangements the structure
provides. -/
abbrev TapedQuotient {ι : Type*}
    (ρ : ι → RearrangementFamily (FreeDirectedTapedCategory C Transfer)) :=
  MonoidalQuotient (NaturalAt IsTransfer ρ)

/-- The functor that sends a family of morphisms to its base morphism in a quotient of the
free taped category. -/
def baseQuotient {ι : Type*} (ρ : ι → RearrangementFamily (FreeDirectedTapedCategory C Transfer)) :
    (∀ i, C i) ⥤ TapedQuotient ρ :=
  base ⋙ Quotient.functor _

instance {ι : Type*} (ρ : ι → RearrangementFamily (FreeDirectedTapedCategory C Transfer)) :
    (baseQuotient ρ).Monoidal :=
  inferInstanceAs (base ⋙ Quotient.functor _).Monoidal

section QuotientBase

variable {ι : Type*} {ρ : ι → RearrangementFamily (FreeDirectedTapedCategory C Transfer)}

/-- The base morphism of a family of morphisms, between two objects of the quotient. -/
abbrev baseQ {X Y : TapedQuotient ρ} (f : X.as.chains ⟶ Y.as.chains) : X ⟶ Y :=
  MonoidalQuotient.mk (baseHom f)

theorem baseQ_comp {X Y Z : TapedQuotient ρ} (f : X.as.chains ⟶ Y.as.chains)
    (g : Y.as.chains ⟶ Z.as.chains) : baseQ (X := X) (Y := Z) (f ≫ g) = baseQ f ≫ baseQ g :=
  congrArg MonoidalQuotient.mk (baseHom_comp (X := X.as) (Y := Y.as) (Z := Z.as) f g)

theorem baseQ_id (X : TapedQuotient ρ) : baseQ (X := X) (Y := X) (𝟙 X.as.chains) = 𝟙 X := rfl

theorem baseQ_whiskerRight {X Y : TapedQuotient ρ} (f : X.as.chains ⟶ Y.as.chains)
    (Z : TapedQuotient ρ) :
    baseQ (X := X ⊗ Z) (Y := Y ⊗ Z) (f ▷ Z.as.chains) = baseQ f ▷ Z :=
  congrArg MonoidalQuotient.mk (baseHom_whiskerRight (X := X.as) (Y := Y.as) f Z.as)

theorem baseQ_whiskerLeft (X : TapedQuotient ρ) {Y Z : TapedQuotient ρ}
    (f : Y.as.chains ⟶ Z.as.chains) :
    baseQ (X := X ⊗ Y) (Y := X ⊗ Z) (X.as.chains ◁ f) = X ◁ baseQ f :=
  congrArg MonoidalQuotient.mk (baseHom_whiskerLeft X.as (Y := Y.as) (Z := Z.as) f)

theorem baseQ_tensorHom {X Y X' Y' : TapedQuotient ρ} (f : X.as.chains ⟶ Y.as.chains)
    (g : X'.as.chains ⟶ Y'.as.chains) :
    baseQ (X := X ⊗ X') (Y := Y ⊗ Y') (f ⊗ₘ g) = baseQ f ⊗ₘ baseQ g :=
  (congrArg MonoidalQuotient.mk
    (baseHom_tensor (X := X.as) (Y := Y.as) (X' := X'.as) (Y' := Y'.as) f g)).trans
    (MonoidalQuotient.mk_tensorHom _ _)

theorem associator_hom_eq_baseQ (X Y Z : TapedQuotient ρ) :
    (α_ X Y Z).hom = baseQ (α_ X.as.chains Y.as.chains Z.as.chains).hom := rfl

theorem associator_inv_eq_baseQ (X Y Z : TapedQuotient ρ) :
    (α_ X Y Z).inv = baseQ (α_ X.as.chains Y.as.chains Z.as.chains).inv := rfl

theorem leftUnitor_hom_eq_baseQ (X : TapedQuotient ρ) :
    (λ_ X).hom = baseQ (λ_ X.as.chains).hom := rfl

theorem rightUnitor_hom_eq_baseQ (X : TapedQuotient ρ) :
    (ρ_ X).hom = baseQ (ρ_ X.as.chains).hom := rfl

theorem leftUnitor_inv_eq_baseQ (X : TapedQuotient ρ) :
    (λ_ X).inv = baseQ (λ_ X.as.chains).inv := rfl

theorem rightUnitor_inv_eq_baseQ (X : TapedQuotient ρ) :
    (ρ_ X).inv = baseQ (ρ_ X.as.chains).inv := rfl

/-- Induction on the morphisms of a quotient of the free taped category: a property that
holds for base morphisms and transfers and is closed under composition and the monoidal
product holds for every morphism. -/
theorem quotient_induction {P : ∀ {X Y : TapedQuotient ρ}, (X ⟶ Y) → Prop}
    (hbase : ∀ {X Y : TapedQuotient ρ} (f : X.as.chains ⟶ Y.as.chains), P (baseQ f))
    (htransfer : ∀ {X Y : ∀ i, C i} (τ : Transfer X Y),
      P (MonoidalQuotient.mk (r := NaturalAt IsTransfer ρ) (transfer τ)))
    (hcomp : ∀ {X Y Z : TapedQuotient ρ} (f : X ⟶ Y) (g : Y ⟶ Z), P f → P g → P (f ≫ g))
    (htensor : ∀ {X Y X' Y' : TapedQuotient ρ} (f : X ⟶ Y) (g : X' ⟶ Y'), P f → P g →
      P (f ⊗ₘ g)) :
    ∀ {X Y : TapedQuotient ρ} (f : X ⟶ Y), P f := by
  refine CategoryTheory.Quotient.induction _ ?_
  intro A B f
  induction f using Quotient.inductionOn with
  | h e =>
    induction e with
    | base f => exact hbase (X := ⟨⟨_⟩⟩) (Y := ⟨⟨_⟩⟩) f
    | transfer τ => exact htransfer τ
    | comp f g ihf ihg => exact hcomp _ _ ihf ihg
    | tensor f g ihf ihg =>
        change P (MonoidalQuotient.mk (homOf f ⊗ₘ homOf g))
        rw [MonoidalQuotient.mk_tensorHom]
        exact htensor _ _ ihf ihg

end QuotientBase

section Braided

variable [∀ i, BraidedCategory (C i)]

/-- The chainwise braiding $\boxtimes_i \beta_{X_i, Y_i}$, the base morphism of the braiding
of the product of the chains. -/
def chainBraiding (X Y : FreeDirectedTapedCategory C Transfer) : X ⊗ Y ⟶ Y ⊗ X :=
  baseHom (β_ X.chains Y.chains).hom

variable (C Transfer) in
/-- The rearrangements of the braided level: for each object $Z$, the braiding with $Z$ on
the right, $\beta_{A, Z} : A \otimes Z \to Z \otimes A$, and on the left,
$\beta_{Z, A} : Z \otimes A \to A \otimes Z$. -/
def braidingRearrangement :
    FreeDirectedTapedCategory C Transfer ⊕ FreeDirectedTapedCategory C Transfer →
      RearrangementFamily (FreeDirectedTapedCategory C Transfer)
  | .inl Z => ⟨tensorRight Z, tensorLeft Z, fun A => chainBraiding A Z⟩
  | .inr Z => ⟨tensorLeft Z, tensorRight Z, fun A => chainBraiding Z A⟩

variable (C Transfer) in
/-- The braided taped category: the free taped category modulo the naturality of the
chainwise braiding at transfers,
$(\tau \otimes Z) \mathbin{;} \beta_{B, Z} = \beta_{A, Z} \mathbin{;} (Z \otimes \tau)$ and
$(Z \otimes \tau) \mathbin{;} \beta_{Z, B} = \beta_{Z, A} \mathbin{;} (\tau \otimes Z)$ for a
transfer $\tau : A \to B$. When every chain is symmetric the second equation follows from
the first. On a reverse chain the chain category is the opposite category, and its braiding
is the braiding of the underlying category read backwards. -/
abbrev BraidedDirectedTaped := TapedQuotient (braidingRearrangement C Transfer)

section ContainsBraiding

variable {ι : Type*} {ρ : ι → RearrangementFamily (FreeDirectedTapedCategory C Transfer)}

variable (ρ) in
/-- The family of rearrangements `ρ` contains the braiding rearrangements. -/
def ContainsBraiding : Prop :=
  ∀ j, ∃ i, ρ i = braidingRearrangement C Transfer j

/-- The chainwise braiding in a quotient of the free taped category. -/
abbrev braidingQ (X Y : TapedQuotient ρ) : X ⊗ Y ⟶ Y ⊗ X :=
  baseQ (β_ X.as.chains Y.as.chains).hom

theorem braidingQ_hexL (X Y Z : TapedQuotient ρ) :
    braidingQ (X ⊗ Y) Z = (α_ X Y Z).hom ≫ X ◁ braidingQ Y Z ≫ (α_ X Z Y).inv ≫
      braidingQ X Z ▷ Y ≫ (α_ Z X Y).hom := by
  simp only [braidingQ, associator_hom_eq_baseQ, associator_inv_eq_baseQ,
    ← baseQ_whiskerLeft, ← baseQ_whiskerRight, ← baseQ_comp]
  exact congrArg baseQ (BraidedCategory.braiding_tensor_left_hom _ _ _)

theorem braidingQ_hexR (X Y Z : TapedQuotient ρ) :
    braidingQ X (Y ⊗ Z) = (α_ X Y Z).inv ≫ braidingQ X Y ▷ Z ≫ (α_ Y X Z).hom ≫
      Y ◁ braidingQ X Z ≫ (α_ Y Z X).inv := by
  simp only [braidingQ, associator_hom_eq_baseQ, associator_inv_eq_baseQ,
    ← baseQ_whiskerLeft, ← baseQ_whiskerRight, ← baseQ_comp]
  exact congrArg baseQ (BraidedCategory.braiding_tensor_right_hom _ _ _)

theorem braidingQ_naturalAt_transfer (hρ : ContainsBraiding ρ) (j) {X Y : ∀ i, C i}
    (τ : Transfer X Y) :
    MonoidalQuotient.mk (r := NaturalAt IsTransfer ρ)
        ((braidingRearrangement C Transfer j).source.map (transfer τ) ≫
          (braidingRearrangement C Transfer j).component _) =
      MonoidalQuotient.mk ((braidingRearrangement C Transfer j).component _ ≫
        (braidingRearrangement C Transfer j).target.map (transfer τ)) := by
  obtain ⟨i, hi⟩ := hρ j
  have hrel := NaturalAt.intro (ρ := ρ) i _ (IsTransfer.intro τ)
  rw [hi] at hrel
  exact MonoidalQuotient.mk_eq_mk_of_rel hrel

/-- Every morphism of a quotient that contains the braiding rearrangements commutes with
the chainwise braiding on both sides. Base morphisms commute with it because the braiding of
the product of the chains is natural, transfers commute with it by the relation, and the
hexagon equations carry the property through composition and the monoidal product. -/
theorem braidingNatural (hρ : ContainsBraiding ρ) {X Y : TapedQuotient ρ} (f : X ⟶ Y) :
    BraidingNatural braidingQ f := by
  induction f using quotient_induction with
  | hbase f =>
      refine ⟨fun Z => ?_, fun Z => ?_⟩
      · rw [← baseQ_whiskerRight, ← baseQ_whiskerLeft, ← baseQ_comp, ← baseQ_comp,
          BraidedCategory.braiding_naturality_left]
      · rw [← baseQ_whiskerRight, ← baseQ_whiskerLeft, ← baseQ_comp, ← baseQ_comp,
          BraidedCategory.braiding_naturality_right]
  | htransfer τ =>
      exact ⟨fun Z => braidingQ_naturalAt_transfer hρ (Sum.inl Z.as) τ,
        fun Z => braidingQ_naturalAt_transfer hρ (Sum.inr Z.as) τ⟩
  | hcomp f g hf hg => exact hf.comp hg
  | htensor f g hf hg => exact hf.tensorHom braidingQ_hexL braidingQ_hexR hg

/-- A quotient of the free taped category that contains the braiding rearrangements is
braided when every chain is braided, with the chainwise braiding. -/
@[instance_reducible]
def braidedCategoryOf (hρ : ContainsBraiding ρ) : BraidedCategory (TapedQuotient ρ) where
  braiding X Y :=
    { hom := braidingQ X Y
      inv := baseQ (β_ X.as.chains Y.as.chains).inv
      hom_inv_id := by rw [← baseQ_comp, Iso.hom_inv_id, baseQ_id]
      inv_hom_id := by rw [← baseQ_comp, Iso.inv_hom_id, baseQ_id] }
  braiding_naturality_right X _ _ f := (braidingNatural hρ f).2 X
  braiding_naturality_left f Z := (braidingNatural hρ f).1 Z
  hexagon_forward X Y Z := by
    simp only [braidingQ, associator_hom_eq_baseQ, ← baseQ_whiskerLeft,
      ← baseQ_whiskerRight, ← baseQ_comp]
    exact congrArg baseQ (BraidedCategory.hexagon_forward _ _ _)
  hexagon_reverse X Y Z := by
    simp only [braidingQ, associator_inv_eq_baseQ, ← baseQ_whiskerLeft,
      ← baseQ_whiskerRight, ← baseQ_comp]
    exact congrArg baseQ (BraidedCategory.hexagon_reverse _ _ _)

end ContainsBraiding

theorem containsBraiding_braidingRearrangement :
    ContainsBraiding (braidingRearrangement C Transfer) := fun j => ⟨j, rfl⟩

/-- The braided taped category is braided when every chain category is braided. -/
instance braidedCategory : BraidedCategory (BraidedDirectedTaped C Transfer) :=
  braidedCategoryOf containsBraiding_braidingRearrangement

theorem braiding_hom_eq (X Y : BraidedDirectedTaped C Transfer) :
    (β_ X Y).hom = baseQ (β_ X.as.chains Y.as.chains).hom := rfl

/-- The functor `base` into the braided taped category is braided. -/
instance baseQuotient_braided :
    (baseQuotient (braidingRearrangement C Transfer)).Braided where
  braided X Y := by
    have hμ : ∀ A B : ∀ i, C i,
        Functor.LaxMonoidal.μ (baseQuotient (braidingRearrangement C Transfer)) A B = 𝟙 _ :=
      fun A B => by
        erw [Functor.LaxMonoidal.comp_μ]
        exact (Category.id_comp _).trans ((Quotient.functor _).map_id _)
    rw [hμ, hμ]
    erw [Category.id_comp, Category.comp_id]
    rfl

section Semantics

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]

/-- In a braided target, the two sides of the braiding relation with the transfer in the left
factor have the same image, whatever the image `x` of the transfer. -/
theorem braidingRelation_image_left {E : Type*} [Category E] [MonoidalCategory E]
    (G : E ⥤ D) [G.Monoidal] {A A' Z : E} (x : G.obj A ⟶ G.obj A') :
    (Functor.OplaxMonoidal.δ G A Z ≫ (x ⊗ₘ 𝟙 (G.obj Z)) ≫ Functor.LaxMonoidal.μ G A' Z) ≫
        Functor.OplaxMonoidal.δ G A' Z ≫ (β_ _ _).hom ≫ Functor.LaxMonoidal.μ G Z A' =
      (Functor.OplaxMonoidal.δ G A Z ≫ (β_ _ _).hom ≫ Functor.LaxMonoidal.μ G Z A) ≫
        Functor.OplaxMonoidal.δ G Z A ≫ (𝟙 (G.obj Z) ⊗ₘ x) ≫ Functor.LaxMonoidal.μ G Z A' := by
  simp [BraidedCategory.braiding_naturality_left_assoc]

/-- In a braided target, the two sides of the braiding relation with the transfer in the right
factor have the same image, whatever the image `x` of the transfer. -/
theorem braidingRelation_image_right {E : Type*} [Category E] [MonoidalCategory E]
    (G : E ⥤ D) [G.Monoidal] {A A' Z : E} (x : G.obj A ⟶ G.obj A') :
    (Functor.OplaxMonoidal.δ G Z A ≫ (𝟙 (G.obj Z) ⊗ₘ x) ≫ Functor.LaxMonoidal.μ G Z A') ≫
        Functor.OplaxMonoidal.δ G Z A' ≫ (β_ _ _).hom ≫ Functor.LaxMonoidal.μ G A' Z =
      (Functor.OplaxMonoidal.δ G Z A ≫ (β_ _ _).hom ≫ Functor.LaxMonoidal.μ G A Z) ≫
        Functor.OplaxMonoidal.δ G A Z ≫ (x ⊗ₘ 𝟙 (G.obj Z)) ≫ Functor.LaxMonoidal.μ G A' Z := by
  simp [BraidedCategory.braiding_naturality_right_assoc]

/-- The relation of the braided taped category is sound. Let `G` be a strong monoidal functor
out of the product of the chains into a braided target, and let `G` preserve the braiding.
For any images `τ` of the transfers, the functor `lift G τ` of the lift principle sends both
sides of each instance of the relation to the same morphism. The reason is that the braiding
of the target is natural for every morphism. -/
theorem lift_respects_braidingRelation (G : (∀ i, C i) ⥤ D) [G.Monoidal]
    (hB : PreservesBraiding G) (τ : ∀ {X Y : ∀ i, C i}, Transfer X Y → (G.obj X ⟶ G.obj Y))
    {X Y : FreeDirectedTapedCategory C Transfer} (f g : X ⟶ Y)
    (h : NaturalAt IsTransfer (braidingRearrangement C Transfer) f g) :
    (lift G τ).map f = (lift G τ).map g := by
  obtain ⟨j, _, ht⟩ := h
  obtain ⟨t⟩ := ht
  rcases j with Z | Z
  · change (lift G τ).map (transfer t ⊗ₘ 𝟙 Z) ≫ G.map (β_ _ _).hom =
      G.map (β_ _ _).hom ≫ (lift G τ).map (𝟙 Z ⊗ₘ transfer t)
    rw [lift_map_tensorHom, lift_map_tensorHom, hB.map_braiding, hB.map_braiding]
    simp only [CategoryTheory.Functor.map_id, lift_map_transfer]
    exact braidingRelation_image_left G (τ t)
  · change (lift G τ).map (𝟙 Z ⊗ₘ transfer t) ≫ G.map (β_ _ _).hom =
      G.map (β_ _ _).hom ≫ (lift G τ).map (transfer t ⊗ₘ 𝟙 Z)
    rw [lift_map_tensorHom, lift_map_tensorHom, hB.map_braiding, hB.map_braiding]
    simp only [CategoryTheory.Functor.map_id, lift_map_transfer]
    exact braidingRelation_image_right G (τ t)

/-- The functor out of the braided taped category given by the lift principle from a strong
monoidal functor `G` that preserves the braiding and any images `τ` of the transfers. -/
def liftBraidedDirected (G : (∀ i, C i) ⥤ D) [G.Monoidal] (hB : PreservesBraiding G)
    (τ : ∀ {X Y : ∀ i, C i}, Transfer X Y → (G.obj X ⟶ G.obj Y)) :
    BraidedDirectedTaped C Transfer ⥤ D :=
  MonoidalQuotient.lift (lift G τ) (lift_respects_braidingRelation G hB τ)

/-- The functor `liftBraidedDirected G hB τ` agrees with `lift G τ` on the free taped
category. -/
theorem liftBraidedDirected_spec (G : (∀ i, C i) ⥤ D) [G.Monoidal] (hB : PreservesBraiding G)
    (τ : ∀ {X Y : ∀ i, C i}, Transfer X Y → (G.obj X ⟶ G.obj Y)) :
    Quotient.functor _ ⋙ liftBraidedDirected G hB τ = lift G τ :=
  MonoidalQuotient.lift_spec _ (lift_respects_braidingRelation G hB τ)

end Semantics

end Braided

section Symmetric

variable [∀ i, SymmetricCategory (C i)]

/-- A quotient of the free taped category that contains the braiding rearrangements is
symmetric when every chain is symmetric. -/
@[instance_reducible]
def symmetricCategoryOf {ι : Type*}
    {ρ : ι → RearrangementFamily (FreeDirectedTapedCategory C Transfer)}
    (hρ : ContainsBraiding ρ) : SymmetricCategory (TapedQuotient ρ) where
  toBraidedCategory := braidedCategoryOf hρ
  symmetry X Y := by
    change baseQ _ ≫ baseQ _ = _
    rw [← baseQ_comp, SymmetricCategory.symmetry]
    rfl

/-- The braided taped category is symmetric when every chain category is symmetric. -/
instance symmetricCategory : SymmetricCategory (BraidedDirectedTaped C Transfer) :=
  symmetricCategoryOf containsBraiding_braidingRearrangement

end Symmetric

end FreeDirectedTapedCategory

namespace FreeTapedCategory

export FreeDirectedTapedCategory (IsTransfer TapedQuotient baseQuotient baseQ baseQ_comp
  baseQ_id baseQ_whiskerRight baseQ_whiskerLeft baseQ_tensorHom associator_hom_eq_baseQ
  associator_inv_eq_baseQ leftUnitor_hom_eq_baseQ rightUnitor_hom_eq_baseQ
  leftUnitor_inv_eq_baseQ rightUnitor_inv_eq_baseQ chainBraiding ContainsBraiding braidingQ
  braidingQ_hexL braidingQ_hexR braidingNatural braidedCategoryOf
  containsBraiding_braidingRearrangement braiding_hom_eq baseQuotient_braided
  braidingRelation_image_left braidingRelation_image_right symmetricCategoryOf)

variable {I : Type w} [DecidableEq I] {C : I → Type u}
variable [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]
variable {link : ∀ s t : I, C s → C t → Prop}

section QuotientBase

variable {ι : Type*} {ρ : ι → RearrangementFamily (FreeTapedCategory C link)}

/-- Induction on the morphisms of a quotient of the free taped category, with the transfers
given by slot, chains and objects: a property that holds for base morphisms and transfers
and is closed under composition and the monoidal product holds for every morphism. -/
theorem quotient_induction {P : ∀ {X Y : TapedQuotient ρ}, (X ⟶ Y) → Prop}
    (hbase : ∀ {X Y : TapedQuotient ρ} (f : X.as.chains ⟶ Y.as.chains), P (baseQ f))
    (htransfer : ∀ (α : UID) (s t : I) (P' : C s) (Q : C t) (h : link s t P' Q),
      P (MonoidalQuotient.mk (r := NaturalAt IsTransfer ρ) (transfer α s t P' Q h)))
    (hcomp : ∀ {X Y Z : TapedQuotient ρ} (f : X ⟶ Y) (g : Y ⟶ Z), P f → P g → P (f ≫ g))
    (htensor : ∀ {X Y X' Y' : TapedQuotient ρ} (f : X ⟶ Y) (g : X' ⟶ Y'), P f → P g →
      P (f ⊗ₘ g)) :
    ∀ {X Y : TapedQuotient ρ} (f : X ⟶ Y), P f :=
  FreeDirectedTapedCategory.quotient_induction hbase
    (fun τ => match τ with | .mk α s t P' Q h => htransfer α s t P' Q h) hcomp htensor

end QuotientBase

section Braided

variable [∀ i, BraidedCategory (C i)]

variable (C link) in
/-- The rearrangements of the braided level of the free taped category,
`FreeDirectedTapedCategory.braidingRearrangement` for the transfers `TapedTransfer link`. -/
abbrev braidingRearrangement :
    FreeTapedCategory C link ⊕ FreeTapedCategory C link →
      RearrangementFamily (FreeTapedCategory C link) :=
  FreeDirectedTapedCategory.braidingRearrangement C (TapedTransfer link)

variable (C link) in
/-- The braided heterogeneous taped category: the free taped category modulo the naturality
of the chainwise braiding at transfers,
$(\tau \otimes Z) \mathbin{;} \beta_{B, Z} = \beta_{A, Z} \mathbin{;} (Z \otimes \tau)$ and
$(Z \otimes \tau) \mathbin{;} \beta_{Z, B} = \beta_{Z, A} \mathbin{;} (\tau \otimes Z)$ for a
transfer $\tau : A \to B$. It is `FreeDirectedTapedCategory.BraidedDirectedTaped` for the
transfers `TapedTransfer link`. -/
abbrev BraidedTaped := FreeDirectedTapedCategory.BraidedDirectedTaped C (TapedTransfer link)

theorem braidingQ_naturalAt_transfer {ι : Type*}
    {ρ : ι → RearrangementFamily (FreeTapedCategory C link)} (hρ : ContainsBraiding ρ) (j)
    (α : UID) (s t : I) (P : C s) (Q : C t) (h : link s t P Q) :
    MonoidalQuotient.mk (r := NaturalAt IsTransfer ρ)
        ((braidingRearrangement C link j).source.map (transfer α s t P Q h) ≫
          (braidingRearrangement C link j).component _) =
      MonoidalQuotient.mk ((braidingRearrangement C link j).component _ ≫
        (braidingRearrangement C link j).target.map (transfer α s t P Q h)) :=
  FreeDirectedTapedCategory.braidingQ_naturalAt_transfer hρ j (.mk α s t P Q h)

/-- The braided heterogeneous taped category is braided when every chain is braided. -/
abbrev braidedCategory : BraidedCategory (BraidedTaped C link) :=
  FreeDirectedTapedCategory.braidedCategory

/-- The easy direction of "only if": when the functor `base` into the braided heterogeneous
taped category is faithful and the chainwise braiding there is symmetric, every chain is
symmetric. Faithfulness of `base` is assumed, since its proof needs a normal form of taped
expressions. -/
theorem chain_symmetry_of_symmetry [(baseQuotient (braidingRearrangement C link)).Faithful]
    (hsymm : ∀ X Y : BraidedTaped C link, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y))
    (i : I) (A B : C i) : (β_ A B).hom ≫ (β_ B A).hom = 𝟙 (A ⊗ B) := by
  have hpi : ∀ X Y : ∀ j, C j, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := fun X Y =>
    (baseQuotient (braidingRearrangement C link)).map_injective (by
      rw [Functor.map_comp, CategoryTheory.Functor.map_id]
      exact hsymm ⟨⟨X⟩⟩ ⟨⟨Y⟩⟩)
  have h := congrFun (hpi (onChain i A) (onChain i B)) i
  change (β_ (onChain i A i) (onChain i B i)).hom ≫ (β_ _ _).hom = 𝟙 _ at h
  rwa [onChain_self, onChain_self] at h

section Semantics

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]

/-- The relation of the braided heterogeneous taped category is sound. Let `G` be a strong
monoidal functor out of the product of the chains into a braided target, and let `G`
preserve the braiding. For any images `τ` of the transfers, the functor `lift G τ` of the
lift principle sends both sides of each instance of the relation to the same morphism.
The reason is that the braiding of the target is natural for every morphism. -/
theorem lift_respects_braidingRelation (G : (∀ i, C i) ⥤ D) [G.Monoidal]
    (hB : PreservesBraiding G)
    (τ : ∀ (_ : UID) (s t : I) (P : C s) (Q : C t), link s t P Q →
      (G.obj (onChain s P) ⟶ G.obj (onChain t Q)))
    {X Y : FreeTapedCategory C link} (f g : X ⟶ Y)
    (h : NaturalAt IsTransfer (braidingRearrangement C link) f g) :
    (lift G τ).map f = (lift G τ).map g :=
  FreeDirectedTapedCategory.lift_respects_braidingRelation G hB (liftTransfer G τ) f g h

/-- The functor out of the braided heterogeneous taped category given by the recursion
principle from a strong monoidal functor `G` that preserves the braiding and any images `τ`
of the transfers. -/
def liftBraided (G : (∀ i, C i) ⥤ D) [G.Monoidal] (hB : PreservesBraiding G)
    (τ : ∀ (_ : UID) (s t : I) (P : C s) (Q : C t), link s t P Q →
      (G.obj (onChain s P) ⟶ G.obj (onChain t Q))) :
    BraidedTaped C link ⥤ D :=
  MonoidalQuotient.lift (lift G τ) (lift_respects_braidingRelation G hB τ)

/-- The glue $\Gamma$ of `para/algebra/Glue.lean` factors through the braided heterogeneous
taped category when the product of the chains, `chainProduct F i l`, preserves the braiding.
`glueSymmetric` of `para/algebra/TapedRearrangement.lean` discharges that hypothesis for
every symmetric target and chain functors that preserve the braiding. -/
def glueBraided (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal] (i : I) (l : List I)
    (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l)
    (share : ∀ s t P Q, link s t P Q → ((F s).obj P ≅ (F t).obj Q))
    (hB : PreservesBraiding (chainProduct F i l)) : BraidedTaped C link ⥤ D :=
  MonoidalQuotient.lift (glue F i l hnd hall share)
    (lift_respects_braidingRelation (chainProduct F i l) hB _)

/-- The factorisation `glueBraided` agrees with the glue on the free taped category. -/
theorem glueBraided_spec (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal] (i : I) (l : List I)
    (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l)
    (share : ∀ s t P Q, link s t P Q → ((F s).obj P ≅ (F t).obj Q))
    (hB : PreservesBraiding (chainProduct F i l)) :
    Quotient.functor _ ⋙ glueBraided F i l hnd hall share hB = glue F i l hnd hall share :=
  MonoidalQuotient.lift_spec _ (lift_respects_braidingRelation (chainProduct F i l) hB _)

end Semantics

end Braided

section Symmetric

variable [∀ i, SymmetricCategory (C i)]

/-- The braided heterogeneous taped category is symmetric when every chain is symmetric. -/
abbrev symmetricCategory : SymmetricCategory (BraidedTaped C link) :=
  FreeDirectedTapedCategory.symmetricCategory

end Symmetric

end FreeTapedCategory

/-- The statement that the product of the chains, `chainProduct F i l`, preserves the
braiding when the target is symmetric and every chain functor preserves the braiding, for
chain categories in `Type` and a target in `Type 1`. It was first stated as a conjecture.
It is proved as `chainProductBraided` in `para/algebra/TapedRearrangement.lean`, and the
statement at every universe is `chainProduct_preservesBraiding` of the same file. The
symmetry of the target is used where the interleaving `tensorμ` of two products meets the
braiding. -/
def ChainProductBraidedConjecture : Prop :=
  ∀ (I : Type) [DecidableEq I] (C : I → Type) [∀ i, Category.{0} (C i)]
    [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] (D : Type 1)
    [Category.{0} D] [MonoidalCategory D] [SymmetricCategory D] (F : ∀ i, C i ⥤ D)
    [∀ i, (F i).Monoidal], (∀ i, PreservesBraiding (F i)) →
    ∀ (i : I) (l : List I), PreservesBraiding (chainProduct F i l)

section NotBraided

/-- A chain category for the counterexample: the discrete monoidal category of the natural
numbers under addition, whose object $n$ stands for $n$ wires. Its braiding is the identity,
so it is symmetric. -/
abbrev Width := Discrete (Multiplicative ℕ)

instance : SymmetricCategory Width where
  symmetry _ _ := Subsingleton.elim _ _

/-- The number of wires on the chain `true`. -/
def width (X : Bool → Width) : ℕ := Multiplicative.toAdd (X true).as

theorem width_eq {X Y : Bool → Width} (f : X ⟶ Y) : width X = width Y :=
  congrArg Multiplicative.toAdd (Discrete.eq_of_hom (f true))

theorem eq_of_hom_width {X Y : Bool → Width} (f : X ⟶ Y) : X = Y :=
  funext fun i => Discrete.ext (Discrete.eq_of_hom (f i))

/-- The functor that sends a family of widths to the bit strings on the chain `true`. It is
the cut onto the chain `true`, read in `Type`. -/
def bitsOnTrue : (Bool → Width) ⥤ Type where
  obj X := Fin (width X) → Bool
  map f := TypeCat.ofHom fun g => g ∘ Fin.cast (width_eq f).symm
  map_id _ := rfl
  map_comp _ _ := rfl

theorem bitsOnTrue_map_eq_id {X : Bool → Width} (f : X ⟶ X) : bitsOnTrue.map f = 𝟙 _ := rfl

theorem append_assoc_cast {m n p : ℕ} (a : Fin m → Bool) (b : Fin n → Bool)
    (c : Fin p → Bool) (h : m + (n + p) = m + n + p) :
    Fin.append (Fin.append a b) c ∘ Fin.cast h = Fin.append a (Fin.append b c) := by
  rw [Fin.append_assoc]
  rfl

theorem elim0_append_cast {n : ℕ} (a : Fin n → Bool) (h : n = 0 + n) :
    a = Fin.append Fin.elim0 a ∘ Fin.cast h := by
  rw [Fin.elim0_append]
  rfl

theorem append_elim0_cast {n : ℕ} (a : Fin n → Bool) (h : n = n + 0) :
    a = Fin.append a Fin.elim0 ∘ Fin.cast h := by
  rw [Fin.append_elim0]
  rfl

/-- `bitsOnTrue` is strong monoidal, with the concatenation of bit strings. The image of the
braiding of the chains is a reindexing along $m + n = n + m$ that keeps every bit in place,
since the braiding of `Width` is the identity. -/
instance : bitsOnTrue.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Equiv.toIso
        { toFun := fun _ => Fin.elim0
          invFun := fun _ => PUnit.unit
          left_inv := fun _ => rfl
          right_inv := fun _ => funext fun i => Fin.elim0 i }
      μIso := fun X Y => Equiv.toIso (Fin.appendEquiv (width X) (width Y))
      μIso_hom_natural_left := fun f X' => by
        obtain rfl := eq_of_hom_width f
        rw [bitsOnTrue_map_eq_id, bitsOnTrue_map_eq_id, id_whiskerRight, Category.id_comp,
          Category.comp_id]
      μIso_hom_natural_right := fun X' f => by
        obtain rfl := eq_of_hom_width f
        rw [bitsOnTrue_map_eq_id, bitsOnTrue_map_eq_id, MonoidalCategory.whiskerLeft_id,
          Category.id_comp, Category.comp_id]
      associativity := fun X Y Z => by
        ext ⟨⟨a, b⟩, c⟩
        exact append_assoc_cast a b c _
      left_unitality := fun X => by
        ext ⟨u, a⟩
        exact elim0_append_cast a _
      right_unitality := fun X => by
        ext ⟨a, u⟩
        exact append_elim0_cast a _ }

/-- The image of every transfer under the separating functor: the bit string of all `true`
bits. -/
def allTrue : ∀ (_ : UID) (s t : Bool) (P Q : Width), tapedLink Bool Width s t P Q →
    (bitsOnTrue.obj (onChain (C := fun _ => Width) s P) ⟶
      bitsOnTrue.obj (onChain (C := fun _ => Width) t Q)) :=
  fun _ _ _ _ _ _ => TypeCat.ofHom fun _ _ => true

/-- The separating functor out of the two-chain taped category over `Width`, given by the
lift principle. -/
def separating : Taped Bool Width ⥤ Type := FreeTapedCategory.lift bitsOnTrue allTrue

/-- One wire. -/
def oneWire : Width := ⟨Multiplicative.ofAdd 1⟩

/-- One wire on each of the two chains. -/
def everyChainOneWire : Taped Bool Width := ⟨fun _ => oneWire⟩

/-- The relation of `BraidedTaped` is needed. In the taped category of
the paper over two chains, each holding the symmetric category
`Width`, the transfer of one wire from the chain `false` to the chain `true` does not commute
with the chainwise braiding. The functor `separating` sends the two sides to different
functions: on the input of all `false` bits, the first bit of the output is `true` on one
side and `false` on the other. -/
theorem taped_transfer_not_braidingNatural (α : UID) :
    (Taped.transfer (C := Width) α Bool.false_ne_true oneWire ▷ everyChainOneWire) ≫
        FreeTapedCategory.chainBraiding _ everyChainOneWire ≠
      FreeTapedCategory.chainBraiding _ everyChainOneWire ≫
        (everyChainOneWire ◁ Taped.transfer (C := Width) α Bool.false_ne_true oneWire) := by
  intro h
  have hbit := congrArg (fun f => (separating.map f) (fun _ => false) ⟨0, by decide⟩) h
  change true = false at hbit
  exact Bool.noConfusion hbit

/-- The free taped category over symmetric chains is not braided by the chainwise braiding:
the chainwise braiding is not natural in every morphism. -/
theorem free_taped_not_braided (α : UID) :
    ¬ ∀ (A B Z : Taped Bool Width) (f : A ⟶ B),
      (f ▷ Z) ≫ FreeTapedCategory.chainBraiding B Z =
        FreeTapedCategory.chainBraiding A Z ≫ (Z ◁ f) :=
  fun h => taped_transfer_not_braidingNatural α (h _ _ _ _)

end NotBraided

end LeanNCD
