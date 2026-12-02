import Mathlib.CategoryTheory.CopyDiscardCategory.Cartesian
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import para.algebra.MultiGrabGlue

namespace LeanNCD

namespace ValidateMultiGrabGlue

open CategoryTheory MonoidalCategory FreeMultiGrabCategory

attribute [local instance] CartesianCopyDiscard.ofCartesianMonoidalCategory

abbrev typeChains : Fin 2 → Type 1 := fun _ => Type

abbrev idChains : ∀ i, typeChains i ⥤ Type := fun _ => 𝟭 Type

abbrev glueTwo : MultiGrabTaped idChains ⥤ Type :=
  glueMultiGrabHeterogeneous idChains 0 [1] (by decide) (by decide)

abbrev g1 : GrabSite (heterogeneousLink idChains) (0 : Fin 2) (ℕ : Type) := ⟨1, ℕ, rfl⟩

abbrev g0 : GrabSite (heterogeneousLink idChains) (0 : Fin 2) (ℕ : Type) := ⟨0, ℕ, rfl⟩

example : (glueTwo.map (multiGrab ⟨0⟩ 0 (ℕ : Type) [g1, g1]))
    ((3 : ℕ), PUnit.unit) = ((PUnit.unit, PUnit.unit), ((3 : ℕ), (3 : ℕ))) := rfl

example : (glueTwo.map (multiGrab ⟨0⟩ 0 (ℕ : Type) []))
    ((3 : ℕ), PUnit.unit) = (PUnit.unit, PUnit.unit) := rfl

example : (glueTwo.map (multiGrab ⟨0⟩ 0 (ℕ : Type) [g0, g1]))
    ((3 : ℕ), PUnit.unit) = (((3 : ℕ), PUnit.unit), (PUnit.unit, (3 : ℕ))) := rfl

example : (glueTwo.map (multiGrab ⟨0⟩ 0 (ℕ : Type) [g1, g1, g1]))
    ((3 : ℕ), PUnit.unit) =
      ((PUnit.unit, PUnit.unit, PUnit.unit), ((3 : ℕ), (3 : ℕ), (3 : ℕ))) := rfl

example : (glueHeterogeneous idChains 0 [1] (by decide) (by decide)).map
    (FreeTapedCategory.transfer ⟨0⟩ 0 1 (ℕ : Type) (ℕ : Type)
      (show heterogeneousLink idChains 0 1 (ℕ : Type) (ℕ : Type) from rfl)) ((3 : ℕ), PUnit.unit) =
      (PUnit.unit, (3 : ℕ)) := rfl

example : (glueTwo.map ((HeterogeneousTaped.toMultiGrab idChains).map
    (FreeTapedCategory.transfer ⟨0⟩ 0 1 (ℕ : Type) (ℕ : Type)
      (show heterogeneousLink idChains 0 1 (ℕ : Type) (ℕ : Type) from rfl)))) ((3 : ℕ), PUnit.unit) =
      (PUnit.unit, (3 : ℕ)) := rfl

example : HeterogeneousTaped.toMultiGrab idChains ⋙ glueTwo =
    glueHeterogeneous idChains 0 [1] (by decide) (by decide) :=
  toMultiGrab_comp_glue idChains 0 [1] _ _

#guard
  let r : ℕ × ℕ := ((glueTwo.map (multiGrab ⟨0⟩ 0 (ℕ : Type) [g1, g1])) ((3 : ℕ), PUnit.unit)).2
  r == ((3 : ℕ), (3 : ℕ))

abbrev grabOne : (⟨onChain (0 : Fin 2) (ℕ : Type)⟩ : MultiGrabTaped idChains) ⟶
    ⟨onChain (1 : Fin 2) (ℕ : Type)⟩ :=
  multiGrab (link := heterogeneousLink idChains) ⟨0⟩ (0 : Fin 2) (ℕ : Type) [⟨1, ℕ, rfl⟩]

example : GlueCongruent glueTwo (multiGrab ⟨0⟩ 0 (ℕ : Type) [g1, g1])
    (grabOne ≫ chainCopy idChains (t := 1) (ℕ : Type)) :=
  multiGrab_two_glueCongruent_grab_chainCopy (Q := (ℕ : Type)) idChains 0 [1] _ _ ⟨0⟩ (0 : Fin 2)
    (1 : Fin 2) (ℕ : Type) rfl rfl

example : GlueCopy idChains 0 [1] (by decide) (by decide) (t := 1) (ℕ : Type)
    (chainCopy idChains (t := 1) (ℕ : Type)) :=
  glueMultiGrab_map_chainCopy idChains 0 [1] _ _ (ℕ : Type) rfl

example : (glueTwo.map (chainCopy idChains (t := 1) (ℕ : Type))) (PUnit.unit, (3 : ℕ)) =
    ((PUnit.unit, PUnit.unit), ((3 : ℕ), (3 : ℕ))) := rfl

example : (glueTwo.map (multiGrab ⟨0⟩ (0 : Fin 2) (ℕ : Type) [g1] ≫
      chainCopy idChains (t := 1) (ℕ : Type)))
    ((3 : ℕ), PUnit.unit) = ((PUnit.unit, PUnit.unit), ((3 : ℕ), (3 : ℕ))) := rfl

example {I : Type} [DecidableEq I] {C : I → Type 1} [∀ i, Category.{0} (C i)]
    [∀ i, MonoidalCategory (C i)] (F : ∀ i, C i ⥤ Type) [∀ i, (F i).Monoidal] (i : I)
    (l : List I) (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l) (t : I) (Q : C t) (β : UID) :
    (glueMultiGrabHeterogeneous F i l hnd hall).map
        (multiGrab β t Q [⟨t, Q, (rfl : heterogeneousLink F t t Q Q)⟩, ⟨t, Q, rfl⟩]) =
      (chainProductChainIso F i l t Q (hall t) hnd).hom ≫ ComonObj.comul ≫
        ((chainProductChainIso F i l t Q (hall t) hnd).inv ⊗ₘ
          (chainProductChainIso F i l t Q (hall t) hnd).inv) ≫
        Functor.LaxMonoidal.μ (chainProduct F i l) _ _ := by
  rw [glueMultiGrab_map_multiGrab]
  simp [grabWire, grabWireOne]
  rfl

end ValidateMultiGrabGlue

end LeanNCD
