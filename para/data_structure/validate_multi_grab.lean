import Mathlib.CategoryTheory.Monoidal.Types.Basic
import para.data_structure.MultiGrab

namespace LeanNCD

namespace ValidateMultiGrab

open CategoryTheory MonoidalCategory FreeMultiGrabCategory

abbrev typeChains : Fin 2 → Type 1 := fun _ => Type

abbrev idChains : ∀ i, typeChains i ⥤ Type := fun _ => 𝟭 Type

abbrev g1 : GrabSite (heterogeneousLink idChains) (0 : Fin 2) (ℕ : Type) := ⟨1, ℕ, rfl⟩

example : grabFamily [g1] = onChain (C := typeChains) 1 (ℕ : Type) := rfl

example : grabFamily ([] : List (GrabSite (heterogeneousLink idChains) (0 : Fin 2) (ℕ : Type))) =
    𝟙_ (∀ i, typeChains i) := rfl

example : grabFamily [g1, g1] 1 = ((ℕ : Type) ⊗ (ℕ : Type)) := rfl

example : grabFamily [g1, g1, g1] 0 = (𝟙_ Type ⊗ 𝟙_ Type ⊗ 𝟙_ Type) := rfl

example : (HeterogeneousTaped.toMultiGrab idChains).map (FreeTapedCategory.transfer ⟨0⟩ 0 1
      (ℕ : Type) (ℕ : Type) (show heterogeneousLink idChains 0 1 (ℕ : Type) (ℕ : Type) from rfl)) =
    multiGrab (link := heterogeneousLink idChains) ⟨0⟩ 0 (ℕ : Type) [g1] :=
  rfl

end ValidateMultiGrab

end LeanNCD
