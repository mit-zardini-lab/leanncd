/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.algebra.FinRearrangement
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Checks of the rearrangements as images of Fin maps

The checks evaluate the generating Fin maps, confirm which levels admit them, and build the
rearrangement structure of the category of types, which is cartesian. They also instantiate
the merge and the creation of a reverse chain and their naturality.
-/

set_option linter.hashCommand false

namespace LeanNCD

open CategoryTheory MonoidalCategory

#guard swapFinMap 0 = 1
#guard swapFinMap 1 = 0
#guard copyFinMap 0 = copyFinMap 1
#guard (List.finRange 2).map (fun i => swapFinMap (swapFinMap i)) = List.finRange 2

example : FinMapLevel.bijections.admits swapFinMap := swapFinMap_bijective
example : FinMapLevel.injections.admits deleteFinMap := deleteFinMap_injective
example : FinMapLevel.functions.admits copyFinMap := trivial
example : ¬ FinMapLevel.injections.admits copyFinMap := copyFinMap_not_injective
example : ¬ FinMapLevel.bijections.admits deleteFinMap := fun h =>
  deleteFinMap_not_surjective h.2

example : RearrangementStructure .functions (Type) := cartesianRearrangement (Type) .functions

example : RearrangementStructure .bijections (Type) :=
  RearrangementStructure.restrict (L := .functions)
    (fun φ _ => (trivial : FinMapLevel.functions.admits φ))
    (cartesianRearrangement (Type) .functions)

example (n : ℕ) (A : Fin n → Type) : rearrange (fun i => i) A = 𝟙 _ := rearrange_id A

example {k m n : ℕ} (φ : Fin m → Fin n) (ψ : Fin k → Fin m) (A : Fin n → Type) :
    rearrange (fun l => φ (ψ l)) A = rearrange φ A ≫ rearrange ψ (fun j => A (φ j)) :=
  rearrange_comp φ ψ A

example (A : Type) :
    rearrange copyFinMap (fun _ : Fin 1 => A) =
      (ρ_ A).hom ≫ CartesianMonoidalCategory.lift (𝟙 A) (𝟙 A) ≫ (A ◁ (ρ_ A).inv) :=
  rearrange_copy A

example (A B : Type) : symmetricSwap A B ≫ symmetricSwap B A = 𝟙 _ :=
  symmetricSwap_involutive A B

example {I : Type} (d : I → CovariantOrContravariant) (C : I → Type 1)
    [∀ i, Category.{0} (C i)] [∀ i, MonoidalCategory (C i)]
    (R : ∀ i, ChainRearrangement .functions (d i) (C i)) (A : Fin 1 → ∀ i, Directed (d i) (C i)) :
    chainwiseTensor A ⟶ chainwiseTensor (fun j => A (copyFinMap j)) :=
  chainwiseRearrange R copyFinMap trivial A

example {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    (R : ChainRearrangement .functions .contravariant C) {A B : C} (f : A ⟶ B) :
    reverseMerge R trivial A ≫ f = (f ⊗ₘ (f ⊗ₘ 𝟙 (𝟙_ C))) ≫ reverseMerge R trivial B :=
  reverseMerge_natural R trivial f

example {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    (R : ChainRearrangement .injections .contravariant C) {A B : C} (f : A ⟶ B) :
    reverseCreate R deleteFinMap_injective A ≫ f = reverseCreate R deleteFinMap_injective B :=
  reverseCreate_natural R _ f

end LeanNCD
