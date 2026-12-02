/-
Written by Claude Opus 5.5, effort default, 2026-11-29.
-/
import para.algebra.UnifiedBroadcast

namespace LeanNCD

open CategoryTheory MonoidalCategory ComonObj

section CopyDiscard

variable {C : Type*} [Category C] [MonoidalCategory C] [CopyDiscardCategory C]

example (X : C) : copyN X 0 = ε[X] := rfl

example (X : C) : copyN X 1 = Δ[X] ≫ ε[X] ▷ X := rfl

example (X : C) : copyN X 1 = (λ_ X).inv := by
  change Δ[X] ≫ ε[X] ▷ X = _
  simp

example {Θ : C} (w : 𝟙_ C ⟶ Θ) [Deterministic w] :
    (liftUnitIso 3).hom ≫ lift 3 w = w ≫ copyN Θ 3 :=
  liftState_eq_copy w 3

end CopyDiscard

section Markov

variable {C : Type*} [Category C] [MonoidalCategory C] [MarkovCategory C]

example {Θ : C} (w : 𝟙_ C ⟶ Θ) [Deterministic w] :
    (λ_ (𝟙_ C)).inv ≫ (w ⊗ₘ w) = w ≫ Δ[Θ] :=
  (liftState_two_iff w).2 inferInstance

example {Θ : C} (w : 𝟙_ C ⟶ Θ) (h : ¬ Deterministic w) :
    (λ_ (𝟙_ C)).inv ≫ (w ⊗ₘ w) ≠ w ≫ Δ[Θ] :=
  fun e => h ((liftState_two_iff w).1 e)

end Markov

section Backprop

open CartesianMonoidalCategory ReverseDerivative

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [ReverseDerivativeCategory C]

example (X : C) : sumN X 1 = fst _ X ≫ 0 + snd _ X := rfl

example (X : C) : R (copyLift X 2) = snd X _ ≫ sumN X 2 := R_copyLift X 2

example (X : C) : R (CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X)) = fibreSum X X :=
  R_copy_eq_fibreSum X

end Backprop

end LeanNCD
