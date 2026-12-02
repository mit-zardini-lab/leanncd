/-
Written by Claude Opus 5.5, effort default, 2026-11-29.
-/
import para.algebra.EndogenousLinear

namespace LeanNCD

open CategoryTheory MonoidalCategory CartesianMonoidalCategory ReverseDerivative

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [ReverseDerivativeCategory C]

example {X Y : C} (f : X ⟶ Y) : (Residual.standard f).M = X := rfl

example {X Y Z W : C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (((Residual.standard f).comp (Residual.standard g)).comp (Residual.standard h)).M =
      (X ⊗ Y) ⊗ Z := rfl

example {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    fibreReindex ((Residual.standard f).comp (Residual.standard g)).hold
      ((Residual.standard f).comp (Residual.standard g)).back = R (f ≫ g) :=
  ((Residual.standard f).comp (Residual.standard g)).glue

example {X Y : C} (f : X ⟶ Y) :
    fibreComp (fibrePar (R f) (R f)) (fibreSum X X) = fibreComp (fibreSum X Y) (R f) :=
  (endogenouslyLinear_R f).sum_natural

example {X Y : C} (f : X ⟶ Y) : LinearFibre.mk (E := X) Y ⟶ LinearFibre.mk X :=
  ⟨R f, endogenouslyLinear_R f⟩

end LeanNCD
