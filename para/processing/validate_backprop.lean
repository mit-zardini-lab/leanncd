/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.processing.Backprop
import para.processing.BackpropTaped
import para.processing.UNet
import Mathlib.Basic.Real.Basic
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Checks of backpropagation, optics and the U-Net

The checks state the results of `para/processing/Backprop.lean`,
`para/processing/BackpropTaped.lean` and `para/processing/UNet.lean` on examples. They also
work the ReLU example of the paragraph "Choosing the residual" of *Models are Morphisms*,
the paper, in the category of types.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

section Abstract

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [ReverseDerivative C]

example {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (backprop.map (f ≫ g)).revMap =
      lift (fst X Z) (lift (fst X Z ≫ f) (snd X Z) ≫ ReverseDerivative.R g) ≫
        ReverseDerivative.R f := by
  rw [backprop_map_revMap]
  exact ReverseDerivative.R_comp f g

example (X : C) : backprop.map (𝟙 X) = 𝟙 (backprop.obj X) := backprop.map_id X

variable [BraidedCategory C]

example {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    backpropOptic.map (f ≫ g) = backpropOptic.map f ≫ backpropOptic.map g :=
  backpropOptic.map_comp f g

example {X Y : C} (f : backpropOptic.obj X ⟶ backpropOptic.obj Y) :
    ∃ F : backprop.obj X ⟶ backprop.obj Y, Lens.toOptic.map F = f :=
  ⟨Optic.toLens f, Optic.toOptic_toLens f⟩

end Abstract

section ChainRule

open MultidirectionalCategory

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [ReverseDerivative C]

example (α : UID) {X Y : C} (f : X ⟶ Y) :
    reverseDerivativeExpression α f =
      normalExpression α X (lift f (𝟙 X)) (reverseDerivativeRight f) := rfl

example (α : UID) {X Y : C} (f : X ⟶ Y) :
    toLens.map (reverseDerivativeExpression α f) = Lens.mk' f (ReverseDerivative.R f) :=
  toLens_reverseDerivativeExpression α f

example (α α' α'' : UID) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toLens.map (reverseDerivativeExpression α'' (f ≫ g)) =
      toLens.map (reverseDerivativeExpression α f) ≫
        toLens.map (reverseDerivativeExpression α' g) := by
  rw [toLens_reverseDerivativeExpression_comp α α' α'' f g, Functor.map_comp]

example (α α' α'' : UID) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    reverseDerivativeExpression α'' (f ≫ g) ≠
      reverseDerivativeExpression α f ≫ reverseDerivativeExpression α' g :=
  reverseDerivativeExpression_comp_ne α α' α'' f g

example (α : UID) : backpropTapedLens (C := C) α = backprop := backpropTapedLens_eq α

variable [BraidedCategory C]

example (α α' α'' : UID) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toOptic.map (reverseDerivativeExpression α'' (f ≫ g)) =
      toOptic.map (reverseDerivativeExpression α f ≫ reverseDerivativeExpression α' g) :=
  toOptic_reverseDerivativeExpression_comp α α' α'' f g

example (α : UID) : backpropTaped (C := C) α = backpropOptic := backpropTaped_eq α

example (α : UID) {X Y : C} (f : X ⟶ Y) :
    toOptic.map (reverseDerivativeExpression α f) =
      Optic.mk' X (lift f (𝟙 X)) ((β_ X Y).hom ≫ reverseDerivativeRight f) :=
  toOptic_normalExpression α X _ _

end ChainRule

section ReLU

/-- `ReLU x = max x 0` on the reals. -/
noncomputable def relu : (ℝ : Type) ⟶ ℝ := TypeCat.ofHom fun x => max x 0

/-- The reverse map of `ReLU` with the input as residual, `(x, y) ↦ [x > 0] y`. -/
noncomputable def reluSharp : (ℝ ⊗ ℝ : Type) ⟶ ℝ :=
  TypeCat.ofHom fun p => if 0 < p.1 then p.2 else 0

/-- The mask `[x > 0]`, the one bit that the reverse map of `ReLU` reads. -/
noncomputable def reluMask : (ℝ : Type) ⟶ Bool := TypeCat.ofHom fun x => decide (0 < x)

/-- The reverse map of `ReLU` with the mask as residual, `(y, b) ↦ b y`. It reads the incoming
value and then the saved mask, which sits on the right. -/
noncomputable def maskedReverse : (ℝ ⊗ Bool : Type) ⟶ ℝ :=
  TypeCat.ofHom fun p => if p.2 then p.1 else 0

/-- The ReLU example of the paper: the reverse map factors through the mask. -/
noncomputable def reluResidual : ResidualChoice relu reluSharp where
  residual := Bool
  save := reluMask
  revMap := maskedReverse
  factor := by
    ext p
    change (if decide (0 < p.1) = true then p.2 else 0) = if 0 < p.1 then p.2 else 0
    simp

/-- Saving one bit in place of a real number gives the same optic as the lens of `ReLU`. -/
example : Optic.mk' Bool (lift relu reluMask) ((β_ Bool ℝ).hom ≫ maskedReverse) =
    Lens.toOptic.map (Lens.mk' relu reluSharp) :=
  reluResidual.toOptic_eq

end ReLU

section UNetChecks

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

example {A B D E : Optic C} (L₀ : Optic.Rep A B) (L₁ : Optic.Rep B D) (L₂ : Optic.Rep D E) :
    (UNet.Levels.cons L₀ (UNet.Levels.cons L₁ (UNet.Levels.cons L₂ (UNet.Levels.nil E)))).residual
      = L₀.residual ⊗ (L₁.residual ⊗ (L₂.residual ⊗ 𝟙_ C)) := rfl

example {A B D : Optic C} (L₀ : Optic.Rep A B) (L₁ : Optic.Rep B D) (b : D.fwd ⟶ D.rev) :
    UNet.run (UNet.Levels.cons L₀ (UNet.Levels.cons L₁ (UNet.Levels.nil D))) b =
      UNet.close L₀ (UNet.close L₁ b) := by
  rw [UNet.run_cons, UNet.run_cons, UNet.run_nil]

end UNetChecks

end LeanNCD
