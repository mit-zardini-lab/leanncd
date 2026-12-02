/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.algebra.OpticNormalForm

/-!
# Checks of the normal form of a multidirectional taped expression

The checks state the results of `para/algebra/OpticNormalForm.lean` on examples: the count
of transfers that separates the two sides of (A2) in the free construction, (A2) and (A3) in
the image of $\Phi$, the normal form of a base morphism, of a transfer and of a composite,
the normal form computed from an expression, and the failure of glue to preserve
composition.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MultidirectionalCategory
  FreeDirectedTapedCategory

section Counting

variable {C : Type*} [Category C] [MonoidalCategory C]

example (α α' : UID) (P P' : C) :
    transferCount.map (transfer α P ⊗ₘ transfer α' P') = (2 : ℕ) := rfl

example (α α' : UID) (P P' : C) : transferCount.map (transferMerge α α' P P') = (2 : ℕ) := rfl

example (α : UID) (P : C) :
    transferCount.map (transfer α P ≫ 𝟙 (obj (𝟙_ C) (𝟙_ C))) = (1 : ℕ) := rfl

example (α : UID) {X W : C} (M : C) (l : X ⟶ X ⊗ M) (r : W ⊗ M ⟶ W) :
    𝟙 (obj X W) ≠ normalExpression α M l r :=
  id_ne_normalExpression α M l r

example (α α' α'' : UID) (P P' : C) : transferMerge α α' P P' ≠ transfer α'' (P ⊗ P') :=
  transferMerge_ne_transfer α α' α'' P P'

end Counting

section Image

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]

example (α α' α'' : UID) (P P' : C) :
    toOptic.map (transferMerge α α' P P') = toOptic.map (transfer α'' (P ⊗ P')) :=
  toOptic_transferMerge α α' α'' P P'

example (α : UID) {M M' : C} (h : M ⟶ M') :
    toOptic.map (base h (𝟙 M') ≫ transfer α M') = toOptic.map (base (𝟙 M) h ≫ transfer α M) :=
  toOptic_transfer_sliding α h

example (α : UID) : toOptic.map (transfer α (𝟙_ C)) = 𝟙 (toOptic.obj (obj (𝟙_ C) (𝟙_ C))) :=
  toOptic_transfer_unit α

example {X W Y Z : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    (normalRep (baseExpression f g)).residual = 𝟙_ C := rfl

example (α : UID) (P : C) : (normalRep (transferExpression α P)).residual = P := rfl

example (α α' : UID) (P Q : C) (f : 𝟙_ C ⟶ Q) :
    (normalRep ((transferExpression α P).comp
      ((baseExpression f (toUnit Q)).comp (transferExpression α' Q)))).residual =
        P ⊗ (𝟙_ C ⊗ Q) := rfl

example (α : UID) (P : C) :
    toOptic.map (transfer α P) = (normalRep (transferExpression α P)).toHom :=
  toOptic_map_homOf (transferExpression α P)

example (α : UID) {X W Y Z : C} (e : Expression (obj X W) (obj Y Z)) :
    toOptic.map (homOf e) = toOptic.map (normalForm α e) :=
  toOptic_normalForm α e

example (α : UID) {X W Y Z : C} (F : obj X W ⟶ obj Y Z) :
    ∃ (M : C) (l : X ⟶ Y ⊗ M) (r : Z ⊗ M ⟶ W),
      toOptic.map F = toOptic.map (normalExpression α M l r) :=
  exists_normalExpression α F

example (α : UID) {X W Y Z : C} (M : C) (l : X ⟶ Y ⊗ M) (r : Z ⊗ M ⟶ W) :
    glue (normalExpression α M l r) =
      l ▷ Z ≫ (α_ Y M Z).hom ≫ Y ◁ ((β_ M Z).hom ≫ r) := by
  rw [glue, toOptic_normalExpression]
  rfl

end Image

section Types

example (α : UID) :
    base (C := Type) (TypeCat.ofHom not) (𝟙 Bool) ≫ transfer α Bool ≠
      base (𝟙 Bool) (TypeCat.ofHom not) ≫ transfer α Bool :=
  transfer_sliding_not_derivable α

example (α : UID) :
    toOptic.map (base (C := Type) (TypeCat.ofHom not) (𝟙 Bool) ≫ transfer α Bool) =
      toOptic.map (base (𝟙 Bool) (TypeCat.ofHom not) ≫ transfer α Bool) :=
  toOptic_transfer_sliding α _

example :
    glue (base (C := Type) (𝟙 Bool) (TypeCat.ofHom not) ≫
        base (𝟙 Bool) (TypeCat.ofHom fun _ : Bool => true)) ≠
      glue (base (C := Type) (𝟙 Bool) (TypeCat.ofHom not)) ≫
        glue (base (C := Type) (𝟙 Bool) (TypeCat.ofHom fun _ : Bool => true)) :=
  glue_comp_ne_comp_glue

example :
    toOptic.map (base (C := Type) (𝟙 Bool) (TypeCat.ofHom not) ≫
        base (𝟙 Bool) (TypeCat.ofHom fun _ : Bool => true)) =
      toOptic.map (base (C := Type) (𝟙 Bool) (TypeCat.ofHom not)) ≫
        toOptic.map (base (C := Type) (𝟙 Bool) (TypeCat.ofHom fun _ : Bool => true)) :=
  toOptic.map_comp _ _

end Types

end LeanNCD
