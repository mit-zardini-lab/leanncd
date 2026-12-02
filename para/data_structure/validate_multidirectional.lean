/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.processing.BackpropTaped
import para.processing.UNetTaped

/-!
# Checks of the multidirectional heterogeneous taped category

These checks exercise `para/data_structure/Contravariant.lean`,
`para/data_structure/MultidirectionalTaped.lean`, `para/algebra/OpticFunctor.lean`,
`para/processing/BackpropTaped.lean` and `para/processing/UNetTaped.lean`, in the manner of
the diagram library's `validate_*.py` files.
-/

set_option linter.hashCommand false

namespace LeanNCD

open CategoryTheory MonoidalCategory CartesianMonoidalCategory CovariantOrContravariant
  MultidirectionalCategory

#guard covariant.flip = contravariant
#guard TwoChain.direction .forward = covariant
#guard TwoChain.direction .reverse = contravariant
#guard decide (TwoChain.forward ≤ TwoChain.reverse)
#guard !decide (TwoChain.reverse ≤ TwoChain.forward)

variable {C : Type} [Category C] [CartesianMonoidalCategory C]

example : (MultidirectionalData.twoChain C).Ordered :=
  MultidirectionalData.twoChain_ordered C

example (P : C) :
    (MultidirectionalData.twoChain C).TransfersTo .forward .reverse :=
  ⟨P, Opposite.op P, by decide, trivial, rfl⟩

example : ¬ (MultidirectionalData.twoChain C).TransfersTo .reverse .forward :=
  fun h => TwoChain.not_reverse_le_forward
    ((MultidirectionalData.twoChain C).precedes_of_transfersTo h)

example (s : TwoChain) :
    ¬ Relation.TransGen (MultidirectionalData.twoChain C).TransfersTo s s :=
  (MultidirectionalData.twoChain C).not_transGen_self
    (fun a b hab hba => by cases a <;> cases b <;> first | rfl | exact absurd hba id |
      exact absurd hab id) s

example {X W Y Z U V : C} (f : X ⟶ Y) (g : Z ⟶ W) (f' : Y ⟶ U) (g' : V ⟶ Z) :
    base f g ≫ base f' g' = base (f ≫ f') (g' ≫ g) :=
  base_comp f g f' g'

example (α : UID) (P : C) : toLens.map (transfer α P) = Lens.transferLens P :=
  toLens_transfer α P

example {M M' : C} (h : M ⟶ M') :
    Lens.base h (𝟙 M') ≫ Lens.transferLens M' = Lens.base (𝟙 M) h ≫ Lens.transferLens M :=
  Lens.base_comp_transferLens h

variable [BraidedCategory C]

example (α : UID) (P : C) : toOptic.map (transfer α P) = Optic.transfer P :=
  toOptic_transfer α P

example [ReverseDerivative C] (α : UID) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toOptic.map (reverseDerivativeExpression α (f ≫ g)) =
      toOptic.map (reverseDerivativeExpression α f) ≫
        toOptic.map (reverseDerivativeExpression α g) :=
  (backpropTaped α).map_comp f g

end LeanNCD
