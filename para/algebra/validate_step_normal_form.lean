/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import para.algebra.StepNormalForm

/-!
# Checks of the step normal form

The checks of `para/algebra/StepNormalForm.lean`, in the manner of the diagram library's `validate_*.py`
files, on the two-chain category of the paper. Each `example`
reads a small expression as a sequence of steps, lists its transfers with their positions,
and checks that the transfers have a schedule.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory FreeDirectedTapedCategory Opposite

universe v u

/-- The transfer $\tau(P)$ of the two-chain category as a generator. -/
def twoChainTau (C : Type u) [Category.{v} C] [MonoidalCategory C] (α : UID) (P : C) :
    (MultidirectionalData.twoChain C).Transfer (MultidirectionalCategory.pair P P)
      (MultidirectionalCategory.pair (𝟙_ C) (𝟙_ C)) :=
  MultidirectionalData.Transfer.mk (S := MultidirectionalData.twoChain C) α .forward .reverse
    P (op P) ⟨by decide, trivial, rfl⟩

variable {C : Type} [Category C] [MonoidalCategory C]

example (α : UID) (P : C) :
    (Steps.ofExpression (Expression.transfer (twoChainTau C α P))).hom =
      MultidirectionalCategory.transfer α P :=
  Steps.hom_ofExpression _

example (α : UID) (P : C) :
    MultidirectionalTaped.stepTransfers (MultidirectionalData.twoChain C) 0
        (Steps.ofExpression (Expression.transfer (twoChainTau C α P))) =
      [⟨0, .forward, .reverse, by decide⟩] :=
  rfl

example (α β : UID) (P : C) :
    MultidirectionalTaped.stepTransfers (MultidirectionalData.twoChain C) 0
        (Steps.ofExpression ((Expression.transfer (twoChainTau C α P)).tensor
          (Expression.transfer (twoChainTau C β P)))) =
      [⟨0, .forward, .reverse, by decide⟩, ⟨1, .forward, .reverse, by decide⟩] :=
  rfl

example (α β : UID) (P : C) :
    (Steps.ofExpression ((Expression.transfer (twoChainTau C α P)).tensor
      (Expression.transfer (twoChainTau C β P)))).hom =
      MultidirectionalCategory.transfer α P ⊗ₘ MultidirectionalCategory.transfer β P :=
  Steps.hom_ofExpression _

example (α β : UID) (P : C) :
    Schedulable TwoChain.direction
      (MultidirectionalTaped.stepTransfers (MultidirectionalData.twoChain C) 0
        (Steps.ofExpression ((Expression.transfer (twoChainTau C α P)).tensor
          (Expression.transfer (twoChainTau C β P))))) :=
  MultidirectionalTaped.schedulable_stepTransfers _
    (MultidirectionalData.twoChain_ordered C) 0 _

example {X Y : MultidirectionalCategory C} (f : X ⟶ Y) :
    ∃ ss : Steps X Y, ss.hom = f ∧
      Schedulable TwoChain.direction
        (MultidirectionalTaped.stepTransfers (MultidirectionalData.twoChain C) 0 ss) :=
  let ⟨ss, h, _, hs⟩ := MultidirectionalTaped.exists_schedulable_steps _
    (MultidirectionalData.twoChain_ordered C) f
  ⟨ss, h, hs⟩

#guard (MultidirectionalTaped.stepTransfers (MultidirectionalData.twoChain (Type))
  0 (Steps.ofExpression ((Expression.base (𝟙 _)).comp
    ((Expression.transfer (twoChainTau (Type) ⟨0⟩ PUnit)).tensor
      (Expression.transfer (twoChainTau (Type) ⟨1⟩ PUnit)))))).map (·.step) == [1, 2]

end LeanNCD
