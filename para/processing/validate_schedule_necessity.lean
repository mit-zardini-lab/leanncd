/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.processing.ScheduleNecessity

/-!
# Checks of the necessity of the scheduling rule

The checks apply `exists_hom_forall_steps_not_schedulable` of
`para/processing/ScheduleNecessity.lean` to two equivalent chains of opposite directions,
and restate the results of `para/processing/Schedule.lean` on the four-chain example.
-/

namespace LeanNCD

open CategoryTheory CovariantOrContravariant DiscreteChains

/-- Two chains equivalent in the indiscrete preorder, one covariant and one contravariant. -/
def oppositeDirections : Bool → CovariantOrContravariant
  | true => covariant
  | false => contravariant

/-- Two equivalent chains of opposite directions break the scheduling rule. -/
theorem not_phasesShareDirection_opposite :
    ¬ @PhasesShareDirection Bool (indiscretePreorder Bool) oppositeDirections :=
  fun h => by cases h true false trivial trivial

example : ∃ (X Y : MultidirectionalTaped (@discreteData Bool (indiscretePreorder Bool)
    oppositeDirections)) (g : X ⟶ Y),
    ∀ ss : FreeDirectedTapedCategory.Steps X Y, ss.hom = g →
      ¬ Schedulable oppositeDirections (MultidirectionalTaped.stepTransfers _ 0 ss) :=
  @exists_hom_forall_steps_not_schedulable Bool (indiscretePreorder Bool) _ _
    not_phasesShareDirection_opposite

example : Multiplicative.toAdd oneWire.as = 1 := rfl

example : ∀ ts : List (StepTransfer FourChain), StepsUnique ts →
    Schedulable (fun _ => covariant) ts :=
  fun _ hts => schedulable_of_covariant (fun _ => rfl) hts

example : ¬ Schedulable FourChain.direction FourChain.transfers := FourChain.not_schedulable

#guard (oppositeDirections true == covariant) && (oppositeDirections false == contravariant)

#print axioms exists_hom_forall_steps_not_schedulable
#print axioms forall_hom_schedulable_iff
#print axioms schedulable_of_covariant

end LeanNCD
