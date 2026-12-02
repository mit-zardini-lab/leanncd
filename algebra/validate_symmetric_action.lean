/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import algebra.SymmetricActionLift
import para.algebra.SymmetricActionRearrangement
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Checks of the action of bijections on ordered products and lifts

The checks evaluate the bijections that the construction uses on small cases, and state the
four conjectures that the construction proves for the category of types, which is cartesian
and so symmetric and semicartesian. In the category of types the action of the exchange of
two positions swaps the entries of a pair, and the action of a thinning deletes entries. The
axiom checks confirm that no proof uses `sorryAx`.
-/

set_option linter.hashCommand false

namespace LeanNCD

namespace ValidateSymmetricAction

open CategoryTheory MonoidalCategory

#guard swapFront 1 0 = 1
#guard swapFront 1 1 = 0
#guard swapFront 1 2 = 2
#guard revConj (swapLastTwo 1) 0 = 1
#guard revConj (swapLastTwo 1) 2 = 2
#guard equivExtendZero (Equiv.swap (0 : Fin 2) 1) 0 = 0
#guard equivExtendZero (Equiv.swap (0 : Fin 2) 1) 1 = 2
#guard equivRemove (Equiv.swap (0 : Fin 3) 2) 0 0 = 1
#guard equivRemove (Equiv.swap (0 : Fin 3) 2) 0 1 = 0

example : SymmetricReindexingConjecture (Type) := symmetricReindexing

example : SymmetricHasBijectionRearrangements.{0, 1} := symmetricHasBijectionRearrangements

example (a b : ℕ) :
    (liftPerm (C := Type) 2 (swapLastTwo 0)).app ℕ ((PUnit.unit, a), b) =
      ((PUnit.unit, b), a) := by
  rw [liftPerm_swapLastTwo]
  rfl

example (n : ℕ) (σ : Equiv.Perm (Fin n)) {X Y : Type} (f : X ⟶ Y) :
    lift n f ≫ (liftPerm n σ).app Y = (liftPerm n σ).app X ≫ lift n f :=
  lift_liftPerm n σ f

example {D : Type} [Category D] [MonoidalCategory D] [SymmetricCategory D] (A B : D) :
    (symmetricBijectionRearrangement D).map swapFinMap swapFinMap_bijective ![A, B] =
      (A ◁ (ρ_ B).hom) ≫ (β_ A B).hom ≫ (B ◁ (ρ_ A).inv) :=
  symmetricBijectionRearrangement_swap D A B

example : InjectiveReindexingConjecture (Type) := injectiveReindexing Type

example : NaturalDeletionHasInjectionRearrangements.{0, 1} :=
  naturalDeletionHasInjectionRearrangements

example (C : Type) [Category C] [CartesianMonoidalCategory C] [SymmetricCategory C] :
    InjectiveReindexingStrong C := injectiveReindexingStrong C

example (a b c : ℕ) :
    (liftInj (C := Type) ⟨(Thinning.skip (Thinning.keep (Thinning.keep Thinning.nil))).toFun,
      Thinning.toFun_injective _⟩).app ℕ (((PUnit.unit, a), b), c) = ((PUnit.unit, a), b) := by
  rw [liftInj_thinning]
  rfl

/-- info: 'LeanNCD.symmetricReindexing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms symmetricReindexing

/-- info: 'LeanNCD.symmetricHasBijectionRearrangements' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms symmetricHasBijectionRearrangements

/-- info: 'LeanNCD.injectiveReindexing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms injectiveReindexing

/-- info: 'LeanNCD.naturalDeletionHasInjectionRearrangements' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms naturalDeletionHasInjectionRearrangements

end ValidateSymmetricAction

end LeanNCD
