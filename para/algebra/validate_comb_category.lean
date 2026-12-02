/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import para.algebra.CombCategory

/-!
# Checks of the category of combs over a cartesian category

The checks state the results of `para/algebra/CombCategory.lean` on examples: combs are
causal families, the composite of combs is the composite of causal families, the statement
`ThreePhaseGlueFactorsThroughCombs` and its form with products hold over `Type`, and a
three-phase causal map over `Type`, a training step, is evaluated on numbers.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory CartesianMonoidalCategory CovariantOrContravariant

universe v u

section General

variable {T : Type u} [Category.{v} T] [CartesianMonoidalCategory T]

example {M : T} {ps : List (T × T)} (c : Causal M ps) :
    CombHom.causalEquiv M ps ((CombHom.causalEquiv M ps).symm c) = c :=
  Equiv.apply_symm_apply _ _

example {M : T} {ps : List (T × T)} (c : CombFrom T M ps) :
    (CombFrom.ofCausal c.toCausal).toHom = c.toHom :=
  CombFrom.ofCausal_toCausal c

variable [BraidedCategory T]

example (qs : PhaseObjects T) (F : CombHom T (𝟙_ T) qs.first) (G : CombHom T (𝟙_ T) qs.second) :
    CombHom.causalEquiv _ _ (CombHom.comp qs F G) =
      (Causal.comp qs (CombHom.causalEquiv _ _ F) (CombHom.causalEquiv _ _ G)).precomp
        (λ_ (𝟙_ T)).inv :=
  CombHom.causalEquiv_comp qs F G

end General

section Conjecture

example : ThreePhaseGlueFactorsThroughCombs (Type) := threePhaseGlueFactorsThroughCombs (Type)

example : ThreePhaseGlueFactorsThroughCombsMonoidal (Type) :=
  threePhaseGlueFactorsThroughCombsMonoidal (Type)

end Conjecture

section InType

/-- The object of the category of three-phase causal maps over `Type` with `ℕ` on every
chain. -/
abbrev natObj : ThreePhaseCausal (Type) := ⟨ℕ, ℕ, ℕ⟩

/-- A three-phase causal map over `Type`. The forward phase adds one to the input `x`. The
reverse phase adds the input `x` to the incoming gradient `g`. The update phase subtracts
the gradient from the parameter `w`. -/
def trainingMap : natObj ⟶ natObj where
  forward := TypeCat.ofHom (fun x : ℕ => x + 1)
  reverse := TypeCat.ofHom (fun p : ℕ × ℕ => p.1 + p.2)
  update := TypeCat.ofHom (fun p : (ℕ × ℕ) × ℕ => p.2 - (p.1.1 + p.1.2))

example : (CombFrom.ofCausal trainingMap.toCausal).ev (PUnit.unit, (2, (5, (10, PUnit.unit)))) =
    ((3, (7, (3, PUnit.unit))) : ℕ × ℕ × ℕ × PUnit) := rfl

example : (CombFrom.ofCausal (trainingMap ≫ trainingMap).toCausal).ev
    (PUnit.unit, (2, (5, (20, PUnit.unit)))) =
    ((4, (10, (2, PUnit.unit))) : ℕ × ℕ × ℕ × PUnit) := rfl

#guard ((CombFrom.ofCausal (trainingMap ≫ trainingMap).toCausal).ev
    (PUnit.unit, (2, (5, (20, PUnit.unit))))).2.2.1 == 2

end InType

end LeanNCD
