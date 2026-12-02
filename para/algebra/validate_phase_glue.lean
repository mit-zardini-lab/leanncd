/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import para.algebra.PhaseGlue

/-!
# Checks of gluing across phases

The checks state the results of `para/algebra/PhaseGlue.lean` on examples: a 1-comb is a
morphism, a 2-comb is an optic, the composite of combs on one covariant phase and on one
contravariant phase, a 2-comb over `Type` evaluated on numbers, and the order of the phases
of the three-phase category.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory CovariantOrContravariant CombFrom

universe v u

section General

variable {T : Type u} [Category.{v} T] [MonoidalCategory T]

example {X Y : T} (g : X ⟶ Y) : CombHom.oneEquiv X Y (ofHom g).toHom = g :=
  (CombHom.oneEquiv X Y).right_inv g

example {X Y : T} (g : X ⟶ Y) :
    (ofHom g).toHom.ev = (λ_ _).hom ≫ (ρ_ X).hom ≫ g ≫ (ρ_ Y).inv :=
  ev_ofHom g

variable [BraidedCategory T]

example {X Y Z W : T} (f : (⟨X, W⟩ : Optic T) ⟶ ⟨Y, Z⟩) :
    CombHom.opticEquiv X Y Z W ((CombHom.opticEquiv X Y Z W).symm f) = f :=
  Equiv.apply_symm_apply _ _

example {X Y Z : T} (g : X ⟶ Y) (g' : Y ⟶ Z) :
    (CombRep.comp [(covariant, X, Y, Z)] (ofHom g) (ofHom g')).toOneHom = g ≫ g' :=
  CombRep.comp_ofHom g g'

end General

section InType

/-- The 1-comb over `Type` of a function on `ℕ`. -/
abbrev natComb (f : ℕ → ℕ) : CombRep (Type) [((ℕ : Type), (ℕ : Type))] :=
  ofHom (TypeCat.ofHom f)

example : (natComb (· + 1)).ev (PUnit.unit, (3, PUnit.unit)) =
    ((4, PUnit.unit) : ℕ × PUnit) := rfl

example :
    (CombRep.comp [(covariant, (ℕ : Type), (ℕ : Type), (ℕ : Type))] (natComb (· + 1))
      (natComb (2 * ·))).ev (PUnit.unit, (3, PUnit.unit)) =
      ((8, PUnit.unit) : ℕ × PUnit) := rfl

example :
    (CombRep.comp [(contravariant, (ℕ : Type), (ℕ : Type), (ℕ : Type))] (natComb (· + 1))
      (natComb (2 * ·))).ev (PUnit.unit, (3, PUnit.unit)) =
      ((7, PUnit.unit) : ℕ × PUnit) := rfl

/-- A 2-comb over `Type`: the forward phase adds one and saves its input, and the reverse
phase multiplies the incoming value by the saved input. -/
def productComb : CombRep (Type) [((ℕ : Type), (ℕ : Type)), ((ℕ : Type), (ℕ : Type))] :=
  ofOpticRep (T := Type) ⟨ℕ, TypeCat.ofHom (fun n => (n + 1, n)),
    TypeCat.ofHom (fun p => p.1 * p.2)⟩

example : productComb.ev (PUnit.unit, (3, (5, PUnit.unit))) =
    ((4, (15, PUnit.unit)) : ℕ × (ℕ × PUnit)) := rfl

#guard ([(covariant, (), (), ()), (contravariant, (), (), ())] :
  List (CovariantOrContravariant × Unit × Unit × Unit)).length == 2

end InType

example : phase ThreePhase.forward < phase ThreePhase.update :=
  ThreePhase.phase_forward_lt_reverse.trans ThreePhase.phase_reverse_lt_update

end LeanNCD
