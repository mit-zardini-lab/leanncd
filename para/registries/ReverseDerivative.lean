/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.Algebra.Group.Defs

/-!
# Reverse derivatives

A reverse derivative assigns to each morphism `f : X ⟶ Y` of a cartesian category a
morphism `R f : X ⊗ Y ⟶ X`, which reads the input of `f` and an incoming value at its
output and returns a value at its input. *Models are Morphisms*, the paper,
appendix "Optics, Lenses and Reverse Derivatives", writes it `R[f]` and cites the seven
axioms of Cockett et al., *Reverse Derivative Categories* (CSL 2020).

the diagram library's counterpart is `para/registries/derivative.py`, which supplies `R[f]` per operator
as a `Rule`, and the axioms are those of the the diagram library vault note
the project notes Category.md`, section "A reverse derivative category axiomatises R
on expressions".

The axioms are numbered as in Cockett et al. `ReverseDerivative` has as fields the two
axioms that make `f ↦ (f, R f)` a functor into lenses: RD.3 on the identity and RD.5, the
chain rule. `ReverseDerivativeCategory` adds as fields the left-additive structure, RD.1
(additivity of `R`), RD.2 (additivity of `R f` in its second argument), RD.3 on the
projections, and RD.4 (pairings and the terminal map). RD.6 and RD.7, which constrain the
second derivative, are not formalized, as `lean/the project notes records.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe v u

variable (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C]

/-- A reverse derivative on a cartesian category, with the axioms RD.3 on the identity and
RD.5, the chain rule `R[f ; g](x, z) = R[f](x, R[g](f x, z))`. The registry
`para/registries/derivative.py` of the diagram library supplies `R` on each operator, and the diagram library's
`para/processing/backprop.py` extends it to composites by the chain rule. -/
class ReverseDerivative where
  /-- The reverse derivative `R[f] : X ⊗ Y ⟶ X` of `f : X ⟶ Y`. -/
  R {X Y : C} (f : X ⟶ Y) : X ⊗ Y ⟶ X
  /-- RD.3 on the identity: `R[𝟙] = π₂`. -/
  R_id (X : C) : R (𝟙 X) = snd X X
  /-- RD.5, the chain rule. -/
  R_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    R (f ≫ g) = lift (fst X Z) (lift (fst X Z ≫ f) (snd X Z) ≫ R g) ≫ R f

namespace ReverseDerivative

variable {C}

/-- Every thin cartesian category carries a reverse derivative, since any two parallel
morphisms are equal there. The instance shows that the axioms of `ReverseDerivative` are
consistent, and says nothing about derivatives. -/
@[instance_reducible]
def ofThin [Quiver.IsThin C] : ReverseDerivative C where
  R {X Y} _ := fst X Y
  R_id _ := Subsingleton.elim _ _
  R_comp _ _ := Subsingleton.elim _ _

end ReverseDerivative

/-- A cartesian left-additive category, as Cockett et al. require of a reverse derivative
category. Each hom-set is a commutative monoid, precomposition preserves the addition, and
the projections are additive. -/
class LeftAdditive where
  homAddCommMonoid (X Y : C) : AddCommMonoid (X ⟶ Y)
  comp_add {X Y Z : C} (f : X ⟶ Y) (g h : Y ⟶ Z) :
    f ≫ (g + h) = f ≫ g + f ≫ h
  comp_zero {X Y Z : C} (f : X ⟶ Y) : f ≫ (0 : Y ⟶ Z) = 0
  add_fst {X Y Z : C} (g h : X ⟶ Y ⊗ Z) : (g + h) ≫ fst Y Z = g ≫ fst Y Z + h ≫ fst Y Z
  add_snd {X Y Z : C} (g h : X ⟶ Y ⊗ Z) : (g + h) ≫ snd Y Z = g ≫ snd Y Z + h ≫ snd Y Z
  zero_fst {X Y Z : C} : (0 : X ⟶ Y ⊗ Z) ≫ fst Y Z = 0
  zero_snd {X Y Z : C} : (0 : X ⟶ Y ⊗ Z) ≫ snd Y Z = 0

attribute [instance_reducible, instance] LeftAdditive.homAddCommMonoid

/-- A reverse derivative category in the sense of Cockett et al. without its last two axioms.
Its fields are the axioms RD.1 to RD.5. RD.6 and RD.7, which constrain the second
derivative, are not formalized. The the diagram library vault note the project notes Category.md`
lists the same axioms with RD.1 and RD.2 exchanged, and `para/` of the diagram library implements RD.2,
RD.3, RD.4 and RD.5 in the numbering of Cockett et al. -/
class ReverseDerivativeCategory extends ReverseDerivative C, LeftAdditive C where
  /-- RD.1: `R[f + g] = R[f] + R[g]` and `R[0] = 0`. -/
  R_add {X Y : C} (f g : X ⟶ Y) : R (f + g) = R f + R g
  R_zero {X Y : C} : R (0 : X ⟶ Y) = 0
  /-- RD.2: `R[f]` is additive in its second argument. -/
  R_additive_snd {T X Y : C} (f : X ⟶ Y) (a : T ⟶ X) (b c : T ⟶ Y) :
    lift a (b + c) ≫ R f = lift a b ≫ R f + lift a c ≫ R f
  R_zero_snd {T X Y : C} (f : X ⟶ Y) (a : T ⟶ X) : lift a 0 ≫ R f = 0
  /-- RD.3 on the projections: `R[π₀] = π₁ ; ι₀` and `R[π₁] = π₁ ; ι₁`. -/
  R_fst (X Y : C) : R (fst X Y) = snd (X ⊗ Y) X ≫ lift (𝟙 X) 0
  R_snd (X Y : C) : R (snd X Y) = snd (X ⊗ Y) Y ≫ lift 0 (𝟙 Y)
  /-- RD.4: `R[⟨f, g⟩] = (1 × π₀) ; R[f] + (1 × π₁) ; R[g]` and `R[!] = 0`. -/
  R_lift {X Y Z : C} (f : X ⟶ Y) (g : X ⟶ Z) :
    R (lift f g) = X ◁ fst Y Z ≫ R f + X ◁ snd Y Z ≫ R g
  R_toUnit (X : C) : R (toUnit X) = 0

end LeanNCD
