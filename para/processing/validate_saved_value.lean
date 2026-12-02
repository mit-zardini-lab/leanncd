/-
Written by Claude Opus 5.5, effort default, 2026-11-26.
-/
import para.processing.SavedValue
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Checks of the components that choose their saved value

The checks state the results of `para/processing/SavedValue.lean` on examples in the category
of types. The exp-like component is `n ↦ 2 ^ n` on the natural numbers, with the toy reverse map
`(n, dy) ↦ dy · 2 ^ n`, which reads the input only through the output. The linear-like
component is `n ↦ 3 n` on the integers, with the reverse map `(n, dy) ↦ 3 dy`, which does not
read the input. Each glue is computed on a sample input and equals the glue of the standard
component, which saves the input.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MultidirectionalCategory
  SavingComponent

/-- The exp-like map `n ↦ 2 ^ n`. -/
def powTwo : (ℕ : Type) ⟶ ℕ := TypeCat.ofHom fun n => 2 ^ n

/-- The toy reverse map of `powTwo` in the convention of a lens, `(n, dy) ↦ dy · 2 ^ n`. -/
def powTwoSharp : (ℕ ⊗ ℕ : Type) ⟶ ℕ := TypeCat.ofHom fun p => p.2 * 2 ^ p.1

/-- The backward map of the exp-like component, `(dy, y) ↦ dy · y`, which reads the saved
output. -/
def powTwoBack : (ℕ ⊗ ℕ : Type) ⟶ ℕ := TypeCat.ofHom fun p => p.1 * p.2

/-- The reverse map of `powTwo` reads the input only through the output. -/
theorem powTwoSharp_eq :
    powTwoSharp = CartesianMonoidalCategory.lift (snd ℕ ℕ) (fst ℕ ℕ ≫ powTwo) ≫ powTwoBack := rfl

/-- The linear map `n ↦ 3 n`. -/
def triple : (ℤ : Type) ⟶ ℤ := TypeCat.ofHom fun n => 3 * n

/-- The reverse map of `triple` in the convention of a lens, `(n, dy) ↦ 3 dy`. -/
def tripleSharp : (ℤ ⊗ ℤ : Type) ⟶ ℤ := TypeCat.ofHom fun p => 3 * p.2

/-- The transpose of `triple`, `dy ↦ 3 dy`. -/
def tripleBack : (ℤ : Type) ⟶ ℤ := TypeCat.ofHom fun n => 3 * n

/-- The reverse map of `triple` does not read the input. -/
theorem tripleSharp_eq : tripleSharp = snd ℤ ℤ ≫ tripleBack := rfl

/-- The glue of the exp-like component on `(n, dy)`, as a pair of natural numbers. -/
def powTwoGlue (n dy : ℕ) : ℕ × ℕ :=
  MultidirectionalCategory.glue ((ofOutput powTwo powTwoBack).expression ⟨0⟩) (n, dy)

/-- The glue of the standard component of `powTwo` on `(n, dy)`. -/
def powTwoStandardGlue (n dy : ℕ) : ℕ × ℕ :=
  MultidirectionalCategory.glue ((inputSaving powTwo powTwoSharp).expression ⟨0⟩) (n, dy)

/-- The glue of the linear-like component on `(n, dy)`, as a pair of integers. -/
def tripleGlue (n dy : ℤ) : ℤ × ℤ :=
  MultidirectionalCategory.glue ((ofNothing triple tripleBack).expression ⟨0⟩) (n, dy)

/-- The glue of the standard component of `triple` on `(n, dy)`. -/
def tripleStandardGlue (n dy : ℤ) : ℤ × ℤ :=
  MultidirectionalCategory.glue ((inputSaving triple tripleSharp).expression ⟨0⟩) (n, dy)

/-- The glue of the composite of two exp-like components on `(n, dy)`. -/
def powTwoTwiceGlue (n dy : ℕ) : ℕ × ℕ :=
  MultidirectionalCategory.glue
    (((ofOutput powTwo powTwoBack).comp (ofOutput powTwo powTwoBack)).expression ⟨0⟩) (n, dy)

#guard powTwoGlue 3 5 == (8, 40)

#guard powTwoStandardGlue 3 5 == (8, 40)

#guard tripleGlue 4 (-2) == (12, -6)

#guard tripleStandardGlue 4 (-2) == (12, -6)

#guard powTwoTwiceGlue 2 1 == (16, 64)

example : powTwoGlue 3 5 = (8, 40) := by
  rw [powTwoGlue, glue_expression]
  rfl

example : tripleGlue 4 (-2) = (12, -6) := by
  rw [tripleGlue, glue_expression]
  rfl

example (α α' : UID) :
    GlueCongruent toOptic ((ofOutput powTwo powTwoBack).expression α)
      ((inputSaving powTwo powTwoSharp).expression α') :=
  glueCongruent_ofOutput α α' powTwoBack powTwoSharp_eq

example (α α' : UID) :
    GlueCongruent toOptic ((ofNothing triple tripleBack).expression α)
      ((inputSaving triple tripleSharp).expression α') :=
  glueCongruent_ofNothing α α' tripleBack tripleSharp_eq

example (α α' : UID) :
    MultidirectionalCategory.glue ((ofOutput powTwo powTwoBack).expression α) =
      MultidirectionalCategory.glue ((inputSaving powTwo powTwoSharp).expression α') :=
  glue_eq_of_glueCongruent (glueCongruent_ofOutput α α' powTwoBack powTwoSharp_eq)

example : (ofNothing triple tripleBack).saved = 𝟙_ Type := rfl

example : (ofOutput powTwo powTwoBack).saved = ℕ := rfl

example (α α' α'' : UID) :
    GlueCongruent toOptic
      (((ofOutput powTwo powTwoBack).comp (ofOutput powTwo powTwoBack)).expression α)
      ((ofOutput powTwo powTwoBack).expression α' ≫ (ofOutput powTwo powTwoBack).expression α'') :=
  toOptic_expression_comp α α' α'' _ _

section Abstract

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] [BraidedCategory C]
  [ReverseDerivative C]

example (α : UID) {X Y : C} (f : X ⟶ Y) :
    (standard f).expression α = reverseDerivativeExpression α f := standard_expression α f

example (α α' : UID) {X Y : C} (f : X ⟶ Y) (r : Y ⊗ Y ⟶ X)
    (h : ReverseDerivative.R f = CartesianMonoidalCategory.lift (snd X Y) (fst X Y ≫ f) ≫ r) :
    GlueCongruent toOptic ((ofOutput f r).expression α) (reverseDerivativeExpression α' f) :=
  ofOutput_glueCongruent α α' r h

example (α α' : UID) {X Y : C} (f : X ⟶ Y) (r : Y ⟶ X)
    (h : ReverseDerivative.R f = snd X Y ≫ r) :
    GlueCongruent toOptic ((ofNothing f r).expression α) (reverseDerivativeExpression α' f) :=
  ofNothing_glueCongruent α α' r h

end Abstract

example (α α' : UID) :
    (ofOutput (C := Type) (TypeCat.ofHom not) (snd Bool Bool)).expression α ≠
      (inputSaving (TypeCat.ofHom not) (fst Bool Bool ≫ TypeCat.ofHom not)).expression α' :=
  ofOutput_expression_ne_inputSaving α α'

end LeanNCD
