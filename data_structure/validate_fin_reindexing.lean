/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import data_structure.FinReindexing

/-!
# Checks of Fin as the category of reindexings

The checks build the swap of two positions, a stride-2 affine reindexing and a diagonal as
morphisms of Fin, an elementwise broadcasted operation whose reindexing is a Fin
reindexing, and the mixed-radix numbering of the elements of a product of two axes.
-/

set_option linter.hashCommand false

namespace LeanNCD

namespace ValidateFinReindexing

open CategoryTheory

def swapTwo : (⟨2⟩ : FinCat) ⟶ ⟨2⟩ := FinCat.ofFun (fun i => Fin.rev i)

#guard (List.finRange 2).map swapTwo = [1, 0]

example : swapTwo ≫ swapTwo = 𝟙 _ :=
  FinCat.hom_ext fun i => Fin.rev_rev i

def diagonal : (⟨3⟩ : FinCat) ⟶ ⟨1⟩ := FinCat.ofFun (fun _ => 0)

#guard (List.finRange 3).map diagonal = [0, 0, 0]

def strideTwo : AffineReindexing 3 6 :=
  ⟨2, 0, fun i => by have := i.isLt; constructor <;> omega⟩

#guard (List.finRange 3).map strideTwo.toFun = [0, 2, 4]

def shiftOne : AffineReindexing 6 7 :=
  ⟨1, 1, fun i => by have := i.isLt; constructor <;> omega⟩

#guard (List.finRange 3).map (strideTwo.comp shiftOne).toFun = [1, 3, 5]

example : affineToFin.map (C := AffineCat) (X := ⟨3⟩) (Y := ⟨7⟩)
    (strideTwo ≫ shiftOne : (⟨3⟩ : AffineCat) ⟶ ⟨7⟩) =
      affineToFin.map (C := AffineCat) (X := ⟨3⟩) (Y := ⟨6⟩) strideTwo ≫
        affineToFin.map (C := AffineCat) (X := ⟨6⟩) (Y := ⟨7⟩) shiftOne :=
  affineToFin.map_comp _ _

def reversal : AffineReindexing 4 4 :=
  ⟨-1, 3, fun i => by have := i.isLt; constructor <;> omega⟩

#guard (List.finRange 4).map reversal.toFun = [3, 2, 1, 0]

def queries : Axis := Axis.ofSize 1 3
def features : Axis := Axis.ofSize 2 5

def axisSize (a : Axis) : ℕ := a.localSize (fun _ => 0)

abbrev degree : Shape Axis axisSize := ⟨[queries]⟩

def featureWeave : Weave Datatype := ⟨.reals, [.tiled, .axis features]⟩

def exponential : Broadcasted String Datatype Axis (FinReindexing Axis axisSize) :=
  Broadcasted.elementwise "exp" degree featureWeave featureWeave

#guard exponential.degree = [queries]
#guard exponential.dom = [⟨.reals, [queries, features]⟩]
#guard exponential.cod = [⟨.reals, [queries, features]⟩]

example : exponential.WellFormed :=
  Broadcasted.wellFormed_elementwise _ _ _ _ rfl rfl

abbrev queriesByFeatures : Shape Axis axisSize := ⟨[queries, features]⟩

#guard (Shape.flatten.obj queriesByFeatures).n = 15

#guard ((queriesByFeatures.flattenEquiv.symm ⟨7, by decide⟩ ⟨0, by decide⟩ : ℕ),
  (queriesByFeatures.flattenEquiv.symm ⟨7, by decide⟩ ⟨1, by decide⟩ : ℕ)) = (1, 2)

example : Fintype.card degree.El = 3 := by
  rw [Shape.card_El]
  rfl

end ValidateFinReindexing

end LeanNCD
