/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.processing.UNetTaped
import para.algebra.OpticNormalForm
import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-!
# Checks of the U-Net

The checks run a U-Net of two levels in the category of types, as stated by
`para/processing/UNet.lean` and `para/processing/UNetTaped.lean`. Each down path halves a
natural number and saves the pair of its level and its input as the skip connection. Each up
path appends its skip connection to a list, and the bottleneck starts the list. The output
lists the skip connections in the order they were read, so the skip connection saved last
comes first.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory MultidirectionalCategory UNet

/-- The down path of the level `i`, `n ↦ (n / 2, (i, n))`. -/
def halveDown (i : ℕ) : (ℕ : Type) ⟶ ℕ ⊗ (ℕ × ℕ) := TypeCat.ofHom fun n => (n / 2, (i, n))

/-- The up path of every level, `(s, z) ↦ z ++ [s]`. -/
def appendUp : ((ℕ × ℕ) ⊗ List (ℕ × ℕ) : Type) ⟶ List (ℕ × ℕ) :=
  TypeCat.ofHom fun p => p.2 ++ [p.1]

/-- The bottleneck, `n ↦ [(2, n)]`. -/
def listBottleneck : (ℕ : Type) ⟶ List (ℕ × ℕ) := TypeCat.ofHom fun n => [(2, n)]

/-- The two levels. -/
def twoLevels : Levels (C := Type) ⟨ℕ, List (ℕ × ℕ)⟩ ⟨ℕ, List (ℕ × ℕ)⟩ :=
  .cons (level (ℕ × ℕ) (halveDown 0) appendUp)
    (.cons (level (ℕ × ℕ) (halveDown 1) appendUp) (.nil _))

/-- The slots of the transfers, one to each depth. -/
def depthSlot (n : ℕ) : UID := ⟨n⟩

#guard run twoLevels listBottleneck 12 == [(2, 3), (1, 6), (0, 12)]

example : run twoLevels listBottleneck 12 = [(2, 3), (1, 6), (0, 12)] := rfl

example : glue (twoLevels.unet depthSlot listBottleneck) ((12 : ℕ), PUnit.unit) =
    (PUnit.unit, [(2, 3), (1, 6), (0, 12)]) := by
  rw [Levels.glue_unet]
  rfl

/-- The second component of the glue of the U-Net expression on the input `12`, computed
through the free construction, $\Phi$ and the evaluation of optics. -/
def gluedOutput : List (ℕ × ℕ) :=
  (glue (twoLevels.unet depthSlot listBottleneck) ((12 : ℕ), PUnit.unit)).2

#guard gluedOutput == [(2, 3), (1, 6), (0, 12)]

example : twoLevels.depth = 2 := rfl

example : (twoLevels.closedRep listBottleneck).residual =
    ((ℕ × ℕ) ⊗ ((ℕ × ℕ) ⊗ 𝟙_ Type)) ⊗ List (ℕ × ℕ) :=
  twoLevels.closedRep_residual listBottleneck

example : MultidirectionalTaped.stepTransfers (MultidirectionalData.twoChain Type) 0
    (twoLevels.unetSteps depthSlot listBottleneck) =
      [forwardToReverse 2, forwardToReverse 7, forwardToReverse 11] :=
  twoLevels.stepTransfers_unetSteps depthSlot listBottleneck 0

#guard transferPositions 2 0 == [2, 7, 11]

example : (twoLevels.unetSteps depthSlot listBottleneck).hom =
    twoLevels.unet depthSlot listBottleneck :=
  twoLevels.unetSteps_hom depthSlot listBottleneck

example : Schedulable TwoChain.direction
    (MultidirectionalTaped.stepTransfers (MultidirectionalData.twoChain Type) 0
      (twoLevels.unetSteps depthSlot listBottleneck)) :=
  (twoLevels.schedulable_unetSteps depthSlot listBottleneck).2

example : toOptic.map (bottleneckReverseExpression (C := Type) ⟨0⟩ listBottleneck) =
    toOptic.map (bottleneckExpression ⟨0⟩ listBottleneck) :=
  toOptic_bottleneckReverseExpression _ _

example (α : UID) : bottleneckExpression (C := Type) α (TypeCat.ofHom not) ≠
    bottleneckReverseExpression α (TypeCat.ofHom not) :=
  transfer_sliding_not_derivable α

end LeanNCD
