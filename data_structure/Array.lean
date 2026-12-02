/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import data_structure.Axis

/-!
# Arrays

An array $[X; A]$ of *Weaves, Wires, and Morphisms* is a base object $X$ lifted over a
product of axes $A$ (`deep_sections/3StrideBroadcasted_pure.tex`). the diagram library's counterpart is
`Array` in `data_structure/BroadcastedCategory.py`, which holds a `datatype` and a
`_shape`.

Inside the namespace `LeanNCD` the name `Array` means this structure. Lean's own array type is
written `_root_.Array` there.
-/

namespace LeanNCD

/-- The array $[X; A]$ of WWM, the diagram library's `Array[B, A]`: a datatype `B` and a product of
axes. -/
structure Array (B : Type) (A : Type := Axis) where
  datatype : B
  shape : List A
  deriving DecidableEq, Repr

end LeanNCD
