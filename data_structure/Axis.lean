/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import data_structure.UID

/-!
# Axes

An axis is an indexing object of the stride category of *Weaves, Wires, and Morphisms*
(`deep_sections/3StrideBroadcasted_pure.tex`). the diagram library's counterpart is the class `Axis` of
`data_structure/StrideCategory.py`. An axis there is a `UTerm`, so it carries a UID, and
its field `_size` is a `Numeric`, which is a literal integer or a free symbol.
-/

namespace LeanNCD

/-- The size of an axis. the diagram library's `Numeric` (`data_structure/Numeric.py`) is a whole
algebra of expressions. This type keeps its two leaves: `integer` is the diagram library's `Integer`
and `free` is the diagram library's `FreeNumeric`, which is identified by its UID. -/
inductive Numeric where
  | integer (value : Int)
  | free (uid : UID)
  deriving DecidableEq, Repr, Inhabited

namespace Numeric

/-- The value of a size once each free symbol is given a value by `assignment`. -/
def evaluate (assignment : UID → Int) : Numeric → Int
  | integer value => value
  | free uid => assignment uid

end Numeric

/-- An axis of the stride category, the diagram library's `Axis` in `data_structure/StrideCategory.py`.
Two axes with the same size are distinct when their UIDs differ. -/
structure Axis where
  uid : UID
  size : Numeric
  deriving DecidableEq, Repr, Inhabited

namespace Axis

/-- An axis whose size is the literal `n`. -/
def ofSize (id : Nat) (n : Nat) : Axis := ⟨⟨id⟩, .integer n⟩

/-- An axis whose size is a free symbol, the diagram library's `Axis()` with its default
`FreeNumeric` size. -/
def symbolic (id : Nat) (sizeId : Nat) : Axis := ⟨⟨id⟩, .free ⟨sizeId⟩⟩

/-- The size of the axis as a natural number, once each free symbol has a value.
A negative value is read as zero. -/
def localSize (assignment : UID → Int) (a : Axis) : Nat :=
  (a.size.evaluate assignment).toNat

end Axis

/-- A product of axes, the diagram library's `ProdObject[Axis]`. The empty list is the monoidal unit. -/
abbrev AxisProduct := List Axis

end LeanNCD
