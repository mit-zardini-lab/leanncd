/-
Written by Claude Fable 5.2 (coordinator), effort not exposed to the model, 2026-11-25.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Equiv.Defs

/-!
# UIDs

`UID` is the set of names that tape slots are drawn from, written `UID` in
*Models are Morphisms* (the paper, "These names will be drawn from a
set UID"). the diagram library's counterpart is `data_structure/Term.py`, where every named term carries
a `uid` with an integer `_id`, and `para/data_structure/Para.py`, where a `TapeSlot` is
such a term.
-/

namespace LeanNCD

/-- A name drawn from the paper's set `UID`. The integer is the diagram library's `uid._id`. -/
structure UID where
  id : Nat
  deriving DecidableEq, Repr, Hashable, Ord, Inhabited

namespace UID

/-- `UID` is in bijection with `Nat`, so a fresh name always exists. -/
def equivNat : UID ≃ Nat where
  toFun := UID.id
  invFun := UID.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- A name that differs from every name in the list. -/
def fresh (used : List UID) : UID :=
  ⟨(used.map UID.id).foldr max 0 + 1⟩

end UID

end LeanNCD
