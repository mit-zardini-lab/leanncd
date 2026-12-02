/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.WithBot

/-!
# The universal unit

the diagram library's vault note the project notes Universal Unit.md` reads the real datatype as
a union: a position holds either a value or the universal unit `𝟙`, the value a position
holds when it holds nothing. Two laws define the unit. A fold over an axis ignores the unit,
and a pointwise operation preserves it. The universal unit, the sparse axis, the selection
and the consumers of `advanced_axis_dynamics/` are models chosen after the diagram library's vault notes
*The Universal Unit* and *Sparse Axes*, and the paper has no definition of any of them.
Nothing in the diagram library's code represents the unit yet.

`WithUnit α` adjoins the unit to a carrier `α` as `Option α`, with `none` for the unit.
`WithUnit.pointwise` extends a unary map so that it fixes the unit. `WithUnit.pointwise₂`
extends a binary map so that the unit on either side gives the unit, which is the law a
mixture uses when it multiplies a gate by a hidden value. `FoldOperation.fold` extends a fold
so that the unit is ignored, and `FoldOperation.fold_ignores_unit` holds by that definition.
`WithUnit.fill` reads the unit as a chosen element of the carrier, which is what a kernel
does when it writes `0` or `-∞` into an empty position. `FoldOperation.fold_eq_fill` shows
that reading the unit as the fold's own unit computes the same fold, and
`contraction_reads_unit_as_zero` shows that a contraction reads the unit as `0`.
-/

namespace LeanNCD

/-- A carrier with the universal unit adjoined, after the diagram library's note *The Universal Unit*.
`none` is the unit and `some a` is a position that holds `a`. -/
abbrev WithUnit (α : Type*) := Option α

namespace WithUnit

variable {α β γ : Type*}

/-- The universal unit `𝟙`, the value a position holds when it holds nothing. -/
def unit : WithUnit α := none

/-- A position that holds the value `a`. -/
def value (a : α) : WithUnit α := some a

/-- The extension of a unary map to `WithUnit`, which fixes the unit. This is the second law
of the diagram library's note, a pointwise operation preserves the unit, for unary maps. `pointwise₂`
states it for binary maps. -/
def pointwise (f : α → β) : WithUnit α → WithUnit β := Option.map f

/-- The value a fill writes into an empty position. A kernel chooses the fill per operator,
as the table of the diagram library's note lists. -/
def fill (e : α) : WithUnit α → α := fun x => x.getD e

/-- The extension of a binary map to `WithUnit`. The result is the unit when either operand
is the unit, and otherwise the map of the two values. A mixture of experts multiplies a gate
by a hidden value in this way. -/
def pointwise₂ (f : α → β → γ) : WithUnit α → WithUnit β → WithUnit γ
  | some a, some b => some (f a b)
  | _, _ => none

/-- A unary pointwise map sends the unit to the unit. -/
@[simp] theorem pointwise_unit (f : α → β) : pointwise f unit = unit := rfl

/-- A unary pointwise map acts on a value by the map. -/
@[simp] theorem pointwise_value (f : α → β) (a : α) : pointwise f (value a) = value (f a) := rfl

/-- A binary pointwise map gives the unit when its left operand is the unit. -/
@[simp] theorem pointwise₂_unit_left (f : α → β → γ) (y : WithUnit β) :
    pointwise₂ f unit y = unit := rfl

/-- A binary pointwise map gives the unit when its right operand is the unit. -/
@[simp] theorem pointwise₂_unit_right (f : α → β → γ) (x : WithUnit α) :
    pointwise₂ f x unit = unit := by
  cases x <;> rfl

/-- A binary pointwise map acts on two values by the map. -/
@[simp] theorem pointwise₂_value (f : α → β → γ) (a : α) (b : β) :
    pointwise₂ f (value a) (value b) = value (f a b) := rfl

/-- Unary pointwise maps compose as their maps do. -/
theorem pointwise_comp (f : α → β) (g : β → γ) (x : WithUnit α) :
    pointwise g (pointwise f x) = pointwise (g ∘ f) x := by
  cases x <;> rfl

/-- A fill writes its chosen element into an empty position. -/
@[simp] theorem fill_unit (e : α) : fill e unit = e := rfl

/-- A fill leaves a position that holds a value unchanged. -/
@[simp] theorem fill_value (e a : α) : fill e (value a) = a := rfl

end WithUnit

/-- An operation folded along an axis, with a left unit. The universal unit stands for
`unit` when this operation reads it. the diagram library states the unit of each terminal operation in
`nm.Associative.unit` of `data_structure/Numeric.py` and in the accumulator registry
`algebra/registries/accumulator.py`. -/
structure FoldOperation (α : Type*) where
  op : α → α → α
  unit : α
  unit_op : ∀ a, op unit a = a

namespace FoldOperation

variable {α : Type*} (F : FoldOperation α)

/-- The fold of a list of positions, which skips every position that holds the universal
unit. This is the first law of the diagram library's note. -/
def fold (l : List (WithUnit α)) : α := (l.filterMap id).foldr F.op F.unit

/-- The first law: feeding the universal unit at a position is the same as feeding nothing
at that position, wherever the position sits. It holds by the definition of `fold`, which
discards every unit before it folds. -/
theorem fold_ignores_unit (l₁ l₂ : List (WithUnit α)) :
    F.fold (l₁ ++ WithUnit.unit :: l₂) = F.fold (l₁ ++ l₂) := by
  simp [fold, List.filterMap_append, WithUnit.unit]

/-- Reading the universal unit as the operation's own unit computes the same fold. A fill
chosen this way is the correct one for this operation. -/
theorem fold_eq_fill (l : List (WithUnit α)) :
    F.fold l = (l.map (WithUnit.fill F.unit)).foldr F.op F.unit := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases x with
    | none => exact ih.trans (F.unit_op _).symm
    | some a => exact congrArg (F.op a) ih

/-- A sum, which reads the universal unit as `0`. -/
def sum (α : Type*) [AddMonoid α] : FoldOperation α where
  op := (· + ·)
  unit := 0
  unit_op := zero_add

/-- A fold by `max`, which reads the universal unit as `⊥`, the `-∞` of the diagram library's table. No
theorem is stated for it beyond `fold_eq_fill`, which holds for every fold operation. -/
def max (α : Type*) [LinearOrder α] : FoldOperation (WithBot α) where
  op := Max.max
  unit := ⊥
  unit_op _ := max_eq_right bot_le

end FoldOperation

/-- A contraction is a product with a weight feeding a sum. The product preserves the
universal unit and the sum ignores it, and the result equals the one a kernel computes when
it fills each empty position with `0`. This is the third row of the table in the diagram library's note. -/
theorem contraction_reads_unit_as_zero {R : Type*} [NonUnitalNonAssocSemiring R] (w : R)
    (l : List (WithUnit R)) :
    (FoldOperation.sum R).fold (l.map (WithUnit.pointwise (· * w))) =
      (l.map (fun x => WithUnit.fill 0 x * w)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [FoldOperation.fold, WithUnit.pointwise, WithUnit.fill, FoldOperation.sum]
      at ih ⊢
    cases x with
    | none => simpa using ih
    | some a =>
      simp only [List.filterMap_map] at ih
      simp only [List.filterMap_cons, List.map_cons, List.sum_cons, id, Option.map_some,
        List.foldr_cons, Option.getD_some]
      rw [← ih, List.filterMap_map]
      rfl

end LeanNCD
