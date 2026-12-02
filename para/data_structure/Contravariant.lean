/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.Monoidal.Opposite

/-!
# Covariant and contravariant chains

A chain of the multidirectional heterogeneous taped category of *Models are Morphisms*
(the appendix "The Multidirectional Heterogeneous Taped Category" of
the paper) carries a direction $d_i \in \{\rightarrow,
\leftarrow\}$. A chain with $d_i = {\rightarrow}$ holds expressions of its category
$\mathcal{C}_i$. A chain with $d_i = {\leftarrow}$ holds expressions of the opposite
category $\mathcal{C}_i^{\mathrm{op}}$, so that its data travels from the codomain of a
morphism of $\mathcal{C}_i$ to its domain. The authors ruled on 2026-11-25 that the direction
of a chain is the variance of its functor into the target. `Directed d C` serves both
presentations: `MultidirectionalData` makes a reverse chain hold `Directed contravariant C`,
and `VariantTapedData` writes a contravariant functor out of `C` as a functor out of
`Directed contravariant C`.

the diagram library's counterpart is `para/data_structure/Contravariant.py`. Its enumeration
`CovariantOrContravariant` names the two directions, and its class `Contravariant` wraps a
body and exchanges its domain and codomain, which is what Mathlib's `Opposite` does to a
category. A product of contravariant expressions keeps its order in the diagram library, and the monoidal
structure of Mathlib on `Cᵒᵖ` does the same, `op X ⊗ op Y = op (X ⊗ Y)`.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory Opposite

universe v u

/-- The direction of a chain. `covariant` is the paper's $\rightarrow$, a forward chain, and
`contravariant` is its $\leftarrow$, a reverse chain. the diagram library's counterpart is the
enumeration `para/data_structure/Contravariant.py:CovariantOrContravariant`. -/
inductive CovariantOrContravariant
  | covariant
  | contravariant
  deriving DecidableEq, Repr

namespace CovariantOrContravariant

/-- The direction of the opposite reading. -/
def flip : CovariantOrContravariant → CovariantOrContravariant
  | covariant => contravariant
  | contravariant => covariant

/-- Flipping a direction twice gives the direction back. -/
@[simp]
theorem flip_flip (d : CovariantOrContravariant) : d.flip.flip = d := by
  cases d <;> rfl

end CovariantOrContravariant

open CovariantOrContravariant

/-- The category a chain of direction `d` holds: `C` itself on a covariant chain and the
opposite category `Cᵒᵖ` on a contravariant chain. The paper writes an object of a reverse
chain as $X_i^{\mathrm{op}}$. -/
def Directed : CovariantOrContravariant → Type u → Type u
  | covariant, C => C
  | contravariant, C => Cᵒᵖ

namespace Directed

variable {C : Type u}

/-- The category structure of a chain of direction `d`. -/
instance category [Category.{v} C] : ∀ d, Category.{v} (Directed d C)
  | covariant => inferInstanceAs (Category C)
  | contravariant => inferInstanceAs (Category Cᵒᵖ)

/-- The monoidal structure of a chain of direction `d`. On a contravariant chain it is the
monoidal structure of `Cᵒᵖ`, in which a product keeps its order. -/
instance monoidalCategory [Category.{v} C] [MonoidalCategory C] :
    ∀ d, MonoidalCategory (Directed d C)
  | covariant => inferInstanceAs (MonoidalCategory C)
  | contravariant => inferInstanceAs (MonoidalCategory Cᵒᵖ)

/-- The object of `C` that an object of a chain of direction `d` names. On a contravariant
chain it is `unop`. The paper compares objects of different chains after this map, as in
the condition $F_s(P_s) = F_t(P_t)$ on a transfer. -/
def toBase : ∀ {d : CovariantOrContravariant}, Directed d C → C
  | covariant, X => X
  | contravariant, X => unop X

/-- The object of a chain of direction `d` that names an object of `C`. -/
def ofBase : ∀ (d : CovariantOrContravariant), C → Directed d C
  | covariant, X => X
  | contravariant, X => op X

/-- `toBase` undoes `ofBase`. -/
@[simp]
theorem toBase_ofBase (d : CovariantOrContravariant) (X : C) : toBase (ofBase d X) = X := by
  cases d <;> rfl

/-- `ofBase` undoes `toBase`. -/
@[simp]
theorem ofBase_toBase (d : CovariantOrContravariant) (X : Directed d C) :
    ofBase d (toBase X) = X := by
  cases d <;> rfl

/-- Two objects of a chain that name the same object of `C` are equal. -/
theorem toBase_injective (d : CovariantOrContravariant) :
    Function.Injective (toBase (C := C) (d := d)) := fun X Y h => by
  rw [← ofBase_toBase d X, ← ofBase_toBase d Y, h]

/-- `toBase` sends a product on a chain to the product in `C`, in the same order. -/
@[simp]
theorem toBase_tensorObj [Category.{v} C] [MonoidalCategory C] (d : CovariantOrContravariant)
    (X Y : Directed d C) : toBase (X ⊗ Y) = toBase X ⊗ toBase Y := by
  cases d <;> rfl

/-- `toBase` sends the unit of a chain to the unit of `C`. -/
@[simp]
theorem toBase_tensorUnit [Category.{v} C] [MonoidalCategory C] (d : CovariantOrContravariant) :
    toBase (𝟙_ (Directed d C)) = 𝟙_ C := by
  cases d <;> rfl

end Directed

end LeanNCD
