/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import para.data_structure.Contravariant

/-!
# The braiding of a chain of either direction

A chain of the multidirectional heterogeneous taped category holds `Directed d C`, which is
`C` on a forward chain and `Cᵒᵖ` on a reverse chain (`para/data_structure/Contravariant.lean`).
Mathlib makes `Cᵒᵖ` braided when `C` is, with the braiding of `C` read backwards. This file
adds the symmetric structure of `Cᵒᵖ` and gives `Directed d C` the braided and symmetric
structures of `C` in both directions, so that the braided level of the definition schema of
`para/algebra/TapedSymmetric.lean` applies to every chain whatever its direction.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory Opposite

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The opposite of a symmetric category is symmetric. -/
instance symmetricCategoryOpposite [SymmetricCategory C] : SymmetricCategory Cᵒᵖ where
  symmetry X Y := Quiver.Hom.unop_inj (by simp)

namespace Directed

/-- A chain of direction `d` over a braided category is braided: with the braiding of `C` on
a forward chain and with the braiding of `Cᵒᵖ` on a reverse chain. -/
instance braidedCategory [BraidedCategory C] : ∀ d, BraidedCategory (Directed d C)
  | .covariant => inferInstanceAs (BraidedCategory C)
  | .contravariant => inferInstanceAs (BraidedCategory Cᵒᵖ)

/-- A chain of direction `d` over a symmetric category is symmetric. -/
instance symmetricCategory [SymmetricCategory C] (d : CovariantOrContravariant) :
    SymmetricCategory (Directed d C) where
  toBraidedCategory := braidedCategory d
  symmetry X Y := by
    cases d
    · exact SymmetricCategory.symmetry (C := C) X Y
    · exact SymmetricCategory.symmetry (C := Cᵒᵖ) X Y

end Directed

end LeanNCD

