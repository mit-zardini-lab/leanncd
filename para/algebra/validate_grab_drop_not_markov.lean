import Mathlib.CategoryTheory.CopyDiscardCategory.Cartesian
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import para.algebra.GrabDropNotMarkov

namespace LeanNCD

open CategoryTheory MonoidalCategory ComonObj

example : GB.drop ⟨0⟩ (ℕ : Type) ≠ GB.base.map (CartesianMonoidalCategory.toUnit _) :=
  GB.drop_ne_base _ _ _

example : ¬ Subsingleton (GB.of (ℕ : Type) ⟶ 𝟙_ (GB Type)) :=
  GB.not_subsingleton_hom_unit _ (CartesianMonoidalCategory.toUnit _)

example : IsEmpty (MarkovCategory (GB Type)) := GB.isEmpty_markovCategory

#guard (GBTriplet.drop (⟨.unit, .slot ⟨0⟩ (ℕ : Type), 𝟙 _⟩ :
  GBTriplet (ℕ : Type) (𝟙_ Type))).names == [⟨0⟩]

section CopyDiscard

attribute [local instance] CartesianCopyDiscard.ofCartesianMonoidalCategory

example : GB.drop ⟨0⟩ (ℕ : Type) ≠ GB.base.map ε[(ℕ : Type)] :=
  GB.drop_ne_baseDiscard _ _

example : ¬ ∀ {X Y : GB Type} (f : X ⟶ Y),
    f ≫ GB.base.map ε[Y.as] = GB.base.map ε[X.as] :=
  GB.not_discard_natural

example : IsEmpty (MarkovCategory (GB Type)) := GB.isEmpty_markovCategory_of_object (ℕ : Type)

end CopyDiscard

example : IsEmpty (Limits.IsTerminal (𝟙_ (GB Type))) :=
  GB.not_isTerminal_unit (ℕ : Type) (CartesianMonoidalCategory.toUnit _)

example : GB.base.map (TypeCat.ofHom not : (Bool : Type) ⟶ Bool) ≫ GB.drop ⟨0⟩ (Bool : Type) ≠
    GB.drop ⟨0⟩ (Bool : Type) :=
  GB.base_comp_drop_ne_drop _ _ fun h => by
    have := congrArg (fun f : (Bool : Type) ⟶ Bool => f true) h
    simp at this

example : GB.dropGraph (GB.base.map (TypeCat.ofHom not : (Bool : Type) ⟶ Bool) ≫
    GB.drop ⟨0⟩ (Bool : Type)) = {p | p.2.2 = {(⟨0⟩, ⟨Bool, !p.1⟩)}} :=
  GB.dropGraph_base_comp_drop _ _

end LeanNCD
