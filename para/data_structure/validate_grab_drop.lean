/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import para.algebra.GrabDropMonoidal

/-!
# Checks of the grab-drop category

The checks of `para/data_structure/Tape.lean`, `para/data_structure/GrabDrop.lean` and
`para/algebra/GrabDropMonoidal.lean`, in the manner of the diagram library's `validate_*.py` files.
-/

universe v u

namespace LeanNCD

open CategoryTheory MonoidalCategory

section Tapes

private def twoSlots : Tape ℕ := .tensor (.slot ⟨1⟩ 3) (.slot ⟨2⟩ 4)

#guard twoSlots.names = [⟨1⟩, ⟨2⟩]
#guard twoSlots.slots = [(⟨1⟩, 3), (⟨2⟩, 4)]
#guard decide twoSlots.NamesDistinct
#guard !decide (Tape.tensor (.slot ⟨1⟩ 3) (.slot ⟨1⟩ 4) : Tape ℕ).NamesDistinct

example : (Tape.tensor (.slot ⟨2⟩ 4) (.slot ⟨1⟩ 3) : Tape ℕ).names.Perm twoSlots.names :=
  (Tape.Reindexing.braiding (.slot ⟨2⟩ 4) (.slot ⟨1⟩ 3)).names_perm

end Tapes

section Category

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

example {X Y Z : C} (t : GBTriplet X Y) (s : GBTriplet Y Z) :
    (t.comp s).grab = s.grab.tensor t.grab ∧ (t.comp s).drop = s.drop.tensor t.drop :=
  ⟨rfl, rfl⟩

example {X Y Z W : GB C} (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W) :
    (f ≫ g) ≫ h = f ≫ g ≫ h :=
  Category.assoc f g h

example {X Y P Q : C} (α β : UID) (f : P ⊗ X ⟶ Y ⊗ Q) :
    GB.mk ⟨.slot α P, .slot β Q, f⟩ = GB.base.map (λ_ X).inv ≫
      GB.whiskerRight (GB.grab α P) X ≫ GB.base.map f ≫ GB.whiskerLeft Y (GB.drop β Q) ≫
        GB.base.map (ρ_ Y).hom :=
  GB.mk_slot_eq_seeds α β f

example {X Y : C} (t t' : GBTriplet X Y) (h : GBTriplet.NamedRel t t') :
    GBTriplet.IsoRel t t' :=
  h.toIsoRel

example (P : C) (α : UID) :
    GB.grab α P ≫ GB.drop α P = GB.mk ((⟨.slot α P, .unit, 𝟙 _⟩ : GBTriplet (𝟙_ C) P).comp
      ⟨.unit, .slot α P, 𝟙 _⟩) :=
  rfl

example (P : C) (α : UID) :
    ((⟨.slot α P, .unit, 𝟙 _⟩ : GBTriplet (𝟙_ C) P).comp ⟨.unit, .slot α P, 𝟙 _⟩).grab =
      .tensor .unit (.slot α P) :=
  rfl

end Category

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

example : MonoidalCategory (GB C) := inferInstance

example : SymmetricCategory (GB C) := inferInstance

example : (GB.base : C ⥤ GB C).Monoidal := inferInstance

example : MonoidalCategory (GB (Type u)) := inferInstance

example {X Y Z W : C} (t : GBTriplet X Y) (s : GBTriplet Z W) :
    GB.mk t ⊗ₘ GB.mk s = GB.mk (t.tensor s) :=
  GB.tensorHom_mk t s

example {X Y Z W : C} (t : GBTriplet X Y) (s : GBTriplet Z W) :
    (t.tensor s).grab = t.grab.tensor s.grab :=
  rfl

end Monoidal

end LeanNCD
