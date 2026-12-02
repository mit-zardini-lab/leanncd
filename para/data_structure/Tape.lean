/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import data_structure.UID

/-!
# Tapes and their reindexings

A tape is the grab tape or the drop tape of a morphism of the grab-drop category of
*Models are Morphisms*, the paper, Definition "Grab/Drop Category".
The paper writes a tape as $P_\alpha \in \mathrm{Dict}(\mathcal{C})$, a dictionary of objects
of $\mathcal{C}$ indexed by UIDs. the diagram library keeps a tape as the `TapeSlot` of each `Grab` and
`Drop` in `para/data_structure/Para.py`, and as the `grabs` and `drops` of a `ParaWrap`.

`Tape C` is a tensor expression whose leaves are named slots. `Tape.slots` reads it as
the paper's dictionary. A `Tape.Reindexing` is a symmetric monoidal rearrangement of a tape
that sends each slot to the slot of the same name.
-/

universe v u

namespace LeanNCD

open CategoryTheory MonoidalCategory

/-- A tape of named slots over the objects of `C`, the paper's
$P_\alpha \in \mathrm{Dict}(\mathcal{C})$ (the paper, Definition
"Grab/Drop Category", and the appendix "Dictionary-Extended Categories"). the diagram library holds a
slot as `Para.TapeSlot` and its object as the `size` of a `Grab` or `Drop`. -/
inductive Tape (C : Type u) : Type u where
  | unit : Tape C
  | slot (name : UID) (object : C) : Tape C
  | tensor (left right : Tape C) : Tape C
  deriving Inhabited

namespace Tape

variable {C : Type u}

/-- The named slots of a tape, from left to right, as the paper's dictionary. -/
def slots : Tape C → List (UID × C)
  | unit => []
  | slot name object => [(name, object)]
  | tensor left right => left.slots ++ right.slots

/-- The names of a tape, from left to right. -/
def names (A : Tape C) : List UID :=
  A.slots.map Prod.fst

/-- A tape whose names are pairwise distinct, which the paper's dictionary requires. -/
def NamesDistinct (A : Tape C) : Prop :=
  A.names.Nodup

instance (A : Tape C) : Decidable A.NamesDistinct :=
  List.nodupDecidable _

/-- A rearrangement of one tape into another by the structural isomorphisms of a
symmetric monoidal category. Each constructor keeps the name of every slot, so a
reindexing sends the slot named `α` to the slot named `α`. -/
inductive Reindexing : Tape C → Tape C → Type u where
  | refl (A : Tape C) : Reindexing A A
  | symm {A B : Tape C} : Reindexing A B → Reindexing B A
  | trans {A B D : Tape C} : Reindexing A B → Reindexing B D → Reindexing A D
  | tensor {A A' B B' : Tape C} :
      Reindexing A A' → Reindexing B B' → Reindexing (A.tensor B) (A'.tensor B')
  | associator (A B D : Tape C) :
      Reindexing ((A.tensor B).tensor D) (A.tensor (B.tensor D))
  | leftUnitor (A : Tape C) : Reindexing (unit.tensor A) A
  | rightUnitor (A : Tape C) : Reindexing (A.tensor unit) A
  | braiding (A B : Tape C) : Reindexing (A.tensor B) (B.tensor A)

namespace Reindexing

/-- A reindexing keeps the dictionary of a tape, up to the order of its slots. -/
theorem slots_perm {A B : Tape C} : Reindexing A B → A.slots.Perm B.slots
  | refl _ => List.Perm.refl _
  | symm r => (slots_perm r).symm
  | trans r s => (slots_perm r).trans (slots_perm s)
  | tensor r s => List.Perm.append (slots_perm r) (slots_perm s)
  | associator _ _ _ => by simp [Tape.slots]
  | leftUnitor _ => by simp [Tape.slots]
  | rightUnitor _ => by simp [Tape.slots]
  | braiding _ _ => List.perm_append_comm

/-- The reindexing $1 \otimes A \cong A \otimes 1$, through $A$. -/
def unitSwap (A : Tape C) : Reindexing (unit.tensor A) (A.tensor unit) :=
  (leftUnitor A).trans (rightUnitor A).symm

/-- A reindexing keeps the names of a tape, up to their order. -/
theorem names_perm {A B : Tape C} (r : Reindexing A B) : A.names.Perm B.names :=
  r.slots_perm.map Prod.fst

end Reindexing

variable [Category.{v} C] [MonoidalCategory C]

/-- The object of `C` a tape stands for, the tensor of its slots. -/
def obj : Tape C → C
  | unit => 𝟙_ C
  | slot _ object => object
  | tensor left right => left.obj ⊗ right.obj

@[simp] lemma obj_unit : (unit : Tape C).obj = 𝟙_ C := rfl
@[simp] lemma obj_slot (name : UID) (object : C) : (slot name object).obj = object := rfl
@[simp] lemma obj_tensor (left right : Tape C) :
    (tensor left right).obj = left.obj ⊗ right.obj := rfl

namespace Reindexing

variable [BraidedCategory C]

/-- The isomorphism of `C` a reindexing stands for. -/
def iso : {A B : Tape C} → Reindexing A B → (A.obj ≅ B.obj)
  | _, _, refl _ => Iso.refl _
  | _, _, symm r => r.iso.symm
  | _, _, trans r s => r.iso ≪≫ s.iso
  | _, _, tensor r s => r.iso ⊗ᵢ s.iso
  | _, _, associator A B D => α_ A.obj B.obj D.obj
  | _, _, leftUnitor A => λ_ A.obj
  | _, _, rightUnitor A => ρ_ A.obj
  | _, _, braiding A B => β_ A.obj B.obj

@[simp] lemma iso_refl (A : Tape C) : (refl A).iso = Iso.refl A.obj := rfl
@[simp] lemma iso_symm {A B : Tape C} (r : Reindexing A B) : r.symm.iso = r.iso.symm := rfl
@[simp] lemma iso_trans {A B D : Tape C} (r : Reindexing A B) (s : Reindexing B D) :
    (r.trans s).iso = r.iso ≪≫ s.iso := rfl
@[simp] lemma iso_tensor {A A' B B' : Tape C} (r : Reindexing A A') (s : Reindexing B B') :
    (r.tensor s).iso = r.iso ⊗ᵢ s.iso := rfl
@[simp] lemma iso_associator (A B D : Tape C) :
    (associator A B D).iso = α_ A.obj B.obj D.obj := rfl
@[simp] lemma iso_leftUnitor (A : Tape C) : (leftUnitor A).iso = λ_ A.obj := rfl
@[simp] lemma iso_rightUnitor (A : Tape C) : (rightUnitor A).iso = ρ_ A.obj := rfl
@[simp] lemma iso_braiding (A B : Tape C) : (braiding A B).iso = β_ A.obj B.obj := rfl

end Reindexing

end Tape

end LeanNCD
