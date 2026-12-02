/-
Written by Claude Opus 5.5, effort default, 2026-11-26.
-/
import para.algebra.TransferMove
import para.data_structure.HTC

/-!
# The transfer move on the heterogeneous taped category

The heterogeneous taped category `HTC F h` of `para/data_structure/HTC.lean` is the free taped
category modulo the naturality of the chainwise braiding at transfers. The transfer move of
`para/algebra/TransferMove.lean`, which runs a morphism shared by two chains before or after a
transfer, descends to it along the quotient `HTC.quotient`, and the glue `HTC.glue` of the
quotient is sound for it. The authors ruled on 2026-11-26 that the congruence over the glue comes
from this move (the project notes, Copying and Saving in the Taped Category.md`).

- `HTC.TransferMove F h` is the image of the move under the quotient, and
  `HTC.TransferMoveCongruence F h` its closure `MonoidalCongruence`.
- `HTC.transferMoveCongruence_quotient` carries the closure of the move on the free
  construction into the closure on the quotient.
- `HTC.TransferMove.glueCongruent` proves the move sound for `HTC.glue`, and
  `HTC.glueCongruent_quotient_of_transferMoveCongruence` proves that two morphisms of the free
  construction related by the closure of the move have classes with the same glue.
- `HTC.TransferMoveCongruence.glueCongruent` proves the closure of the move on `HTC F h` sound
  for `HTC.glue`, which is strong monoidal by `HTC.glue_monoidal`.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe w v u v' u'

namespace HTC

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, SymmetricCategory (C i)]
  {T : Type u'} [Category.{v'} T] [MonoidalCategory T] [SymmetricCategory T]
  (F : ∀ i, C i ⥤ T) [∀ i, (F i).Monoidal] (h : HTCData F)

/-- The transfer move on the heterogeneous taped category: the classes of the two sides of an
instance of `FreeTapedCategory.TransferMove` on the free construction. -/
inductive TransferMove : HomRel (HTC F h)
  | ofFree {X Y : HeterogeneousTaped F} {f g : X ⟶ Y} :
      FreeTapedCategory.TransferMove F f g →
        TransferMove ((quotient F h).map f) ((quotient F h).map g)

/-- The closure of the transfer move on the heterogeneous taped category under composition,
the monoidal product, symmetry and transitivity. -/
abbrev TransferMoveCongruence : HomRel (HTC F h) :=
  MonoidalCongruence (TransferMove F h)

/-- The closure of the move on the free construction descends to the quotient: the classes of
two related morphisms are related by the closure of the move on `HTC F h`. -/
theorem transferMoveCongruence_quotient {X Y : HeterogeneousTaped F} {f g : X ⟶ Y}
    (hfg : FreeTapedCategory.TransferMoveCongruence F f g) :
    TransferMoveCongruence F h ((quotient F h).map f) ((quotient F h).map g) :=
  MonoidalCongruence.map (fun hr => MonoidalCongruence.of (TransferMove.ofFree hr))
    (FreeTapedCategory.TapedCongruence.iff_monoidalCongruence.1 hfg)

/-- The transfer move on the heterogeneous taped category is sound for its glue `HTC.glue`.
The glue of the free construction is the quotient followed by `HTC.glue`, by `HTC.glue_spec`,
and the move is sound for the glue of the free construction. -/
theorem TransferMove.glueCongruent (i : I) (l : List I) (hnd : (i :: l).Nodup)
    (hall : ∀ s, s ∈ i :: l) {X Y : HTC F h} {f g : X ⟶ Y} (hfg : TransferMove F h f g) :
    GlueCongruent (glue F h i l hnd hall) f g := by
  cases hfg with
  | ofFree hm =>
    have hs := glue_spec F h i l hnd hall
    have hfree := FreeTapedCategory.TransferMoveCongruence.glueCongruent_heterogeneous F i l
      hnd hall (FreeTapedCategory.TapedCongruence.of hm)
    unfold GlueCongruent at hfree ⊢
    rw [← hs, Functor.comp_map, Functor.comp_map] at hfree
    exact hfree

/-- Two morphisms of the free construction related by the closure of the transfer move have
classes with the same glue in the heterogeneous taped category. -/
theorem glueCongruent_quotient_of_transferMoveCongruence (i : I) (l : List I)
    (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l) {X Y : HeterogeneousTaped F}
    {f g : X ⟶ Y} (hfg : FreeTapedCategory.TransferMoveCongruence F f g) :
    GlueCongruent (glue F h i l hnd hall) ((quotient F h).map f) ((quotient F h).map g) := by
  have hs := glue_spec F h i l hnd hall
  have hfree := FreeTapedCategory.TransferMoveCongruence.glueCongruent_heterogeneous F i l
    hnd hall hfg
  unfold GlueCongruent at hfree ⊢
  rw [← hs, Functor.comp_map, Functor.comp_map] at hfree
  exact hfree

/-- The closure of the transfer move on the heterogeneous taped category is sound for its glue.
The glue is strong monoidal, by `HTC.glue_monoidal`, so it identifies the two sides of every
instance of the closure once it identifies the two sides of every move. -/
theorem TransferMoveCongruence.glueCongruent (i : I) (l : List I) (hnd : (i :: l).Nodup)
    (hall : ∀ s, s ∈ i :: l) {X Y : HTC F h} {f g : X ⟶ Y}
    (hfg : TransferMoveCongruence F h f g) : GlueCongruent (glue F h i l hnd hall) f g :=
  MonoidalCongruence.glueCongruent (TransferMove.glueCongruent F h i l hnd hall) hfg

end HTC

end LeanNCD
