/-
Written by Claude Opus 5.5, effort default, 2026-11-26.
-/
import para.algebra.TransferMove
import para.algebra.MultiGrabGlue

/-!
# The transfer move of one grab inside the multi-grab move

The transfer move `FreeTapedCategory.TransferMove` of `para/algebra/TransferMove.lean` moves a
morphism through a transfer with one grab. The transfer move `MultiGrabMove` of
`para/algebra/MultiGrabGlue.lean` moves a morphism through a multi-grab transfer, including a
copy, which changes the number of wires. This file proves that the second relation contains
the first: the embedding `FreeMultiGrabCategory.embed`, which sends a transfer to the
multi-grab transfer with one grab, carries every instance of `TransferMove` to an instance of
the case `MultiGrabMove.single`, and the closure of the one into the closure of the other.
The two relations are one rule of the authors' ruling of 2026-11-26, "a morphism realised on the
chain of the drop and on the grabbing chains may run on either side of the slot", at two
kinds of transfer.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory FreeMultiGrabCategory

universe w v u v' u'

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  {F : ∀ i, C i ⥤ D} [∀ i, (F i).Monoidal]
  {IsCopy : ∀ {t : I} (Q : C t),
    ((⟨onChain t Q⟩ : MultiGrabTaped F) ⟶ ⟨onChain t Q⟩ ⊗ ⟨onChain t Q⟩) → Prop}

omit [MonoidalCategory D] [∀ i, (F i).Monoidal] in
/-- The embedding of the heterogeneous taped category into its multi-grab extension carries
the transfer move to the case `single` of the multi-grab move. -/
theorem FreeTapedCategory.TransferMove.toMultiGrab {X Y : HeterogeneousTaped F} {f g : X ⟶ Y}
    (hfg : FreeTapedCategory.TransferMove F f g) :
    MultiGrabMove @IsCopy ((HeterogeneousTaped.toMultiGrab F).map f)
      ((HeterogeneousTaped.toMultiGrab F).map g) := by
  cases hfg with
  | move α s t h h' e e' g_s g_t hg =>
    rw [Functor.map_comp, Functor.map_comp]
    exact MultiGrabMove.single α s t h h' g_s g_t hg

omit [MonoidalCategory D] [∀ i, (F i).Monoidal] in
/-- The embedding carries the closure of the transfer move into the closure of the multi-grab
move. -/
theorem FreeTapedCategory.TransferMoveCongruence.toMultiGrab {X Y : HeterogeneousTaped F}
    {f g : X ⟶ Y} (hfg : FreeTapedCategory.TransferMoveCongruence F f g) :
    MultiGrabMoveCongruence @IsCopy ((HeterogeneousTaped.toMultiGrab F).map f)
      ((HeterogeneousTaped.toMultiGrab F).map g) :=
  MonoidalCongruence.map (fun hr => MonoidalCongruence.of hr.toMultiGrab)
    (FreeTapedCategory.TapedCongruence.iff_monoidalCongruence.1 hfg)

end LeanNCD
