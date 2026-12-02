/-
Written by Claude Opus 5.5, effort default, 2026-11-26.
-/
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import para.algebra.GlueCongruent
import para.algebra.OuterBroadcast
import para.algebra.Cut
import para.algebra.TapedSymmetric
import para.processing.ScheduleNecessity
import para.algebra.TapedRearrangement
import para.algebra.GBDropGraph

/-!
# The transfer move

The authors ruled on 2026-11-26 that a taped expression may be reordered through a transfer
when the reordered expression has the same glue. The two expressions are congruent, which
`GlueCongruent` of `para/algebra/GlueCongruent.lean` states, and they are different
morphisms of the taped category, since their cuts differ. The congruence stems from a
symbolic rule, the transfer move. For a transfer of the slot `α` from the chain `s` to the
chain `t`, a morphism `g` that exists on both chains, $F_s(g) = F_t(g)$, may run on the
chain `s` before the drop or on the chain `t` after the grab:
$(g \text{ on } s) \mathbin{;} \tau^\alpha(P', Q') \sim
\tau^\alpha(P, Q) \mathbin{;} (g \text{ on } t)$.
the project notes, Copying and Saving in the Taped Category.md` holds the ruling.

- `FreeTapedCategory.onChainBase s g` is the base morphism that is `g` on the chain `s` and
  the identity of the unit on every other chain.
- `FreeTapedCategory.SameImage F e e' g_s g_t` states that `g_s` on `s` and `g_t` on `t` are
  one morphism of the target.
- `FreeTapedCategory.TransferMove F` is the move, a relation on the morphisms of the free
  taped category over chain functors `F`. `FreeTapedCategory.TransferMoveCongruence F` is its
  closure under composition, the monoidal product, symmetry and transitivity. Two morphisms
  are related by it when a finite sequence of moves, inside any context, carries one to the
  other. The laws of the taped category are equalities of its morphisms, so the closure
  contains them.
- `FreeTapedCategory.TransferMove.glueCongruent` proves the move sound for the glue, and
  `FreeTapedCategory.TransferMoveCongruence.glueCongruent` proves the closure sound.
- `FreeTapedCategory.transferMove_cut_ne` and `FreeTapedCategory.transferMove_ne` give two
  morphisms related by one move whose cuts on the source chain differ, so the two morphisms
  are distinct.
  `FreeTapedCategory.transferMove_cut_ne_sameObject` gives two such morphisms whose cuts drop
  the same slot `(α, Bool)` and still differ, in their base part, which `GB.dropGraph` of
  `para/algebra/GBDropGraph.lean` reads.
- `FreeTapedCategory.TapedCongruence.iff_monoidalCongruence` identifies the closure with
  `MonoidalCongruence` of `para/algebra/GlueCongruent.lean`, which also closes the move on the
  two-chain category (`para/algebra/TransferMoveOptic.lean`), on the quotient `HTC F h`
  (`para/algebra/TransferMoveHTC.lean`) and on the multi-grab category
  (`para/algebra/MultiGrabGlue.lean`).
- `FreeTapedCategory.compose_glueCongruent` and `FreeTapedCategory.braid_glueCongruent` prove
  the generators `compose` and `braid` sound, and
  `FreeTapedCategory.glueGeneratorUnitSound_taped` and
  `FreeTapedCategory.glueGeneratorSplitSound_taped` prove `unit` and `split` sound for identity
  functors, from the monoidality of `chainProductChainIso`
  (`FreeTapedCategory.chainProductChainIso_tensor`, `FreeTapedCategory.chainProductChainIso_unit`).
  `FreeTapedCategory.transferMoveComplete_sound` is the soundness direction of completeness, with
  no hypothesis.
- `FreeTapedCategory.TransferMoveComplete` states completeness as a conjecture, with the
  generators that it needs beside the move, and
  `FreeTapedCategory.glueCongruent_iff_transferMoveCongruence` proves completeness for the
  expressions of the shape $(g \text{ on } s) \mathbin{;} \tau \mathbin{;} (k \text{ on } t)$.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe w v u v' u'

namespace FreeTapedCategory

section Move

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {link : ∀ s t : I, C s → C t → Prop}
  {D : Type u'} [Category.{v'} D]

/-- The base morphism that is `g` on the chain `s` and the identity of the unit on every
other chain, the morphism $\boxtimes_i g_{[i = s]}$ of the paper. -/
abbrev onChainBase (s : I) {P P' : C s} (g : P ⟶ P') :
    (⟨onChain s P⟩ : FreeTapedCategory C link) ⟶ ⟨onChain s P'⟩ :=
  baseHom (onChainHom s g)

/-- The morphism `g_s` of the chain `s` and the morphism `g_t` of the chain `t` are one
morphism of the target: $F_s(g_s) = F_t(g_t)$, read through the equalities `e` and `e'` of
the images of their domains and codomains. -/
def SameImage (F : ∀ i, C i ⥤ D) {s t : I} {P P' : C s} {Q Q' : C t}
    (e : (F s).obj P = (F t).obj Q) (e' : (F s).obj P' = (F t).obj Q') (g_s : P ⟶ P')
    (g_t : Q ⟶ Q') : Prop :=
  (F s).map g_s = eqToHom e ≫ (F t).map g_t ≫ eqToHom e'.symm

/-- The transfer move of the authors' ruling of 2026-11-26. For a transfer of the slot `α`
from the chain `s` to the chain `t`, and a morphism that exists on both chains, `g_s` on
`s` and `g_t` on `t` with `SameImage F e e' g_s g_t`, the move relates the morphism run on
`s` before the drop, $(g_s \text{ on } s) \mathbin{;} \tau^\alpha(P', Q')$, to the morphism
run on `t` after the grab, $\tau^\alpha(P, Q) \mathbin{;} (g_t \text{ on } t)$. -/
inductive TransferMove (F : ∀ i, C i ⥤ D) : HomRel (FreeTapedCategory C link)
  | move (α : UID) (s t : I) {P P' : C s} {Q Q' : C t} (h : link s t P Q)
      (h' : link s t P' Q') (e : (F s).obj P = (F t).obj Q)
      (e' : (F s).obj P' = (F t).obj Q') (g_s : P ⟶ P') (g_t : Q ⟶ Q')
      (hg : SameImage F e e' g_s g_t) :
      TransferMove F (onChainBase s g_s ≫ transfer α s t P' Q' h')
        (transfer α s t P Q h ≫ onChainBase t g_t)

/-- The closure of a relation `r` on the morphisms of the free taped category under
composition, the monoidal product, symmetry and transitivity. The laws of the taped
category hold as equalities of morphisms, so `refl` contains them. -/
inductive TapedCongruence (r : HomRel (FreeTapedCategory C link)) :
    HomRel (FreeTapedCategory C link)
  | of {X Y : FreeTapedCategory C link} {f g : X ⟶ Y} : r f g → TapedCongruence r f g
  | refl {X Y : FreeTapedCategory C link} (f : X ⟶ Y) : TapedCongruence r f f
  | symm {X Y : FreeTapedCategory C link} {f g : X ⟶ Y} :
      TapedCongruence r f g → TapedCongruence r g f
  | trans {X Y : FreeTapedCategory C link} {f g k : X ⟶ Y} :
      TapedCongruence r f g → TapedCongruence r g k → TapedCongruence r f k
  | comp {X Y Z : FreeTapedCategory C link} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} :
      TapedCongruence r f f' → TapedCongruence r g g' → TapedCongruence r (f ≫ g) (f' ≫ g')
  | tensor {X Y X' Y' : FreeTapedCategory C link} {f f' : X ⟶ Y} {g g' : X' ⟶ Y'} :
      TapedCongruence r f f' → TapedCongruence r g g' →
        TapedCongruence r (f ⊗ₘ g) (f' ⊗ₘ g')

namespace TapedCongruence

variable {r r' : HomRel (FreeTapedCategory C link)}

/-- Equal morphisms are related. -/
theorem of_eq {X Y : FreeTapedCategory C link} {f g : X ⟶ Y} (h : f = g) :
    TapedCongruence r f g :=
  h ▸ refl f

/-- Whiskering on the left keeps the relation. -/
theorem whiskerLeft (Z : FreeTapedCategory C link) {X Y : FreeTapedCategory C link}
    {f g : X ⟶ Y} (h : TapedCongruence r f g) : TapedCongruence r (Z ◁ f) (Z ◁ g) :=
  TapedCongruence.tensor (refl (𝟙 Z)) h

/-- Whiskering on the right keeps the relation. -/
theorem whiskerRight {X Y : FreeTapedCategory C link} {f g : X ⟶ Y}
    (h : TapedCongruence r f g) (Z : FreeTapedCategory C link) :
    TapedCongruence r (f ▷ Z) (g ▷ Z) :=
  TapedCongruence.tensor h (refl (𝟙 Z))

/-- The closure is monotone in the generating relation. -/
theorem mono (hr : ∀ {X Y : FreeTapedCategory C link} {f g : X ⟶ Y}, r f g → r' f g)
    {X Y : FreeTapedCategory C link} {f g : X ⟶ Y} (h : TapedCongruence r f g) :
    TapedCongruence r' f g := by
  induction h with
  | of h => exact of (hr h)
  | refl f => exact refl f
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => exact ih₁.comp ih₂
  | tensor _ _ ih₁ ih₂ => exact ih₁.tensor ih₂

/-- A strong monoidal functor that identifies the two sides of every instance of `r`
identifies the two sides of every instance of the closure. -/
theorem glueCongruent {E : Type*} [Category E] [MonoidalCategory E]
    {G : FreeTapedCategory C link ⥤ E} [G.Monoidal]
    (hr : ∀ {X Y : FreeTapedCategory C link} {f g : X ⟶ Y}, r f g → GlueCongruent G f g)
    {X Y : FreeTapedCategory C link} {f g : X ⟶ Y} (h : TapedCongruence r f g) :
    GlueCongruent G f g := by
  induction h with
  | of h => exact hr h
  | refl f => exact GlueCongruent.refl f
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => exact ih₁.comp ih₂
  | tensor _ _ ih₁ ih₂ => exact ih₁.tensorHom ih₂

/-- `TapedCongruence` is the closure `MonoidalCongruence` of `para/algebra/GlueCongruent.lean`
for the free taped category. -/
theorem iff_monoidalCongruence {X Y : FreeTapedCategory C link} {f g : X ⟶ Y} :
    TapedCongruence r f g ↔ MonoidalCongruence r f g := by
  constructor
  · intro h
    induction h with
    | of h => exact .of h
    | refl f => exact .refl f
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | comp _ _ ih₁ ih₂ => exact ih₁.comp ih₂
    | tensor _ _ ih₁ ih₂ => exact ih₁.tensor ih₂
  · intro h
    induction h with
    | of h => exact .of h
    | refl f => exact .refl f
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | comp _ _ ih₁ ih₂ => exact ih₁.comp ih₂
    | tensor _ _ ih₁ ih₂ => exact ih₁.tensor ih₂

end TapedCongruence

/-- The closure of the transfer move. Two morphisms are related when a finite sequence of
transfer moves, each inside a context built by composition and the monoidal product,
carries one to the other. -/
abbrev TransferMoveCongruence (F : ∀ i, C i ⥤ D) : HomRel (FreeTapedCategory C link) :=
  TapedCongruence (TransferMove F)

/-- The transfer move of the heterogeneous taped category, in which the equality of the
images of the dropped and the grabbed objects is the condition of the transfer itself. -/
theorem TransferMove.heterogeneous (F : ∀ i, C i ⥤ D) (α : UID) (s t : I) {P P' : C s}
    {Q Q' : C t} (h : (F s).obj P = (F t).obj Q) (h' : (F s).obj P' = (F t).obj Q')
    (g_s : P ⟶ P') (g_t : Q ⟶ Q') (hg : SameImage F h h' g_s g_t) :
    TransferMove (link := heterogeneousLink F) F
      (onChainBase s g_s ≫ HeterogeneousTaped.transfer F α P' Q' h')
      (HeterogeneousTaped.transfer F α P Q h ≫ onChainBase t g_t) :=
  TransferMove.move α s t h h' h h' g_s g_t hg

end Move

section Soundness

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {link : ∀ s t : I, C s → C t → Prop}
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
  (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal]

/-- The inverse of `chainProductChainIso` is natural in the object on its chain. -/
theorem chainProductChainIso_inv_onChainHom (i : I) (l : List I) (s : I) {P P' : C s}
    (g : P ⟶ P') (hs : s ∈ i :: l) (hnd : (i :: l).Nodup) :
    (chainProductChainIso F i l s P hs hnd).inv ≫ (chainProduct F i l).map (onChainHom s g) =
      (F s).map g ≫ (chainProductChainIso F i l s P' hs hnd).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact chainProductChainIso_onChainHom F i l s g hs hnd

/-- The glue of a base morphism on one chain followed by a transfer: the morphism, then the
identification of the dropped and the grabbed objects, between the isomorphisms that remove
the units of the other chains. -/
theorem glue_map_onChainBase_transfer (i : I) (l : List I) (hnd : (i :: l).Nodup)
    (hall : ∀ s, s ∈ i :: l) (share : ∀ s t P Q, link s t P Q → ((F s).obj P ≅ (F t).obj Q))
    (α : UID) (s t : I) {P P' : C s} {Q' : C t} (h' : link s t P' Q') (g : P ⟶ P') :
    (glue F i l hnd hall share).map (onChainBase s g ≫ transfer α s t P' Q' h') =
      (chainProductChainIso F i l s P (hall s) hnd).hom ≫ (F s).map g ≫
        (share s t P' Q' h').hom ≫ (chainProductChainIso F i l t Q' (hall t) hnd).inv := by
  rw [Functor.map_comp, glue_map_transfer]
  change (chainProduct F i l).map (onChainHom s g) ≫
    ((chainProductChainIso F i l s P' (hall s) hnd).hom ≫ (share s t P' Q' h').hom ≫
      (chainProductChainIso F i l t Q' (hall t) hnd).inv) = _
  rw [reassoc_of% (chainProductChainIso_onChainHom F i l s g (hall s) hnd)]

/-- The glue of a transfer followed by a base morphism on one chain: the identification of
the dropped and the grabbed objects, then the morphism, between the isomorphisms that remove
the units of the other chains. -/
theorem glue_map_transfer_onChainBase (i : I) (l : List I) (hnd : (i :: l).Nodup)
    (hall : ∀ s, s ∈ i :: l) (share : ∀ s t P Q, link s t P Q → ((F s).obj P ≅ (F t).obj Q))
    (α : UID) (s t : I) {P : C s} {Q Q' : C t} (h : link s t P Q) (g : Q ⟶ Q') :
    (glue F i l hnd hall share).map (transfer α s t P Q h ≫ onChainBase t g) =
      (chainProductChainIso F i l s P (hall s) hnd).hom ≫ (share s t P Q h).hom ≫
        (F t).map g ≫ (chainProductChainIso F i l t Q' (hall t) hnd).inv := by
  rw [Functor.map_comp, glue_map_transfer]
  change ((chainProductChainIso F i l s P (hall s) hnd).hom ≫ (share s t P Q h).hom ≫
      (chainProductChainIso F i l t Q (hall t) hnd).inv) ≫
    (chainProduct F i l).map (onChainHom t g) = _
  rw [Category.assoc, Category.assoc, chainProductChainIso_inv_onChainHom]

/-- The transfer move is sound for the glue. The glue of a transfer is the identification
`share` of the two objects between the isomorphisms that remove the units of the other
chains, and those isomorphisms are natural in the object on their chain. The hypotheses are
those of the glue, a braided target, strong monoidal chain functors and the chains listed
once by `i :: l`, and `hshare`, which states that `share` is an equality of images, as it
is for `glueHeterogeneous`, `glueTaped` and `OneWayTaped.glue`. -/
theorem TransferMove.glueCongruent (i : I) (l : List I) (hnd : (i :: l).Nodup)
    (hall : ∀ s, s ∈ i :: l) (share : ∀ s t P Q, link s t P Q → ((F s).obj P ≅ (F t).obj Q))
    (hshare : ∀ s t P Q (h : link s t P Q),
      ∃ e : (F s).obj P = (F t).obj Q, (share s t P Q h).hom = eqToHom e)
    {X Y : FreeTapedCategory C link} {f g : X ⟶ Y} (hfg : TransferMove F f g) :
    GlueCongruent (glue F i l hnd hall share) f g := by
  cases hfg with
  | move α s t h h' e e' g_s g_t hg =>
    unfold GlueCongruent
    rw [glue_map_onChainBase_transfer, glue_map_transfer_onChainBase, hg]
    obtain ⟨_, hsh⟩ := hshare s t _ _ h
    obtain ⟨_, hsh'⟩ := hshare s t _ _ h'
    rw [hsh, hsh']
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl

/-- The closure of the transfer move is sound for the glue: morphisms related by a finite
sequence of moves have the same glue. -/
theorem TransferMoveCongruence.glueCongruent (i : I) (l : List I) (hnd : (i :: l).Nodup)
    (hall : ∀ s, s ∈ i :: l) (share : ∀ s t P Q, link s t P Q → ((F s).obj P ≅ (F t).obj Q))
    (hshare : ∀ s t P Q (h : link s t P Q),
      ∃ e : (F s).obj P = (F t).obj Q, (share s t P Q h).hom = eqToHom e)
    {X Y : FreeTapedCategory C link} {f g : X ⟶ Y} (hfg : TransferMoveCongruence F f g) :
    GlueCongruent (glue F i l hnd hall share) f g :=
  TapedCongruence.glueCongruent (TransferMove.glueCongruent F i l hnd hall share hshare) hfg

/-- The transfer move of the heterogeneous taped category is sound for its glue. -/
theorem TransferMoveCongruence.glueCongruent_heterogeneous (i : I) (l : List I)
    (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l) {X Y : HeterogeneousTaped F}
    {f g : X ⟶ Y} (hfg : TransferMoveCongruence F f g) :
    GlueCongruent (glueHeterogeneous F i l hnd hall) f g :=
  TransferMoveCongruence.glueCongruent F i l hnd hall _ (fun _ _ _ _ h => ⟨h, rfl⟩) hfg

end Soundness

end FreeTapedCategory

namespace GB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The dictionary of the drop tape of a morphism of the grab-drop category, as a multiset
of named slots. A reindexing keeps the dictionary up to order, by
`Tape.Reindexing.slots_perm`, so the dictionary is well defined on the quotient. -/
def dropSlots {X Y : GB C} (f : X ⟶ Y) : Multiset (UID × C) :=
  Quotient.liftOn (s := GBTriplet.setoid X.as Y.as) f
    (fun t => (t.drop.slots : Multiset (UID × C)))
    (fun _ _ ⟨_, τ, _⟩ => Multiset.coe_eq_coe.2 τ.slots_perm)

/-- The dictionary of the drop tape of a composite is the sum of the dictionaries. -/
theorem dropSlots_comp {X Y Z : GB C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    dropSlots (f ≫ g) = dropSlots f + dropSlots g := by
  induction f using Quotient.inductionOn
  induction g using Quotient.inductionOn
  change ((Tape.slots (Tape.tensor _ _) : List (UID × C)) : Multiset (UID × C)) = _
  rw [Tape.slots, ← Multiset.coe_add, add_comm]
  rfl

/-- A tape-free seed drops nothing. -/
theorem dropSlots_base {X Y : C} (f : X ⟶ Y) : dropSlots (GB.base.map f) = 0 := rfl

/-- A cast drops nothing. -/
theorem dropSlots_eqToHom {X Y : GB C} (h : X = Y) : dropSlots (eqToHom h) = 0 := by
  subst h
  rfl

/-- The drop $\sigma(P)^\alpha$ drops the one slot `(α, P)`. -/
theorem dropSlots_drop (α : UID) (P : C) : dropSlots (GB.drop α P) = {(α, P)} := rfl

end GB

namespace FreeTapedCategory

section CutsDiffer

/-- The chains of the example of `transferMove_ne`: the chains `false` and `true`, both of
which hold `Type` with the identity functor into `Type`. -/
abbrev MoveExample := HeterogeneousTaped (C := fun _ : Bool => Type) (fun _ => 𝟭 Type)

/-- The morphism `Bool → Unit` of `Type`, which exists on both chains of `MoveExample`. -/
def forgetBool : (Bool : Type) ⟶ Unit := TypeCat.ofHom fun _ => ()

/-- The morphism `forgetBool` on the chain `false`, followed by the transfer of `Unit` from
the chain `false` to the chain `true`. -/
def moveSource (α : UID) :
    (⟨onChain (C := fun _ : Bool => Type) false Bool⟩ : MoveExample) ⟶
      ⟨onChain (C := fun _ : Bool => Type) true Unit⟩ :=
  onChainBase (C := fun _ : Bool => Type) false forgetBool ≫
    transfer (C := fun _ : Bool => Type) α false true Unit Unit rfl

/-- The transfer of `Bool` from the chain `false` to the chain `true`, followed by the
morphism `forgetBool` on the chain `true`. -/
def moveTarget (α : UID) :
    (⟨onChain (C := fun _ : Bool => Type) false Bool⟩ : MoveExample) ⟶
      ⟨onChain (C := fun _ : Bool => Type) true Unit⟩ :=
  transfer (C := fun _ : Bool => Type) α false true Bool Bool rfl ≫
    onChainBase (C := fun _ : Bool => Type) true forgetBool

/-- One transfer move relates `moveSource α` and `moveTarget α`. -/
theorem transferMove_example (α : UID) :
    TransferMove (fun _ => 𝟭 Type) (moveSource α) (moveTarget α) :=
  TransferMove.move (F := fun _ : Bool => 𝟭 Type) α false true rfl rfl rfl rfl forgetBool
    forgetBool (by simp [SameImage])

/-- The two morphisms related by the move have the same glue. -/
theorem transferMove_example_glueCongruent (α : UID) :
    GlueCongruent (glueHeterogeneous (C := fun _ : Bool => Type) (fun _ => 𝟭 Type) false
      [true] (by decide) (by decide)) (moveSource α) (moveTarget α) :=
  TransferMoveCongruence.glueCongruent_heterogeneous _ _ _ _ _
    (TapedCongruence.of (transferMove_example α))

/-- The types `Bool` and `Unit` are different objects of `Type`. -/
theorem bool_ne_unit : (Bool : Type) ≠ Unit := fun h =>
  Bool.noConfusion ((cast_inj h).1 (Subsingleton.elim (cast h true) (cast h false)))

/-- The cut on the chain `false` of `moveSource α` drops the slot `(α, Unit)`. -/
theorem dropSlots_cut_moveSource (α : UID) :
    GB.dropSlots ((cut (link := heterogeneousLink (C := fun _ : Bool => Type)
      (fun _ => 𝟭 Type)) false).map (moveSource α)) = {(α, Unit)} := by
  rw [moveSource, Functor.map_comp, GB.dropSlots_comp, cut_map_baseHom]
  erw [GB.dropSlots_base, cut_map_transfer_source α (by decide : false ≠ true)]
  erw [GB.dropSlots_comp, GB.dropSlots_comp, GB.dropSlots_eqToHom]
  simp [GB.dropSlots_drop]

/-- The cut on the chain `false` of `moveTarget α` drops the slot `(α, Bool)`. -/
theorem dropSlots_cut_moveTarget (α : UID) :
    GB.dropSlots ((cut (link := heterogeneousLink (C := fun _ : Bool => Type)
      (fun _ => 𝟭 Type)) false).map (moveTarget α)) = {(α, Bool)} := by
  rw [moveTarget, Functor.map_comp, GB.dropSlots_comp, cut_map_baseHom]
  erw [GB.dropSlots_base, cut_map_transfer_source α (by decide : false ≠ true)]
  erw [GB.dropSlots_comp, GB.dropSlots_comp, GB.dropSlots_eqToHom]
  simp [GB.dropSlots_drop]

/-- The move changes the cut. The cuts on the chain `false` of two morphisms related by one
transfer move are different morphisms of the grab-drop category: one drops the slot `α`
holding `Unit`, the other drops it holding `Bool`. This is the authors' statement of
2026-11-26 that congruent expressions "are however not equal, as their cuts are
different". -/
theorem transferMove_cut_ne (α : UID) :
    (cut (link := heterogeneousLink (C := fun _ : Bool => Type) (fun _ => 𝟭 Type)) false).map
        (moveSource α) ≠
      (cut (link := heterogeneousLink (C := fun _ : Bool => Type) (fun _ => 𝟭 Type)) false).map
        (moveTarget α) := by
  intro h
  have hs := congrArg GB.dropSlots h
  rw [dropSlots_cut_moveSource, dropSlots_cut_moveTarget, Multiset.singleton_inj,
    Prod.mk.injEq] at hs
  exact bool_ne_unit hs.2.symm

/-- Two morphisms related by one transfer move, and with the same glue, are different
morphisms of the heterogeneous taped category. -/
theorem transferMove_ne (α : UID) : moveSource α ≠ moveTarget α := fun h =>
  transferMove_cut_ne α (congrArg _ h)

/-- The negation `Bool → Bool` of `Type`, which exists on both chains of `MoveExample`. -/
def notBool : (Bool : Type) ⟶ Bool := TypeCat.ofHom not

/-- The morphism `notBool` on the chain `false`, followed by the transfer of `Bool` from the
chain `false` to the chain `true`. -/
def moveSourceNot (α : UID) :
    (⟨onChain (C := fun _ : Bool => Type) false Bool⟩ : MoveExample) ⟶
      ⟨onChain (C := fun _ : Bool => Type) true Bool⟩ :=
  onChainBase (C := fun _ : Bool => Type) false notBool ≫
    transfer (C := fun _ : Bool => Type) α false true Bool Bool rfl

/-- The transfer of `Bool` from the chain `false` to the chain `true`, followed by the
morphism `notBool` on the chain `true`. -/
def moveTargetNot (α : UID) :
    (⟨onChain (C := fun _ : Bool => Type) false Bool⟩ : MoveExample) ⟶
      ⟨onChain (C := fun _ : Bool => Type) true Bool⟩ :=
  transfer (C := fun _ : Bool => Type) α false true Bool Bool rfl ≫
    onChainBase (C := fun _ : Bool => Type) true notBool

/-- One transfer move relates `moveSourceNot α` and `moveTargetNot α`. -/
theorem transferMove_example_not (α : UID) :
    TransferMove (fun _ => 𝟭 Type) (moveSourceNot α) (moveTargetNot α) :=
  TransferMove.move (F := fun _ : Bool => 𝟭 Type) α false true rfl rfl rfl rfl notBool
    notBool (by simp [SameImage])

/-- The cut on the chain `false` of `moveSourceNot α` is `notBool` followed by the drop of
`Bool` into the slot `α`. -/
theorem cut_moveSourceNot (α : UID) :
    (cut (link := heterogeneousLink (C := fun _ : Bool => Type) (fun _ => 𝟭 Type)) false).map
        (moveSourceNot α) = GB.base.map notBool ≫ GB.drop α (Bool : Type) := by
  rw [moveSourceNot, Functor.map_comp, cut_map_baseHom]
  erw [cut_map_transfer_source α (by decide : false ≠ true)]
  have e₁ : eqToHom (congrArg GB.of (onChain_self (C := fun _ : Bool => Type) false Bool)) =
      𝟙 (GB.of (Bool : Type)) := eqToHom_refl _ _
  have e₂ : eqToHom (congrArg GB.of (onChain_of_ne (C := fun _ : Bool => Type) (s := true)
      (i := false) Bool (by decide)).symm) = 𝟙 (GB.of (𝟙_ Type)) := eqToHom_refl _ _
  have e₃ : onChainHom (C := fun _ : Bool => Type) false notBool false = notBool := by
    rw [onChainHom_self]
    exact (Category.id_comp _).trans (Category.comp_id _)
  rw [e₁, e₂, e₃]
  erw [Category.id_comp, Category.comp_id]
  rfl

/-- The cut on the chain `false` of `moveTargetNot α` is the drop of `Bool` into the slot
`α`. -/
theorem cut_moveTargetNot (α : UID) :
    (cut (link := heterogeneousLink (C := fun _ : Bool => Type) (fun _ => 𝟭 Type)) false).map
        (moveTargetNot α) = GB.drop α (Bool : Type) := by
  rw [moveTargetNot, Functor.map_comp, cut_map_baseHom]
  erw [cut_map_transfer_source α (by decide : false ≠ true)]
  have e₁ : eqToHom (congrArg GB.of (onChain_self (C := fun _ : Bool => Type) false Bool)) =
      𝟙 (GB.of (Bool : Type)) := eqToHom_refl _ _
  have e₂ : eqToHom (congrArg GB.of (onChain_of_ne (C := fun _ : Bool => Type) (s := true)
      (i := false) Bool (by decide)).symm) = 𝟙 (GB.of (𝟙_ Type)) := eqToHom_refl _ _
  have e₃ : onChainHom (C := fun _ : Bool => Type) true notBool false = 𝟙 (𝟙_ Type) :=
    onChainHom_of_ne _ _ (by decide)
  rw [e₁, e₂, e₃]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id, Category.comp_id]

/-- Both cuts on the chain `false` drop the one slot `(α, Bool)`: the move keeps the object of
the slot, and `GB.dropSlots` does not separate the two cuts. -/
theorem dropSlots_cut_moveNot (α : UID) :
    GB.dropSlots ((cut (link := heterogeneousLink (C := fun _ : Bool => Type)
        (fun _ => 𝟭 Type)) false).map (moveSourceNot α)) = {(α, (Bool : Type))} ∧
      GB.dropSlots ((cut (link := heterogeneousLink (C := fun _ : Bool => Type)
        (fun _ => 𝟭 Type)) false).map (moveTargetNot α)) = {(α, (Bool : Type))} := by
  rw [cut_moveSourceNot, cut_moveTargetNot]
  refine ⟨?_, GB.dropSlots_drop α Bool⟩
  erw [GB.dropSlots_comp, GB.dropSlots_base, GB.dropSlots_drop, zero_add]

/-- The move changes the cut even when it keeps the object in the slot. The two sides of one
transfer move of `notBool` drop the same slot `(α, Bool)` on the chain `false`, by
`dropSlots_cut_moveNot`, and their cuts there differ: one drops the negation of the input, the
other the input. `GB.dropGraph` of `para/algebra/GBDropGraph.lean`, which reads the underlying
function, separates them. -/
theorem transferMove_cut_ne_sameObject (α : UID) :
    (cut (link := heterogeneousLink (C := fun _ : Bool => Type) (fun _ => 𝟭 Type)) false).map
        (moveSourceNot α) ≠
      (cut (link := heterogeneousLink (C := fun _ : Bool => Type) (fun _ => 𝟭 Type)) false).map
        (moveTargetNot α) := by
  rw [cut_moveSourceNot, cut_moveTargetNot]
  intro h
  have h' : GB.base.map notBool ≫ GB.drop α (Bool : Type) =
      GB.base.map (𝟙 (Bool : Type)) ≫ GB.drop α Bool := by
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact h
  have := congrArg (fun f : (Bool : Type) ⟶ Bool => f true) (GB.base_comp_drop_injective α h')
  simp [notBool] at this

end CutsDiffer

section Completeness

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {link : ∀ s t : I, C s → C t → Prop}
  {D : Type u'} [Category.{v'} D]

/-- `onChainHom` sends a composite to the composite. -/
theorem onChainHom_comp (s : I) {P P' P'' : C s} (f : P ⟶ P') (g : P' ⟶ P'') :
    onChainHom s (f ≫ g) = onChainHom s f ≫ onChainHom s g := by
  funext i
  by_cases h : i = s
  · subst h
    change _ = onChainHom i f i ≫ onChainHom i g i
    simp [onChainHom_self]
  · change _ = onChainHom s f i ≫ onChainHom s g i
    simp [onChainHom_of_ne _ _ h]

/-- `onChainBase` sends a composite to the composite. -/
theorem onChainBase_comp (s : I) {P P' P'' : C s} (f : P ⟶ P') (g : P' ⟶ P'') :
    onChainBase (link := link) s (f ≫ g) = onChainBase s f ≫ onChainBase s g := by
  rw [onChainBase, onChainHom_comp, baseHom_comp]

/-- The number of transfers of a morphism, the weight of
`para/processing/ScheduleNecessity.lean` that gives every transfer the weight one. -/
def transferCount {X Y : FreeTapedCategory C link} (f : X ⟶ Y) : ℕ :=
  FreeDirectedTapedCategory.weight (fun {_ _} (_ : TapedTransfer link _ _) => (1 : ℕ)) f

/-- The transfer move keeps the number of transfers. -/
theorem TransferMove.transferCount_eq {F : ∀ i, C i ⥤ D} {X Y : FreeTapedCategory C link}
    {f g : X ⟶ Y} (h : TransferMove F f g) : transferCount f = transferCount g := by
  cases h
  simp only [transferCount, FreeDirectedTapedCategory.weight_comp]
  rfl

/-- The closure of the transfer move keeps the number of transfers. -/
theorem TransferMoveCongruence.transferCount_eq {F : ∀ i, C i ⥤ D}
    {X Y : FreeTapedCategory C link} {f g : X ⟶ Y} (h : TransferMoveCongruence F f g) :
    transferCount f = transferCount g := by
  induction h with
  | of h => exact h.transferCount_eq
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ =>
    simp only [transferCount, FreeDirectedTapedCategory.weight_comp] at *
    rw [ih₁, ih₂]
  | tensor _ _ ih₁ ih₂ =>
    simp only [transferCount, FreeDirectedTapedCategory.weight_tensorHom] at *
    rw [ih₁, ih₂]

/-- A transfer from `s` to `t` followed by a transfer back from `t` to `s`. -/
def roundTrip (α β : UID) (s t : I) (P : C s) (Q : C t) (h : link s t P Q)
    (h' : link t s Q P) : (⟨onChain s P⟩ : FreeTapedCategory C link) ⟶ ⟨onChain s P⟩ :=
  transfer α s t P Q h ≫ transfer β t s Q P h'

/-- A round trip has two transfers. -/
theorem transferCount_roundTrip (α β : UID) (s t : I) (P : C s) (Q : C t)
    (h : link s t P Q) (h' : link t s Q P) : transferCount (roundTrip α β s t P Q h h') = 2 :=
  rfl

section RoundTripGlue

variable [MonoidalCategory D] [BraidedCategory D] (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal]

/-- A round trip glues to the identity. -/
theorem roundTrip_glueCongruent (i : I) (l : List I) (hnd : (i :: l).Nodup)
    (hall : ∀ s, s ∈ i :: l) (share : ∀ s t P Q, link s t P Q → ((F s).obj P ≅ (F t).obj Q))
    (hshare : ∀ s t P Q (h : link s t P Q),
      ∃ e : (F s).obj P = (F t).obj Q, (share s t P Q h).hom = eqToHom e)
    (α β : UID) (s t : I) (P : C s) (Q : C t) (h : link s t P Q) (h' : link t s Q P) :
    GlueCongruent (glue F i l hnd hall share) (roundTrip α β s t P Q h h') (𝟙 _) := by
  unfold GlueCongruent roundTrip
  rw [Functor.map_comp, glue_map_transfer, glue_map_transfer, CategoryTheory.Functor.map_id]
  obtain ⟨_, hsh⟩ := hshare s t _ _ h
  obtain ⟨_, hsh'⟩ := hshare t s _ _ h'
  rw [hsh, hsh']
  change ((chainProductChainIso F i l s P (hall s) hnd).hom ≫ _ ≫
    (chainProductChainIso F i l t Q (hall t) hnd).inv) ≫
    (chainProductChainIso F i l t Q (hall t) hnd).hom ≫ _ ≫
    (chainProductChainIso F i l s P (hall s) hnd).inv =
      𝟙 ((chainProduct F i l).obj (onChain s P))
  simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Iso.hom_inv_id]

omit [MonoidalCategory D] [BraidedCategory D] [∀ i, (F i).Monoidal] in
/-- The transfer move alone is not complete for the glue. A round trip and the identity have
the same glue, and the move keeps the number of transfers, which is two for the round trip
and zero for the identity. -/
theorem roundTrip_not_transferMoveCongruence (α β : UID) (s t : I) (P : C s) (Q : C t)
    (h : link s t P Q) (h' : link t s Q P) :
    ¬ TransferMoveCongruence F (roundTrip α β s t P Q h h') (𝟙 _) := fun hc =>
  absurd hc.transferCount_eq (by
    rw [transferCount_roundTrip]
    exact two_ne_zero)

end RoundTripGlue

/-- The family isomorphism $\boxtimes_i (P \otimes P')_{[i = s]} \cong
\boxtimes_i P_{[i = s]} \otimes \boxtimes_i P'_{[i = s]}$, which splits the unit of each
other chain by its left unitor. -/
def onChainTensorIso (s : I) (P P' : C s) :
    onChain s (P ⊗ P') ≅ onChain s P ⊗ onChain s P' :=
  Pi.isoMk fun i =>
    if h : i = s then by
      subst h
      exact eqToIso (onChain_self i _) ≪≫
        tensorIso (eqToIso (onChain_self i P).symm) (eqToIso (onChain_self i P').symm)
    else
      eqToIso (onChain_of_ne _ h) ≪≫ (λ_ (𝟙_ (C i))).symm ≪≫
        tensorIso (eqToIso (onChain_of_ne P h).symm) (eqToIso (onChain_of_ne P' h).symm)

/-- The family with the unit on one chain is the unit family. -/
theorem onChain_unit (s : I) : onChain s (𝟙_ (C s)) = fun i => 𝟙_ (C i) :=
  Function.update_eq_self s _

variable [∀ i, BraidedCategory (C i)]

/-- The relations that the glue of the taped category satisfies, beside the laws of the
taped category, as generators of a congruence. `move` is the transfer move. `rename`
changes the slot of a transfer. `roundTrip` cancels a transfer followed by a transfer back.
`compose` replaces a transfer from `s` to `t` followed by a transfer from `t` to `u` with one
transfer from `s` to `u`. `unit` identifies the transfer of the unit with the identity.
`split` identifies the transfer of a product with the product of the transfers of its
factors. `braid` is the relation of the braided taped category of
`para/algebra/TapedSymmetric.lean`, the naturality of the chainwise braiding at transfers.
The relation takes any chain functors `F`, but `unit` and `split` are meant for identity
functors: for other functors the glue of the two sides compares the unit and tensor
isomorphisms of `F s` and `F t`, which differ in general. -/
inductive GlueGenerator (F : ∀ i, C i ⥤ D) : HomRel (FreeTapedCategory C link)
  | move {X Y : FreeTapedCategory C link} {f g : X ⟶ Y} :
      TransferMove F f g → GlueGenerator F f g
  | rename (α β : UID) (s t : I) (P : C s) (Q : C t) (h : link s t P Q) :
      GlueGenerator F (transfer α s t P Q h) (transfer β s t P Q h)
  | roundTrip (α β : UID) (s t : I) (P : C s) (Q : C t) (h : link s t P Q)
      (h' : link t s Q P) :
      GlueGenerator F (roundTrip α β s t P Q h h') (𝟙 _)
  | compose (α β γ : UID) (s t u : I) (P : C s) (Q : C t) (R : C u) (h : link s t P Q)
      (h' : link t u Q R) (h'' : link s u P R) :
      GlueGenerator F (transfer α s t P Q h ≫ transfer β t u Q R h') (transfer γ s u P R h'')
  | unit (α : UID) (s t : I) (h : link s t (𝟙_ (C s)) (𝟙_ (C t))) :
      GlueGenerator F (transfer α s t (𝟙_ (C s)) (𝟙_ (C t)) h)
        (eqToHom (congrArg FreeDirectedTapedCategory.mk
          ((onChain_unit s).trans (onChain_unit t).symm)))
  | split (α β γ : UID) (s t : I) (P P' : C s) (Q Q' : C t) (h : link s t (P ⊗ P') (Q ⊗ Q'))
      (h₁ : link s t P Q) (h₂ : link s t P' Q') :
      GlueGenerator F (transfer α s t (P ⊗ P') (Q ⊗ Q') h)
        (baseHom (X := ⟨_⟩) (Y := ⟨_⟩ ⊗ ⟨_⟩) (onChainTensorIso s P P').hom ≫
          (transfer β s t P Q h₁ ⊗ₘ transfer γ s t P' Q' h₂) ≫
          baseHom (X := ⟨_⟩ ⊗ ⟨_⟩) (Y := ⟨_⟩) (onChainTensorIso t Q Q').inv)
  | braid {X Y : FreeTapedCategory C link} {f g : X ⟶ Y} :
      NaturalAt FreeDirectedTapedCategory.IsTransfer
        (FreeDirectedTapedCategory.braidingRearrangement C (TapedTransfer link)) f g →
      GlueGenerator F f g

/-- The completeness of the transfer move, as a conjecture. It is stated for the taped
category `Taped I C` over a symmetric monoidal category `C`, whose chains all hold `C` with
the identity functor, and its glue `glueTaped`: two morphisms have the same glue exactly
when the congruence generated by `GlueGenerator` relates them.

The conjecture needs more generators than the move, for three reasons.

- The move keeps the number of transfers, by `TransferMoveCongruence.transferCount_eq`. The
  glue does not: a round trip glues to the identity, by `roundTrip_glueCongruent`, and is not
  related to it by moves, by `roundTrip_not_transferMoveCongruence`. A transfer of the unit,
  a transfer of a product and two transfers in sequence change the count in the same way,
  which `unit`, `split` and `compose` cover.
- The glue forgets the slot name of a transfer, by `glue_map_transfer_slot`, and the cut
  keeps it. `rename` covers this.
- The free taped category is not braided, by `free_taped_not_braided` of
  `para/algebra/TapedSymmetric.lean`, and the glue sends the chainwise braiding to a braiding
  of the target that is natural. `braid` covers this.

The conjecture is stated for `Taped I C` and not for a heterogeneous taped category with any
functors. When a functor $F_i$ is not faithful, or when the target has equations between
images that the chains lack, the glue identifies base morphisms that no relation of the
chains relates, and those identifications are not reorderings. With identity functors, two
glued expressions are morphisms of `C` itself, and "the same unified graph" of the authors'
ruling is equality in `C`. The expected proof normalizes every morphism: transfer every
input to one chain, run the glue there as one base morphism, and transfer every output to
its chain. The normal form depends only on the glue.

The direction from right to left is soundness, and it is proved: `transferMoveComplete_sound`.
Every generator is sound: `TransferMove.glueCongruent` for `move`, `glue_map_transfer_slot` for
`rename`, `roundTrip_glueCongruent` for `roundTrip`, `compose_glueCongruent` for `compose`,
`glueGeneratorUnitSound_taped` for `unit`, `glueGeneratorSplitSound_taped` for `split` and
`braid_glueCongruent` for `braid`. The open content of the conjecture is exactly the direction
from left to right, completeness: the proof that every morphism reaches the normal form by the
generators. -/
def TransferMoveComplete (I : Type w) [DecidableEq I] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] [SymmetricCategory C] (i : I) (l : List I) (hnd : (i :: l).Nodup)
    (hall : ∀ s, s ∈ i :: l) : Prop :=
  ∀ {X Y : Taped I C} (f g : X ⟶ Y),
    GlueCongruent (glueTaped i l hnd hall) f g ↔
      TapedCongruence (GlueGenerator (C := fun _ : I => C) (fun _ => 𝟭 C)) f g

end Completeness

section GeneratorSoundness

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {link : ∀ s t : I, C s → C t → Prop}

/-- The generator `compose` is sound for the glue: two transfers in series, from `s` to `t`
and from `t` to `u`, glue to one wire, as the transfer from `s` to `u` does. The hypothesis
`hshare` states that `share` is an equality of images, as it is for `glueHeterogeneous` and
`glueTaped`. -/
theorem compose_glueCongruent {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    [BraidedCategory D] (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal] (i : I) (l : List I)
    (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l)
    (share : ∀ s t P Q, link s t P Q → ((F s).obj P ≅ (F t).obj Q))
    (hshare : ∀ s t P Q (h : link s t P Q),
      ∃ e : (F s).obj P = (F t).obj Q, (share s t P Q h).hom = eqToHom e)
    (α β γ : UID) (s t u : I) (P : C s) (Q : C t) (R : C u) (h : link s t P Q)
    (h' : link t u Q R) (h'' : link s u P R) :
    GlueCongruent (glue F i l hnd hall share) (transfer α s t P Q h ≫ transfer β t u Q R h')
      (transfer γ s u P R h'') := by
  unfold GlueCongruent
  rw [Functor.map_comp, glue_map_transfer, glue_map_transfer, glue_map_transfer]
  obtain ⟨_, e₁⟩ := hshare s t _ _ h
  obtain ⟨_, e₂⟩ := hshare t u _ _ h'
  obtain ⟨_, e₃⟩ := hshare s u _ _ h''
  rw [e₁, e₂, e₃]
  change ((chainProductChainIso F i l s P (hall s) hnd).hom ≫ _ ≫
    (chainProductChainIso F i l t Q (hall t) hnd).inv) ≫
    (chainProductChainIso F i l t Q (hall t) hnd).hom ≫ _ ≫
    (chainProductChainIso F i l u R (hall u) hnd).inv =
      (chainProductChainIso F i l s P (hall s) hnd).hom ≫ _ ≫
        (chainProductChainIso F i l u R (hall u) hnd).inv
  simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans_assoc]

/-- The generator `braid` is sound for the glue when the target is symmetric and the chain
functors preserve the braiding. The glue factors through the braided taped category
`BraidedTaped`, by `glueSymmetric_spec` of `para/algebra/TapedRearrangement.lean`, and the
quotient identifies the two sides of every instance of the naturality of the chainwise
braiding at transfers. -/
theorem braid_glueCongruent [∀ i, BraidedCategory (C i)] {D : Type u'} [Category.{v'} D]
    [MonoidalCategory D] [SymmetricCategory D] (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal]
    (hF : ∀ i, PreservesBraiding (F i)) (i : I) (l : List I) (hnd : (i :: l).Nodup)
    (hall : ∀ s, s ∈ i :: l) (share : ∀ s t P Q, link s t P Q → ((F s).obj P ≅ (F t).obj Q))
    {X Y : FreeTapedCategory C link} {f g : X ⟶ Y}
    (h : NaturalAt FreeDirectedTapedCategory.IsTransfer
      (FreeDirectedTapedCategory.braidingRearrangement C (TapedTransfer link)) f g) :
    GlueCongruent (glue F i l hnd hall share) f g := by
  have hs := glueSymmetric_spec F hF i l hnd hall share
  unfold GlueCongruent
  rw [← hs, Functor.comp_map, Functor.comp_map]
  congr 1
  exact CategoryTheory.Quotient.sound _ (WhiskerClosure.of h)

/-- The soundness of the generator `unit` for the glue: the transfer of the unit glues to
the identity of the unit family. It fails for chain functors whose unit isomorphisms differ.
`glueGeneratorUnitSound_taped` proves it for identity functors. -/
def GlueGeneratorUnitSound {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    [BraidedCategory D] (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal] (i : I) (l : List I)
    (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l)
    (share : ∀ s t P Q, link s t P Q → ((F s).obj P ≅ (F t).obj Q)) : Prop :=
  ∀ (α : UID) (s t : I) (h : link s t (𝟙_ (C s)) (𝟙_ (C t))),
    GlueCongruent (glue F i l hnd hall share) (transfer α s t (𝟙_ (C s)) (𝟙_ (C t)) h)
      (eqToHom (congrArg FreeDirectedTapedCategory.mk
        ((onChain_unit s).trans (onChain_unit t).symm)))

/-- The soundness of the generator `split` for the glue: the transfer of a product glues as
the product of the transfers of its factors. It fails for chain functors whose tensor
isomorphisms differ. `glueGeneratorSplitSound_taped` proves it for identity functors. -/
def GlueGeneratorSplitSound {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    [BraidedCategory D] (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal] (i : I) (l : List I)
    (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l)
    (share : ∀ s t P Q, link s t P Q → ((F s).obj P ≅ (F t).obj Q)) : Prop :=
  ∀ (α β γ : UID) (s t : I) (P P' : C s) (Q Q' : C t) (h : link s t (P ⊗ P') (Q ⊗ Q'))
    (h₁ : link s t P Q) (h₂ : link s t P' Q'),
    GlueCongruent (glue F i l hnd hall share) (transfer α s t (P ⊗ P') (Q ⊗ Q') h)
      (baseHom (X := ⟨_⟩) (Y := ⟨_⟩ ⊗ ⟨_⟩) (onChainTensorIso s P P').hom ≫
        (transfer β s t P Q h₁ ⊗ₘ transfer γ s t P' Q' h₂) ≫
        baseHom (X := ⟨_⟩ ⊗ ⟨_⟩) (Y := ⟨_⟩) (onChainTensorIso t Q Q').inv)

end GeneratorSoundness

section TapedSoundness

variable {I : Type w} [DecidableEq I] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [SymmetricCategory C] (i : I) (l : List I) (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l)

/-- The direction "related by the generators implies the same glue" of
`TransferMoveComplete`, for the taped category over a symmetric monoidal category. `move`,
`rename`, `roundTrip`, `compose` and `braid` are proved sound here. The soundness of `unit` and
`split` is taken as the hypotheses `hunit` and `hsplit`, `GlueGeneratorUnitSound` and
`GlueGeneratorSplitSound`, which `glueGeneratorUnitSound_taped` and
`glueGeneratorSplitSound_taped` prove. `glueGenerator_glueCongruent_taped` is the statement
with no hypothesis. -/
theorem glueGenerator_glueCongruent
    (hunit : GlueGeneratorUnitSound (C := fun _ : I => C) (link := tapedLink I C)
      (fun _ => 𝟭 C) i l hnd hall (fun _ _ _ _ h => eqToIso h.2))
    (hsplit : GlueGeneratorSplitSound (C := fun _ : I => C) (link := tapedLink I C)
      (fun _ => 𝟭 C) i l hnd hall (fun _ _ _ _ h => eqToIso h.2))
    {X Y : Taped I C} {f g : X ⟶ Y}
    (hfg : TapedCongruence (GlueGenerator (C := fun _ : I => C) (fun _ => 𝟭 C)) f g) :
    GlueCongruent (glueTaped i l hnd hall) f g := by
  have hshare : ∀ s t (P Q : C) (h : tapedLink I C s t P Q),
      ∃ e : (𝟭 C).obj P = (𝟭 C).obj Q, (eqToIso h.2).hom = eqToHom e :=
    fun _ _ _ _ h => ⟨h.2, rfl⟩
  have hmove := @TransferMove.glueCongruent _ _ (fun _ : I => C) _ _ (tapedLink I C) C _ _ _
    (fun _ => 𝟭 C) _ i l hnd hall _ hshare
  have hround := @roundTrip_glueCongruent _ _ (fun _ : I => C) _ _ (tapedLink I C) C _ _ _
    (fun _ => 𝟭 C) _ i l hnd hall _ hshare
  have hcomp := compose_glueCongruent (C := fun _ : I => C) (link := tapedLink I C)
    (fun _ => 𝟭 C) i l hnd hall _ hshare
  have hbraid := @braid_glueCongruent _ _ (fun _ : I => C) _ _ (tapedLink I C) _ C _ _ _
    (fun _ => 𝟭 C) _ (fun _ => PreservesBraiding.id) i l hnd hall (fun _ _ _ _ h => eqToIso h.2)
  refine TapedCongruence.glueCongruent (fun {X Y f g} hr => ?_) hfg
  cases hr with
  | move h => exact hmove h
  | rename α β s t P Q h =>
    exact glue_map_transfer_slot (C := fun _ : I => C) (link := tapedLink I C) _ i l hnd hall _
      α β s t P Q h
  | roundTrip α β s t P Q h h' => exact hround α β s t P Q h h'
  | compose α β γ s t u P Q R h h' h'' => exact hcomp α β γ s t u P Q R h h' h''
  | unit α s t h => exact hunit α s t h
  | split α β γ s t P P' Q Q' h h₁ h₂ => exact hsplit α β γ s t P P' Q Q' h h₁ h₂
  | braid h => exact hbraid h

end TapedSoundness

section TensorCoherence

open Functor.LaxMonoidal Functor.OplaxMonoidal


variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)]
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

/-- A strong monoidal functor sends the splitting of the unit by the left unitor to the left unitor
of the unit of the target, between the unit isomorphisms. -/
theorem unitPiece_tensor_aux {E : Type u} [Category.{v} E] [MonoidalCategory E] (G : E ⥤ D)
    [G.Monoidal] {X Y Z : E} (eX : X = 𝟙_ E) (eY : Y = 𝟙_ E) (eZ : Z = 𝟙_ E) :
    μ G X Y ≫ G.map ((eqToHom eX ⊗ₘ eqToHom eY) ≫ (λ_ (𝟙_ E)).hom ≫ eqToHom eZ.symm) ≫
        (G.mapIso (eqToIso eZ) ≪≫ (Functor.Monoidal.εIso G).symm).hom =
      ((G.mapIso (eqToIso eX) ≪≫ (Functor.Monoidal.εIso G).symm).hom ⊗ₘ
        (G.mapIso (eqToIso eY) ≪≫ (Functor.Monoidal.εIso G).symm).hom) ≫ (λ_ (𝟙_ D)).hom := by
  subst eX eY eZ
  simp only [eqToHom_refl, tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id,
    Iso.trans_hom, Functor.mapIso_hom, eqToIso_refl, Iso.refl_hom,
    Iso.symm_hom, Functor.Monoidal.εIso_inv]
  rw [reassoc_of% (μ_map_leftUnitor G (𝟙_ E)), ← leftUnitor_naturality, tensorHom_def]
  simp

/-- A strong monoidal functor sends a product of identifications of objects to the product of their
images, through its structure morphism. -/
theorem selfPiece_tensor_aux {E : Type u} [Category.{v} E] [MonoidalCategory E] (G : E ⥤ D)
    [G.Monoidal] {X Y Z P P' : E} (eX : X = P) (eY : Y = P') (eZ : Z = P ⊗ P') :
    μ G X Y ≫ G.map ((eqToHom eX ⊗ₘ eqToHom eY) ≫ eqToHom eZ.symm) ≫ (G.mapIso (eqToIso eZ)).hom =
      ((G.mapIso (eqToIso eX)).hom ⊗ₘ (G.mapIso (eqToIso eY)).hom) ≫ μ G P P' := by
  subst eX eY eZ
  simp

variable (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal]

/-- On a chain `i` other than `s`, `onChainTensorIso` joins two units by the left unitor. -/
theorem onChainTensorIso_inv_ne (s : I) (P P' : C s) {i : I} (h : i ≠ s) :
    (onChainTensorIso s P P').inv i =
      (eqToHom (onChain_of_ne P h) ⊗ₘ eqToHom (onChain_of_ne P' h)) ≫
      (λ_ _).hom ≫ eqToHom (onChain_of_ne (P ⊗ P') h).symm := by
  simp [onChainTensorIso, h]

/-- On the chain `s`, `onChainTensorIso` is the identification $(P \otimes P')_{[s = s]} = P_{[s =
s]} \otimes P'_{[s = s]}$. -/
theorem onChainTensorIso_inv_self (s : I) (P P' : C s) :
    (onChainTensorIso s P P').inv s = (eqToHom (onChain_self s P) ⊗ₘ eqToHom (onChain_self s P')) ≫
      eqToHom (onChain_self s (P ⊗ P')).symm := by
  simp [onChainTensorIso]

/-- On a chain `i` other than `s`, the unit isomorphism of `F i` commutes with `onChainTensorIso`.
-/
theorem unitPiece_tensor (i s : I) (P P' : C s) (h : i ≠ s) :
    μ (F i) (onChain s P i) (onChain s P' i) ≫ (F i).map ((onChainTensorIso s P P').inv i) ≫
        ((F i).mapIso (eqToIso (onChain_of_ne (P ⊗ P') h)) ≪≫
          (Functor.Monoidal.εIso (F i)).symm).hom =
      (((F i).mapIso (eqToIso (onChain_of_ne P h)) ≪≫ (Functor.Monoidal.εIso (F i)).symm).hom ⊗ₘ
        ((F i).mapIso (eqToIso (onChain_of_ne P' h)) ≪≫ (Functor.Monoidal.εIso (F i)).symm).hom) ≫
        (λ_ (𝟙_ D)).hom := by
  rw [onChainTensorIso_inv_ne s P P' h]
  exact unitPiece_tensor_aux (F i) _ _ _

/-- On the chain `s`, the identification $P_{[s = s]} = P$ commutes with `onChainTensorIso` and the
structure morphism of `F s`. -/
theorem selfPiece_tensor (s : I) (P P' : C s) :
    μ (F s) (onChain s P s) (onChain s P' s) ≫ (F s).map ((onChainTensorIso s P P').inv s) ≫
        ((F s).mapIso (eqToIso (onChain_self s (P ⊗ P')))).hom =
      (((F s).mapIso (eqToIso (onChain_self s P))).hom ⊗ₘ
        ((F s).mapIso (eqToIso (onChain_self s P'))).hom) ≫ μ (F s) P P' := by
  rw [onChainTensorIso_inv_self s P P']
  exact selfPiece_tensor_aux (F s) _ _ _

/-- Interleaving two products of morphisms into the unit commutes with removing the units by the
left unitor. -/
theorem unit_tensor_step [BraidedCategory D] {A A' B B' : D} (a : A ⟶ 𝟙_ D) (a' : A' ⟶ 𝟙_ D)
    (b : B ⟶ 𝟙_ D) (b' : B' ⟶ 𝟙_ D) :
    tensorμ A B A' B' ≫ (((a ⊗ₘ a') ≫ (λ_ (𝟙_ D)).hom) ⊗ₘ ((b ⊗ₘ b') ≫ (λ_ (𝟙_ D)).hom)) ≫
        (λ_ (𝟙_ D)).hom =
      (((a ⊗ₘ b) ≫ (λ_ (𝟙_ D)).hom) ⊗ₘ ((a' ⊗ₘ b') ≫ (λ_ (𝟙_ D)).hom)) ≫ (λ_ (𝟙_ D)).hom := by
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc,
    ← tensorμ_natural_assoc, Category.assoc]
  congr 1
  conv_rhs => rw [leftUnitor_monoidal]
  simp only [Category.assoc, tensorHom_def, leftUnitor_naturality]

/-- Interleaving a product of morphisms into the unit with a product of morphisms `k` and `k'`
commutes with the left unitors. -/
theorem chain_tensor_step_ne [BraidedCategory D] {A A' B B' X X' R : D} (a : A ⟶ 𝟙_ D)
    (a' : A' ⟶ 𝟙_ D) (k : B ⟶ X) (k' : B' ⟶ X') (m : X ⊗ X' ⟶ R) :
    tensorμ A B A' B' ≫ (((a ⊗ₘ a') ≫ (λ_ (𝟙_ D)).hom) ⊗ₘ ((k ⊗ₘ k') ≫ m)) ≫ (λ_ R).hom =
      (((a ⊗ₘ k) ≫ (λ_ X).hom) ⊗ₘ ((a' ⊗ₘ k') ≫ (λ_ X').hom)) ≫ m := by
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc,
    ← tensorμ_natural_assoc, Category.assoc, leftUnitor_monoidal]
  simp only [Category.assoc, tensorHom_def, leftUnitor_naturality]

/-- Interleaving a product of morphisms `e` and `e'` with a product of morphisms into the unit
commutes with the right unitors. -/
theorem chain_tensor_step_eq [BraidedCategory D] {A A' B B' X X' R : D} (e : A ⟶ X)
    (e' : A' ⟶ X') (u : B ⟶ 𝟙_ D) (u' : B' ⟶ 𝟙_ D) (m : X ⊗ X' ⟶ R) :
    tensorμ A B A' B' ≫ (((e ⊗ₘ e') ≫ m) ⊗ₘ ((u ⊗ₘ u') ≫ (λ_ (𝟙_ D)).hom)) ≫ (ρ_ R).hom =
      (((e ⊗ₘ u) ≫ (ρ_ X).hom) ⊗ₘ ((e' ⊗ₘ u') ≫ (ρ_ X').hom)) ≫ m := by
  rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc,
    ← tensorμ_natural_assoc, Category.assoc, rightUnitor_monoidal]
  simp only [Category.assoc, tensorHom_def', rightUnitor_naturality, whisker_exchange_assoc]

/-- The step of the induction on the list of chains for `chainProductUnitIso_tensor`. -/
theorem unit_tensor_step' [BraidedCategory D] {A A' B B' A₂ B₂ A₃ B₃ : D} (m₁ : A ⊗ A' ⟶ A₂)
    (m₂ : B ⊗ B' ⟶ B₂) (x : A₂ ⟶ A₃) (y : B₂ ⟶ B₃) (p : A₃ ⟶ 𝟙_ D) (u : B₃ ⟶ 𝟙_ D)
    (a : A ⟶ 𝟙_ D) (a' : A' ⟶ 𝟙_ D) (b : B ⟶ 𝟙_ D) (b' : B' ⟶ 𝟙_ D)
    (hx : m₁ ≫ x ≫ p = (a ⊗ₘ a') ≫ (λ_ (𝟙_ D)).hom)
    (hy : m₂ ≫ y ≫ u = (b ⊗ₘ b') ≫ (λ_ (𝟙_ D)).hom) :
    (tensorμ A B A' B' ≫ (m₁ ⊗ₘ m₂)) ≫ (x ⊗ₘ y) ≫ ((p ⊗ₘ u) ≫ (λ_ (𝟙_ D)).hom) =
      (((a ⊗ₘ b) ≫ (λ_ (𝟙_ D)).hom) ⊗ₘ ((a' ⊗ₘ b') ≫ (λ_ (𝟙_ D)).hom)) ≫ (λ_ (𝟙_ D)).hom := by
  rw [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.assoc, Category.assoc, hx, hy]
  exact unit_tensor_step a a' b b'

/-- The step of the induction on the list of chains for `chainProductChainIso_tensor` when the first
chain holds the unit. -/
theorem chain_tensor_step_ne' [BraidedCategory D] {A A' B B' A₂ B₂ A₃ B₃ X X' R : D}
    (m₁ : A ⊗ A' ⟶ A₂) (m₂ : B ⊗ B' ⟶ B₂) (x : A₂ ⟶ A₃) (y : B₂ ⟶ B₃) (p : A₃ ⟶ 𝟙_ D)
    (c : B₃ ⟶ R) (a : A ⟶ 𝟙_ D) (a' : A' ⟶ 𝟙_ D) (k : B ⟶ X) (k' : B' ⟶ X')
    (m : X ⊗ X' ⟶ R)
    (hx : m₁ ≫ x ≫ p = (a ⊗ₘ a') ≫ (λ_ (𝟙_ D)).hom) (hy : m₂ ≫ y ≫ c = (k ⊗ₘ k') ≫ m) :
    (tensorμ A B A' B' ≫ (m₁ ⊗ₘ m₂)) ≫ (x ⊗ₘ y) ≫ ((p ⊗ₘ c) ≫ (λ_ R).hom) =
      (((a ⊗ₘ k) ≫ (λ_ X).hom) ⊗ₘ ((a' ⊗ₘ k') ≫ (λ_ X').hom)) ≫ m := by
  rw [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.assoc, Category.assoc, hx, hy]
  exact chain_tensor_step_ne a a' k k' m

/-- The step of the induction on the list of chains for `chainProductChainIso_tensor` when the first
chain holds the object. -/
theorem chain_tensor_step_eq' [BraidedCategory D] {A A' B B' A₂ B₂ A₃ B₃ X X' R : D}
    (m₁ : A ⊗ A' ⟶ A₂) (m₂ : B ⊗ B' ⟶ B₂) (x : A₂ ⟶ A₃) (y : B₂ ⟶ B₃) (c : A₃ ⟶ R)
    (u : B₃ ⟶ 𝟙_ D) (e : A ⟶ X) (e' : A' ⟶ X') (b : B ⟶ 𝟙_ D) (b' : B' ⟶ 𝟙_ D)
    (m : X ⊗ X' ⟶ R)
    (hx : m₁ ≫ x ≫ c = (e ⊗ₘ e') ≫ m) (hy : m₂ ≫ y ≫ u = (b ⊗ₘ b') ≫ (λ_ (𝟙_ D)).hom) :
    (tensorμ A B A' B' ≫ (m₁ ⊗ₘ m₂)) ≫ (x ⊗ₘ y) ≫ ((c ⊗ₘ u) ≫ (ρ_ R).hom) =
      (((e ⊗ₘ b) ≫ (ρ_ X).hom) ⊗ₘ ((e' ⊗ₘ b') ≫ (ρ_ X').hom)) ≫ m := by
  rw [Category.assoc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
    Category.assoc, Category.assoc, hx, hy]
  exact chain_tensor_step_eq e e' b b' m

/-- `chainProductUnitIso` is monoidal: removing the units of the product of two families that hold
`P` and `P'` on a chain that is not listed is removing the units of each family and joining the two
units. -/
theorem chainProductUnitIso_tensor [BraidedCategory D] : ∀ (i : I) (l : List I) (s : I) (P P' : C s)
    (hs : s ∉ i :: l),
    μ (chainProduct F i l) (onChain s P) (onChain s P') ≫
        (chainProduct F i l).map (onChainTensorIso s P P').inv ≫
        (chainProductUnitIso F i l s (P ⊗ P') hs).hom =
      ((chainProductUnitIso F i l s P hs).hom ⊗ₘ (chainProductUnitIso F i l s P' hs).hom) ≫
        (λ_ (𝟙_ D)).hom
  | i, [], s, P, P', hs => by
      rw [chainProduct_nil_μ, chainProduct_nil_map]
      exact unitPiece_tensor F i s P P' (fun h => hs (h ▸ List.mem_singleton_self i))
  | i, j :: l, s, P, P', hs => by
      have h : i ≠ s := fun h => hs (h ▸ List.mem_cons_self)
      have ih := chainProductUnitIso_tensor j l s P P' (fun h => hs (List.mem_cons_of_mem i h))
      rw [chainProduct_cons_μ, chainProduct_map_cons]
      exact unit_tensor_step' _ _ _ _ _ _ _ _ _ _ (unitPiece_tensor F i s P P' h) ih

/-- `chainProductChainIso` is monoidal: the family that holds $P \otimes P'$ on the chain `s` is
sent to $F_s(P \otimes P')$ as the product of the families that hold `P` and `P'` is sent to $F_s(P)
\otimes F_s(P')$, through the structure morphisms of the product of the chains and of `F s`. -/
theorem chainProductChainIso_tensor [BraidedCategory D] : ∀ (i : I) (l : List I) (s : I)
    (P P' : C s) (hs : s ∈ i :: l) (hnd : (i :: l).Nodup),
    μ (chainProduct F i l) (onChain s P) (onChain s P') ≫
        (chainProduct F i l).map (onChainTensorIso s P P').inv ≫
        (chainProductChainIso F i l s (P ⊗ P') hs hnd).hom =
      ((chainProductChainIso F i l s P hs hnd).hom ⊗ₘ
        (chainProductChainIso F i l s P' hs hnd).hom) ≫ μ (F s) P P'
  | i, [], s, P, P', hs, hnd => by
      obtain rfl := List.mem_singleton.mp hs
      rw [chainProduct_nil_μ, chainProduct_nil_map]
      exact selfPiece_tensor F s P P'
  | i, j :: l, s, P, P', hs, hnd => by
      rw [chainProduct_cons_μ, chainProduct_map_cons]
      by_cases h : s = i
      · subst h
        simp only [chainProductChainIso, dite_true]
        exact chain_tensor_step_eq' _ _ _ _ _ _ _ _ _ _ _ (selfPiece_tensor F s P P')
          (chainProductUnitIso_tensor F j l s P P' (List.nodup_cons.mp hnd).1)
      · simp only [chainProductChainIso, h, dite_false]
        exact chain_tensor_step_ne' _ _ _ _ _ _ _ _ _ _ _
          (unitPiece_tensor F i s P P' (Ne.symm h))
          (chainProductChainIso_tensor j l s P P' ((List.mem_cons.mp hs).resolve_left h)
            (List.nodup_cons.mp hnd).2)

omit [DecidableEq I] in
/-- The unit morphism of the product of one chain is that of its functor. -/
theorem chainProduct_nil_η [BraidedCategory D] (i : I) : η (chainProduct F i []) = η (F i) := by
  change η (Pi.eval C i ⋙ F i) = _
  simp only [Functor.comp_obj, comp_η, Pi.η_def]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

omit [DecidableEq I] in
/-- The unit morphism of the product of the chains `i :: j :: l` joins the unit morphisms of `F i`
and of the product of `j :: l`. -/
theorem chainProduct_cons_η [BraidedCategory D] (i j : I) (l : List I) :
    η (chainProduct F i (j :: l)) = (η (F i) ⊗ₘ η (chainProduct F j l)) ≫ (λ_ (𝟙_ D)).hom := by
  change η ((Pi.eval C i ⋙ F i).prod' (chainProduct F j l) ⋙ tensor D) = _
  simp only [Functor.comp_obj, Functor.prod'_obj, tensor_obj, comp_η, prodMonoidal_tensorUnit,
    tensor_map, Functor.prod'_η_fst, Pi.η_def, Functor.prod'_η_snd, tensor_η]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- The step of the induction for `chainProductUnitIso_unit`. -/
theorem unit_step_ne {A B X Y : D} (x : A ⟶ 𝟙_ D) (y : B ⟶ 𝟙_ D) (a : A ⟶ X) (b : B ⟶ Y)
    (η₁ : X ⟶ 𝟙_ D) (η₂ : Y ⟶ 𝟙_ D) (hx : x = a ≫ η₁) (hy : y = b ≫ η₂) :
    (x ⊗ₘ y) ≫ (λ_ (𝟙_ D)).hom = (a ⊗ₘ b) ≫ (η₁ ⊗ₘ η₂) ≫ (λ_ (𝟙_ D)).hom := by
  rw [hx, hy, tensorHom_comp_tensorHom_assoc]

/-- The step of the induction for `chainProductChainIso_unit` when the first chain holds the object.
-/
theorem chain_unit_step_eq {A B X Y : D} (x : A ⟶ X) (y : B ⟶ 𝟙_ D) (b : B ⟶ Y)
    (η₁ : X ⟶ 𝟙_ D) (η₂ : Y ⟶ 𝟙_ D) (hy : y = b ≫ η₂) :
    ((x ⊗ₘ y) ≫ (ρ_ X).hom) ≫ η₁ = (x ⊗ₘ b) ≫ (η₁ ⊗ₘ η₂) ≫ (λ_ (𝟙_ D)).hom := by
  have e : (x ≫ η₁ ⊗ₘ b ≫ η₂) = (x ⊗ₘ b ≫ η₂) ≫ (η₁ ⊗ₘ 𝟙 _) := by
    rw [tensorHom_comp_tensorHom, Category.comp_id]
  rw [hy, tensorHom_comp_tensorHom_assoc, e, Category.assoc, Category.assoc,
    tensorHom_id, unitors_equal, rightUnitor_naturality]

/-- The step of the induction for `chainProductChainIso_unit` when the first chain holds the unit.
-/
theorem chain_unit_step_ne {A B X Y R : D} (x : A ⟶ 𝟙_ D) (k : B ⟶ R) (a : A ⟶ X) (b : B ⟶ Y)
    (η₁ : X ⟶ 𝟙_ D) (η₂ : Y ⟶ 𝟙_ D) (η₃ : R ⟶ 𝟙_ D) (hx : x = a ≫ η₁)
    (hk : k ≫ η₃ = b ≫ η₂) :
    ((x ⊗ₘ k) ≫ (λ_ R).hom) ≫ η₃ = (a ⊗ₘ b) ≫ (η₁ ⊗ₘ η₂) ≫ (λ_ (𝟙_ D)).hom := by
  rw [Category.assoc, ← leftUnitor_naturality, ← Category.assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom, Category.comp_id, hx, hk, tensorHom_comp_tensorHom_assoc]

/-- On the family of units, `chainProductUnitIso` is the unit morphism of the product of the chains.
-/
theorem chainProductUnitIso_unit [BraidedCategory D] : ∀ (i : I) (l : List I) (s : I)
    (hs : s ∉ i :: l),
    (chainProductUnitIso F i l s (𝟙_ (C s)) hs).hom =
      (chainProduct F i l).map (eqToHom (onChain_unit s)) ≫ η (chainProduct F i l)
  | i, [], s, hs => by
      rw [chainProduct_nil_η, chainProduct_nil_map, CategoryTheory.Functor.eqToHom_proj]
      rfl
  | i, j :: l, s, hs => by
      have ih := chainProductUnitIso_unit j l s (fun h => hs (List.mem_cons_of_mem i h))
      rw [chainProduct_cons_η, chainProduct_map_cons, CategoryTheory.Functor.eqToHom_proj]
      exact unit_step_ne _ _ _ _ _ _ rfl ih

/-- On the family of units, `chainProductChainIso` followed by the unit morphism of `F s` is the
unit morphism of the product of the chains. It does not depend on the chain `s`. -/
theorem chainProductChainIso_unit [BraidedCategory D] : ∀ (i : I) (l : List I) (s : I)
    (hs : s ∈ i :: l) (hnd : (i :: l).Nodup),
    (chainProductChainIso F i l s (𝟙_ (C s)) hs hnd).hom ≫ η (F s) =
      (chainProduct F i l).map (eqToHom (onChain_unit s)) ≫ η (chainProduct F i l)
  | i, [], s, hs, hnd => by
      obtain rfl := List.mem_singleton.mp hs
      rw [chainProduct_nil_η, chainProduct_nil_map, CategoryTheory.Functor.eqToHom_proj]
      rfl
  | i, j :: l, s, hs, hnd => by
      rw [chainProduct_cons_η, chainProduct_map_cons, CategoryTheory.Functor.eqToHom_proj]
      by_cases h : s = i
      · subst h
        have hu := chainProductUnitIso_unit F j l s (List.nodup_cons.mp hnd).1
        simp only [chainProductChainIso, dite_true]
        exact chain_unit_step_eq _ _ _ _ _ hu
      · have ih := chainProductChainIso_unit j l s ((List.mem_cons.mp hs).resolve_left h)
          (List.nodup_cons.mp hnd).2
        simp only [chainProductChainIso, h, dite_false]
        exact chain_unit_step_ne _ _ _ _ _ _ _ rfl ih

/-- `chainProductChainIso_tensor`, solved for `chainProductChainIso` of the product. -/
theorem chainProductChainIso_tensor_hom [BraidedCategory D] (i : I) (l : List I) (s : I)
    (P P' : C s) (hs : s ∈ i :: l) (hnd : (i :: l).Nodup) :
    (chainProductChainIso F i l s (P ⊗ P') hs hnd).hom =
      (chainProduct F i l).map (onChainTensorIso s P P').hom ≫
        δ (chainProduct F i l) (onChain s P) (onChain s P') ≫
        ((chainProductChainIso F i l s P hs hnd).hom ⊗ₘ
          (chainProductChainIso F i l s P' hs hnd).hom) ≫ μ (F s) P P' := by
  rw [← chainProductChainIso_tensor, Functor.Monoidal.δ_μ_assoc, ← Functor.map_comp_assoc,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- `chainProductChainIso_tensor`, solved for the inverse of `chainProductChainIso` of the product.
-/
theorem chainProductChainIso_tensor_inv [BraidedCategory D] (i : I) (l : List I) (s : I)
    (P P' : C s) (hs : s ∈ i :: l) (hnd : (i :: l).Nodup) :
    (chainProductChainIso F i l s (P ⊗ P') hs hnd).inv =
      δ (F s) P P' ≫ ((chainProductChainIso F i l s P hs hnd).inv ⊗ₘ
          (chainProductChainIso F i l s P' hs hnd).inv) ≫
        μ (chainProduct F i l) (onChain s P) (onChain s P') ≫
        (chainProduct F i l).map (onChainTensorIso s P P').inv := by
  rw [← cancel_epi (chainProductChainIso F i l s (P ⊗ P') hs hnd).hom, Iso.hom_inv_id,
    chainProductChainIso_tensor_hom]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom_assoc,
    Iso.hom_inv_id, tensorHom_id, id_whiskerRight, Category.id_comp, Functor.Monoidal.δ_μ_assoc]
  rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]

end TensorCoherence

section TapedGeneratorSoundness

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {I : Type w} [DecidableEq I] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] (i : I) (l : List I) (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l)

/-- `chainProductChainIso_unit` for identity functors. -/
theorem chainProductChainIso_unit_id (s : I) :
    (chainProductChainIso (C := fun _ : I => C) (fun _ => 𝟭 C) i l s (𝟙_ C) (hall s) hnd).hom =
      (chainProduct (C := fun _ : I => C) (fun _ => 𝟭 C) i l).map
          (eqToHom (onChain_unit (C := fun _ : I => C) s)) ≫
        η (chainProduct (C := fun _ : I => C) (fun _ => 𝟭 C) i l) := by
  have := chainProductChainIso_unit (C := fun _ : I => C) (fun _ => 𝟭 C) i l s (hall s) hnd
  simpa using this

/-- The generator `unit` is sound for the glue of the taped category, whose chains hold one braided
category with the identity functor: the transfer of the unit glues to the identity. The proof is
`chainProductChainIso_unit`: on the family of units, the isomorphism that removes the units of the
other chains does not depend on the chain. -/
theorem glueGeneratorUnitSound_taped :
    GlueGeneratorUnitSound (C := fun _ : I => C) (link := tapedLink I C) (fun _ => 𝟭 C) i l hnd
      hall (fun _ _ _ _ h => eqToIso h.2) := by
  intro α s t h
  unfold GlueCongruent
  rw [glue_map_transfer, eqToHom_map]
  simp only [eqToIso.hom, eqToHom_refl, Category.id_comp]
  refine (Iso.comp_inv_eq _).mpr ?_
  rw [chainProductChainIso_unit_id, chainProductChainIso_unit_id, eqToHom_map, eqToHom_map]
  erw [eqToHom_trans_assoc]

local notation "cp" => chainProduct (C := fun _ : I => C) (fun _ => 𝟭 C) i l
local notation "K" => fun (s : I) (P : C) =>
  chainProductChainIso (C := fun _ : I => C) (fun _ => 𝟭 C) i l s P (hall s) hnd

/-- The generator `split` is sound for the glue of the taped category: the transfer of a product
glues as the product of the transfers of its factors. The proof is `chainProductChainIso_tensor`,
the monoidality of the isomorphism that removes the units of the other chains. -/
theorem glueGeneratorSplitSound_taped :
    GlueGeneratorSplitSound (C := fun _ : I => C) (link := tapedLink I C) (fun _ => 𝟭 C) i l hnd
      hall (fun _ _ _ _ h => eqToIso h.2) := by
  intro α β γ s t P P' Q Q' h h₁ h₂
  obtain ⟨hst, rfl⟩ := h₁
  obtain ⟨_, rfl⟩ := h₂
  unfold GlueCongruent
  rw [Functor.map_comp, Functor.map_comp]
  erw [lift_map_tensorHom]
  change (K s (P ⊗ P')).hom ≫ 𝟙 _ ≫ (K t (P ⊗ P')).inv =
    (cp).map (onChainTensorIso (C := fun _ : I => C) s P P').hom ≫
      (δ cp (onChain (C := fun _ : I => C) s P) (onChain (C := fun _ : I => C) s P') ≫
        (((K s P).hom ≫ 𝟙 _ ≫ (K t P).inv) ⊗ₘ ((K s P').hom ≫ 𝟙 _ ≫ (K t P').inv)) ≫
        μ cp (onChain (C := fun _ : I => C) t P) (onChain (C := fun _ : I => C) t P')) ≫
      (cp).map (onChainTensorIso (C := fun _ : I => C) t P P').inv
  rw [chainProductChainIso_tensor_hom, chainProductChainIso_tensor_inv]
  simp


end TapedGeneratorSoundness

section TapedCompleteSound

variable {I : Type w} [DecidableEq I] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [SymmetricCategory C] (i : I) (l : List I) (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l)

/-- The direction "related by the generators implies the same glue" of `TransferMoveComplete`,
with no hypothesis: all seven generators of `GlueGenerator` are sound for the glue of the taped
category over a symmetric monoidal category. -/
theorem glueGenerator_glueCongruent_taped {X Y : Taped I C} {f g : X ⟶ Y}
    (hfg : TapedCongruence (GlueGenerator (C := fun _ : I => C) (fun _ => 𝟭 C)) f g) :
    GlueCongruent (glueTaped i l hnd hall) f g :=
  glueGenerator_glueCongruent i l hnd hall (glueGeneratorUnitSound_taped i l hnd hall)
    (glueGeneratorSplitSound_taped i l hnd hall) hfg

/-- The soundness half of `TransferMoveComplete`, the direction from right to left. The open
content of the conjecture is exactly the other direction, completeness. -/
theorem transferMoveComplete_sound {X Y : Taped I C} (f g : X ⟶ Y)
    (hfg : TapedCongruence (GlueGenerator (C := fun _ : I => C) (fun _ => 𝟭 C)) f g) :
    GlueCongruent (glueTaped i l hnd hall) f g :=
  glueGenerator_glueCongruent_taped i l hnd hall hfg

end TapedCompleteSound


section Fragment

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  [BraidedCategory D] (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal]

omit [MonoidalCategory D] [BraidedCategory D] [∀ i, (F i).Monoidal] in
/-- The normal form of an expression of the shape
$(g \text{ on } s) \mathbin{;} \tau^\alpha \mathbin{;} (k \text{ on } t)$: every morphism
moved to the receiving chain, after the transfer. One transfer move carries the expression
to its normal form. -/
theorem transferMove_normalForm (α : UID) (s t : I) {P P' : C s} {Q Q' Q'' : C t}
    (h : (F s).obj P = (F t).obj Q) (h' : (F s).obj P' = (F t).obj Q') (g : P ⟶ P')
    (g_t : Q ⟶ Q') (hg : SameImage F h h' g g_t) (k : Q' ⟶ Q'') :
    TransferMoveCongruence F
      (onChainBase s g ≫ HeterogeneousTaped.transfer F α P' Q' h' ≫ onChainBase t k)
      (HeterogeneousTaped.transfer F α P Q h ≫ onChainBase t (g_t ≫ k)) := by
  rw [onChainBase_comp, ← Category.assoc, ← Category.assoc]
  exact (TapedCongruence.of (TransferMove.heterogeneous F α s t h h' g g_t hg)).comp
    (TapedCongruence.refl _)

/-- The glue of a normal form. -/
theorem glue_map_normalForm (i : I) (l : List I) (hnd : (i :: l).Nodup)
    (hall : ∀ s, s ∈ i :: l) (α : UID) (s t : I) {P : C s} {Q Q'' : C t}
    (h : (F s).obj P = (F t).obj Q) (k : Q ⟶ Q'') :
    (glueHeterogeneous F i l hnd hall).map
        (HeterogeneousTaped.transfer F α P Q h ≫ onChainBase t k) =
      (chainProductChainIso F i l s P (hall s) hnd).hom ≫ eqToHom h ≫ (F t).map k ≫
        (chainProductChainIso F i l t Q'' (hall t) hnd).inv :=
  glue_map_transfer_onChainBase F i l hnd hall _ α s t h k

/-- Completeness of the transfer move for the expressions of the shape
$(g \text{ on } s) \mathbin{;} \tau^\alpha \mathbin{;} (k \text{ on } t)$ of the heterogeneous
taped category, with one slot `α` and one source object `P`. Two such expressions have the
same glue exactly when a finite sequence of transfer moves relates them. The hypotheses are
that `F t` is faithful and that every morphism of `C s` out of `P` exists on the chain `t`,
`hlift`. Both hold for the taped category, whose functors are identities, by
`glueCongruent_iff_transferMoveCongruence_id`. -/
theorem glueCongruent_iff_transferMoveCongruence (i : I) (l : List I) (hnd : (i :: l).Nodup)
    (hall : ∀ s, s ∈ i :: l) (α : UID) (s t : I) [(F t).Faithful] {P : C s} {Q : C t}
    (h : (F s).obj P = (F t).obj Q)
    (hlift : ∀ {P' : C s} {Q' : C t} (h' : (F s).obj P' = (F t).obj Q') (g : P ⟶ P'),
      ∃ g_t : Q ⟶ Q', SameImage F h h' g g_t)
    {P₁ P₂ : C s} {Q₁ Q₂ Q'' : C t} (h₁ : (F s).obj P₁ = (F t).obj Q₁)
    (h₂ : (F s).obj P₂ = (F t).obj Q₂) (g₁ : P ⟶ P₁) (k₁ : Q₁ ⟶ Q'') (g₂ : P ⟶ P₂)
    (k₂ : Q₂ ⟶ Q'') :
    GlueCongruent (glueHeterogeneous F i l hnd hall)
        (onChainBase s g₁ ≫ HeterogeneousTaped.transfer F α P₁ Q₁ h₁ ≫ onChainBase t k₁)
        (onChainBase s g₂ ≫ HeterogeneousTaped.transfer F α P₂ Q₂ h₂ ≫ onChainBase t k₂) ↔
      TransferMoveCongruence F
        (onChainBase s g₁ ≫ HeterogeneousTaped.transfer F α P₁ Q₁ h₁ ≫ onChainBase t k₁)
        (onChainBase s g₂ ≫ HeterogeneousTaped.transfer F α P₂ Q₂ h₂ ≫ onChainBase t k₂) := by
  refine ⟨fun hglue => ?_, TransferMoveCongruence.glueCongruent_heterogeneous F i l hnd hall⟩
  obtain ⟨g_t₁, hg₁⟩ := hlift h₁ g₁
  obtain ⟨g_t₂, hg₂⟩ := hlift h₂ g₂
  have n₁ := transferMove_normalForm F α s t h h₁ g₁ g_t₁ hg₁ k₁
  have n₂ := transferMove_normalForm F α s t h h₂ g₂ g_t₂ hg₂ k₂
  have hn : GlueCongruent (glueHeterogeneous F i l hnd hall)
      (HeterogeneousTaped.transfer F α P Q h ≫ onChainBase t (g_t₁ ≫ k₁))
      (HeterogeneousTaped.transfer F α P Q h ≫ onChainBase t (g_t₂ ≫ k₂)) :=
    ((TransferMoveCongruence.glueCongruent_heterogeneous F i l hnd hall n₁).symm.trans
      hglue).trans (TransferMoveCongruence.glueCongruent_heterogeneous F i l hnd hall n₂)
  have hn' : (chainProductChainIso F i l s P (hall s) hnd).hom ≫ eqToHom h ≫
      (F t).map (g_t₁ ≫ k₁) ≫ (chainProductChainIso F i l t Q'' (hall t) hnd).inv =
      (chainProductChainIso F i l s P (hall s) hnd).hom ≫ eqToHom h ≫
      (F t).map (g_t₂ ≫ k₂) ≫ (chainProductChainIso F i l t Q'' (hall t) hnd).inv := by
    unfold GlueCongruent at hn
    rw [glue_map_normalForm, glue_map_normalForm] at hn
    exact hn
  rw [cancel_epi, cancel_epi, cancel_mono] at hn'
  have hk : g_t₁ ≫ k₁ = g_t₂ ≫ k₂ := (F t).map_injective hn'
  rw [hk] at n₁
  exact n₁.trans n₂.symm

/-- Completeness of the transfer move for the expressions of the shape
$(g \text{ on } s) \mathbin{;} \tau^\alpha \mathbin{;} (k \text{ on } t)$ when every chain
holds one category `C` with the identity functor. -/
theorem glueCongruent_iff_transferMoveCongruence_id {E : Type u} [Category.{v} E]
    [MonoidalCategory E] [BraidedCategory E] (i : I) (l : List I) (hnd : (i :: l).Nodup)
    (hall : ∀ s, s ∈ i :: l) (α : UID) (s t : I) {P P₁ P₂ Q'' : E} (g₁ : P ⟶ P₁)
    (k₁ : P₁ ⟶ Q'') (g₂ : P ⟶ P₂) (k₂ : P₂ ⟶ Q'') :
    GlueCongruent (glueHeterogeneous (C := fun _ : I => E) (fun _ => 𝟭 E) i l hnd hall)
        (onChainBase (C := fun _ : I => E) s g₁ ≫
          HeterogeneousTaped.transfer (C := fun _ : I => E) (fun _ => 𝟭 E) α (s := s) (t := t)
            P₁ P₁ rfl ≫ onChainBase (C := fun _ : I => E) t k₁)
        (onChainBase (C := fun _ : I => E) s g₂ ≫
          HeterogeneousTaped.transfer (C := fun _ : I => E) (fun _ => 𝟭 E) α (s := s) (t := t)
            P₂ P₂ rfl ≫ onChainBase (C := fun _ : I => E) t k₂) ↔
      TransferMoveCongruence (fun _ : I => 𝟭 E)
        (onChainBase (C := fun _ : I => E) s g₁ ≫
          HeterogeneousTaped.transfer (C := fun _ : I => E) (fun _ => 𝟭 E) α (s := s) (t := t)
            P₁ P₁ rfl ≫ onChainBase (C := fun _ : I => E) t k₁)
        (onChainBase (C := fun _ : I => E) s g₂ ≫
          HeterogeneousTaped.transfer (C := fun _ : I => E) (fun _ => 𝟭 E) α (s := s) (t := t)
            P₂ P₂ rfl ≫ onChainBase (C := fun _ : I => E) t k₂) :=
  glueCongruent_iff_transferMoveCongruence (C := fun _ : I => E) (fun _ => 𝟭 E) i l hnd hall
    α s t (P := P) (Q := P) rfl
    (fun {P'} {Q'} h' g => ⟨g ≫ eqToHom h', by simp [SameImage]⟩) rfl rfl g₁ k₁ g₂ k₂

end Fragment

end FreeTapedCategory

end LeanNCD
