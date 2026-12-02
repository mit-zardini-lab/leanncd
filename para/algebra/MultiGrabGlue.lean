/-
Written by Claude Opus 5.5, effort default, 2026-11-26.
-/
import Mathlib.CategoryTheory.CopyDiscardCategory.Deterministic
import para.data_structure.MultiGrab
import para.algebra.Glue
import para.algebra.GlueCongruent
import para.algebra.OuterBroadcast
import para.algebra.TransferMove

/-!
# The glue of the multi-grab transfer

This file glues the free multi-grab category of `para/data_structure/MultiGrab.lean` into a
copy-discard target, following the authors' ruling of 2026-11-26 that several grabs of one
name are a copy at the drop followed by several grabs
(the project notes, Copying and Saving in the Taped Category.md`). The target is
a `CopyDiscardCategory`, the weakest class of Mathlib with a copy and a deletion on every
object. The copy need not be natural, so a Markov target with randomness is covered, and a
cartesian target is the case `CartesianCopyDiscard.ofCartesianMonoidalCategory`.

* `glueMultiGrab` is built with the lift principle. A base morphism is glued as by `glue`
  of `para/algebra/Glue.lean`. A multi-grab transfer is glued as the drop, the copy of the
  value in the slot once for each grab, and the placement of each copy at the position of
  its chain (`grabWire`).
* `glueMultiGrab_zero`: the transfer with no grab glues to the deletion of the dropped
  value. `glueMultiGrab_one`: the transfer with one grab glues as the transfer of the paper.
  `embed_comp_glueMultiGrab` and `toMultiGrab_comp_glue`: the glue restricted along the
  embedding of the free taped category is the glue of `para/algebra/Glue.lean`.
* `multiGrab_two_glueCongruent_grab_copy`: on one grabbing chain, two grabs of one name are
  congruent over the glue to one grab followed by a copy on that chain, so reading 2 of the
  ruling covers reading 1. `multiGrab_glueCongruent_copy_transfers`: grabs on two chains are
  congruent to a copy on the chain of the drop followed by two transfers with their own
  names.
* `glueCongruent_copy_before_iff`: a morphism followed by the multi-grab transfer is
  congruent to two copies of the morphism followed by two transfers exactly when the glue of
  the morphism commutes with the copy. `glueCongruent_copy_before_of_deterministic` is the
  case of a `Deterministic` glue.
* `multiGrab_one_discard_glueCongruent` and `multiGrab_cons_discard_glueCongruent`: deleting
  a grabbed value gives the transfer with one grab fewer, which generalises the relation of
  `MarkovTaped` in `para/algebra/TapedMarkov.lean`.

The congruences take, as a hypothesis, a morphism of the chains whose glue is the copy or the
deletion, between the isomorphisms `chainProductChainIso` that remove the units of the other
chains.
`chainCopy` is the intended copy, the copy of the chain category on one chain and the identity
of the unit elsewhere. `glueMultiGrab_map_chainCopy` proves that it glues to the copy when the
functor of its chain preserves the copy, and `multiGrab_two_glueCongruent_grab_chainCopy` and
`multiGrab_glueCongruent_chainCopy_transfers` state the two readings with it, with no free
morphism. `MultiGrabMoveCongruence.glueCongruent_chainCopy` is the closure of the move with
these copies.

* `MultiGrabMove` is the transfer move of the multi-grab category. Its case `single` is the
  move of `para/algebra/TransferMove.lean` for one grab, and its cases `grabCopy` and
  `copyTransfers` move a copy, a morphism that changes the number of wires, through the slot.
  `MultiGrabMove.glueCongruent` proves it sound, and `MultiGrabMoveCongruence.glueCongruent`
  proves its closure sound. `multiGrab_two_glueCongruent_grab_copy` and
  `multiGrab_glueCongruent_copy_transfers` are its instances `grabCopy` and `copyTransfers`.
  `para/algebra/TransferMoveMultiGrab.lean` shows that the embedding of the free taped category
  carries the move of `TransferMove.lean` into `MultiGrabMove`.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory ComonObj

universe w v u v' u'

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)]
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [CopyDiscardCategory D]
variable {link : ∀ s t : I, C s → C t → Prop}

namespace FreeMultiGrabCategory

open FreeDirectedTapedCategory Functor.LaxMonoidal Functor.OplaxMonoidal

section Glue

variable (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal] (i : I) (l : List I)
  (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l)
  (share : ∀ s t P Q, link s t P Q → ((F s).obj P ≅ (F t).obj Q))

/-- The glue of one grab: `share` identifies the dropped object with the grabbed one, and
the grabbed object is placed at the position of its chain. -/
def grabWireOne {s : I} {P : C s} (g : GrabSite link s P) :
    (F s).obj P ⟶ (chainProduct F i l).obj (onChain g.chain g.obj) :=
  (share s g.chain P g.obj g.permit).hom ≫
    (chainProductChainIso F i l g.chain g.obj (hall _) hnd).inv

/-- The glue of the grabs of a multi-grab transfer, from the value $F_s(P)$ in the slot:
the deletion for no grab, the placement of the value for one grab, and the copy
$\Delta_{F_s(P)}$ followed by the first grab beside the others for more. The copy is of the
value in the slot, after it was computed, so every grab reads one value. -/
def grabWire {s : I} {P : C s} :
    (grabs : List (GrabSite link s P)) →
      ((F s).obj P ⟶ (chainProduct F i l).obj (grabFamily grabs))
  | [] => ε[(F s).obj P] ≫ Functor.LaxMonoidal.ε (chainProduct F i l)
  | [g] => grabWireOne F i l hnd hall share g
  | g :: h :: grabs => Δ[(F s).obj P] ≫
      (grabWireOne F i l hnd hall share g ⊗ₘ grabWire (h :: grabs)) ≫
        μ (chainProduct F i l) _ _

/-- The glue of the free multi-grab category. A base morphism is glued as by `glue`. The
multi-grab transfer of `P` on `s` finds the dropped value at the position of `s`, copies it
once for each grab and places each copy at the position of its chain: drop, then copy, then
grabs. -/
def glueMultiGrab : FreeMultiGrabCategory C link ⥤ D :=
  lift (chainProduct F i l) (fun _ s P grabs =>
    (chainProductChainIso F i l s P (hall s) hnd).hom ≫ grabWire F i l hnd hall share grabs)

instance : (glueMultiGrab F i l hnd hall share).Monoidal := lift_monoidal _ _

theorem glueMultiGrab_map_base {X Y : ∀ i, C i} (f : X ⟶ Y) :
    (glueMultiGrab F i l hnd hall share).map
        (base.map f : (⟨X⟩ : FreeMultiGrabCategory C link) ⟶ ⟨Y⟩) =
      (chainProduct F i l).map f := rfl

theorem glueMultiGrab_map_multiGrab (α : UID) (s : I) (P : C s)
    (grabs : List (GrabSite link s P)) :
    (glueMultiGrab F i l hnd hall share).map (multiGrab α s P grabs) =
      (chainProductChainIso F i l s P (hall s) hnd).hom ≫ grabWire F i l hnd hall share grabs :=
  rfl

/-- The multi-grab transfer with no grab glues to the deletion of the dropped value
$F_s(P)$, between the isomorphism that removes the units of the other chains and the unit
of the product of the chains. -/
theorem glueMultiGrab_zero (α : UID) (s : I) (P : C s) :
    (glueMultiGrab F i l hnd hall share).map (multiGrab α s P []) =
      (chainProductChainIso F i l s P (hall s) hnd).hom ≫ ε[(F s).obj P] ≫
        Functor.LaxMonoidal.ε (chainProduct F i l) := rfl

/-- The multi-grab transfer with one grab glues as `glue` glues the transfer of the paper. -/
theorem glueMultiGrab_one (α : UID) (s : I) (P : C s) (g : GrabSite link s P) :
    (glueMultiGrab F i l hnd hall share).map (multiGrab α s P [g]) =
      (glue F i l hnd hall share).map
        (FreeTapedCategory.transfer α s g.chain P g.obj g.permit) := rfl

theorem embed_map_tensorHom {X Y X' Y' : FreeTapedCategory C link} (f : X ⟶ Y)
    (g : X' ⟶ Y') : embed.map (f ⊗ₘ g) = (embed.map f ⊗ₘ embed.map g) := by
  exact (FreeTapedCategory.lift_map_tensorHom _ _ f g).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- The glue of the free multi-grab category, restricted along the embedding of the free
taped category, is the glue of the free taped category. -/
theorem embed_comp_glueMultiGrab :
    embed ⋙ glueMultiGrab F i l hnd hall share = glue F i l hnd hall share := by
  refine FreeTapedCategory.functor_ext (fun _ => rfl) (fun f => ?_) (fun α s t P Q h => ?_)
    (fun f g hf hg => ?_)
  · exact (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)
  · exact (Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)
  · erw [Category.id_comp, Category.comp_id] at hf hg ⊢
    rw [Functor.comp_map] at hf hg ⊢
    rw [embed_map_tensorHom]
    refine (lift_map_tensorHom _ _ _ _).trans ?_
    erw [hf, hg]
    exact (FreeTapedCategory.lift_map_tensorHom _ _ f g).symm

end Glue

/-- The copy is natural with respect to a morphism `eqToHom e`. -/
@[reassoc]
theorem eqToHom_copy {X Y : D} (e : X = Y) :
    eqToHom e ≫ Δ[Y] = Δ[X] ≫ (eqToHom e ⊗ₘ eqToHom e) := by
  subst e
  simp

/-- The deletion is natural with respect to a morphism `eqToHom e`. -/
@[reassoc]
theorem eqToHom_discard {X Y : D} (e : X = Y) : eqToHom e ≫ ε[Y] = ε[X] := by
  subst e
  simp

section Heterogeneous

variable (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal] (i : I) (l : List I)
  (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l)

/-- The glue of the heterogeneous taped category with multi-grab transfers, in which a grab
reads the dropped value through the equality $F_s(P) = F_t(Q)$. -/
abbrev glueMultiGrabHeterogeneous : MultiGrabTaped F ⥤ D :=
  glueMultiGrab F i l hnd hall (fun _ _ _ _ h => eqToIso h)

/-- The glue of the heterogeneous taped category with multi-grab transfers, restricted along
`HeterogeneousTaped.toMultiGrab`, is `glueHeterogeneous`. -/
theorem toMultiGrab_comp_glue :
    HeterogeneousTaped.toMultiGrab F ⋙ glueMultiGrabHeterogeneous F i l hnd hall =
      glueHeterogeneous F i l hnd hall :=
  embed_comp_glueMultiGrab F i l hnd hall _

local notation "K" => chainProductChainIso F i l

/-- The morphisms that the glue of the heterogeneous taped category with multi-grab transfers
sends to the copy $\Delta_{F_t(Q)}$ of the object `Q` of the chain `t`, between the
isomorphisms that place `Q` at the position of `t`. -/
def GlueCopy {t : I} (Q : C t)
    (c : (⟨onChain t Q⟩ : MultiGrabTaped F) ⟶ ⟨onChain t Q⟩ ⊗ ⟨onChain t Q⟩) : Prop :=
  (glueMultiGrabHeterogeneous F i l hnd hall).map c =
    (K t Q (hall t) hnd).hom ≫ Δ[(F t).obj Q] ≫
      ((K t Q (hall t) hnd).inv ⊗ₘ (K t Q (hall t) hnd).inv) ≫
      Functor.LaxMonoidal.μ (chainProduct F i l) _ _

variable {F} in
/-- The transfer move of the multi-grab category, the symbolic rule of the authors' ruling of
2026-11-26 for a transfer with several grabs. A morphism of the target that is realised on the
chain of the drop and on the grabbing chains may run on either side of the slot. The relation
takes a predicate `IsCopy` that names the morphisms of the chains that count as copies.

- `single` is the move of `para/algebra/TransferMove.lean` for a transfer with one grab: `g_s`
  on the chain `s` before the drop and `g_t` on the chain `t` after the grab, with one image
  in the target.
- `grabCopy` moves a copy through a transfer with one grab, which changes the number of wires:
  two grabs of one name on the chain `t` are one grab followed by a copy `c` on `t`.
- `copyTransfers` moves a copy on the chain of the drop through the slot: grabs of one name on
  the chains `t` and `u` are a copy `c` on `s` followed by two transfers with their own
  names. -/
inductive MultiGrabMove (IsCopy : ∀ {t : I} (Q : C t),
      ((⟨onChain t Q⟩ : MultiGrabTaped F) ⟶ ⟨onChain t Q⟩ ⊗ ⟨onChain t Q⟩) → Prop) :
    HomRel (MultiGrabTaped F)
  | single (α : UID) (s t : I) {P P' : C s} {Q Q' : C t} (h : heterogeneousLink F s t P Q)
      (h' : heterogeneousLink F s t P' Q') (g_s : P ⟶ P') (g_t : Q ⟶ Q')
      (hg : (F s).map g_s = eqToHom h ≫ (F t).map g_t ≫ eqToHom h'.symm) :
      MultiGrabMove IsCopy
        ((base.map (onChainHom s g_s) : (⟨onChain s P⟩ : MultiGrabTaped F) ⟶ ⟨onChain s P'⟩) ≫
          multiGrab α s P' [⟨t, Q', h'⟩])
        (multiGrab α s P [⟨t, Q, h⟩] ≫
          (base.map (onChainHom t g_t) : (⟨onChain t Q⟩ : MultiGrabTaped F) ⟶ ⟨onChain t Q'⟩))
  | grabCopy (α : UID) (s t : I) (P : C s) (Q : C t) (h : heterogeneousLink F s t P Q)
      (c : (⟨onChain t Q⟩ : MultiGrabTaped F) ⟶ ⟨onChain t Q⟩ ⊗ ⟨onChain t Q⟩) (hc : IsCopy Q c) :
      MultiGrabMove IsCopy (multiGrab α s P [⟨t, Q, h⟩, ⟨t, Q, h⟩])
        (multiGrab α s P [⟨t, Q, h⟩] ≫ c)
  | copyTransfers (α β γ : UID) (s t u : I) (P : C s) (Q : C t) (R : C u)
      (ht : heterogeneousLink F s t P Q) (hu : heterogeneousLink F s u P R)
      (c : (⟨onChain s P⟩ : MultiGrabTaped F) ⟶ ⟨onChain s P⟩ ⊗ ⟨onChain s P⟩) (hc : IsCopy P c) :
      MultiGrabMove IsCopy (multiGrab α s P [⟨t, Q, ht⟩, ⟨u, R, hu⟩])
        (c ≫ (multiGrab β s P [⟨t, Q, ht⟩] ⊗ₘ multiGrab γ s P [⟨u, R, hu⟩]))

/-- The inverse of `chainProductChainIso` is natural in the object on its chain. -/
theorem chainProductChainIso_inv_naturality (s : I) {P P' : C s} (g : P ⟶ P') :
    (K s P (hall s) hnd).inv ≫ (chainProduct F i l).map (onChainHom s g) =
      (F s).map g ≫ (K s P' (hall s) hnd).inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact chainProductChainIso_onChainHom F i l s g (hall s) hnd

/-- The transfer move of the multi-grab category is sound for the glue when every morphism
named a copy glues to the copy. The case `single` is the naturality of the isomorphisms that
remove the units of the other chains. The cases `grabCopy` and `copyTransfers` hold because
the glue of a transfer with two grabs copies the value in the slot. -/
theorem MultiGrabMove.glueCongruent {X Y : MultiGrabTaped F} {f g : X ⟶ Y}
    (hfg : MultiGrabMove (GlueCopy F i l hnd hall) f g) :
    GlueCongruent (glueMultiGrabHeterogeneous F i l hnd hall) f g := by
  cases hfg with
  | single α s t h h' g_s g_t hg =>
    unfold GlueCongruent
    erw [Functor.map_comp, Functor.map_comp]
    change (chainProduct F i l).map (onChainHom s g_s) ≫ (K s _ (hall s) hnd).hom ≫
        eqToHom h' ≫ (K t _ (hall t) hnd).inv =
      ((K s _ (hall s) hnd).hom ≫ eqToHom h ≫ (K t _ (hall t) hnd).inv) ≫
        (chainProduct F i l).map (onChainHom t g_t)
    rw [reassoc_of% (chainProductChainIso_onChainHom F i l s g_s (hall s) hnd), hg]
    simp only [Category.assoc, chainProductChainIso_inv_naturality]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  | grabCopy α s t P Q h c hc =>
    unfold GlueCongruent
    refine Eq.trans ?_ (Functor.map_comp _ _ _).symm
    erw [show (glueMultiGrabHeterogeneous F i l hnd hall).map c = _ from hc]
    change (K s P (hall s) hnd).hom ≫ Δ[_] ≫
        ((eqToHom (show (F s).obj P = (F t).obj Q from h) ≫ (K t Q (hall t) hnd).inv) ⊗ₘ
        (eqToHom (show (F s).obj P = (F t).obj Q from h) ≫ (K t Q (hall t) hnd).inv)) ≫
        Functor.LaxMonoidal.μ (chainProduct F i l) (onChain t Q) (onChain t Q) =
      ((K s P (hall s) hnd).hom ≫ eqToHom (show (F s).obj P = (F t).obj Q from h) ≫
        (K t Q (hall t) hnd).inv) ≫ _
    simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_copy_assoc,
      tensorHom_comp_tensorHom_assoc]
  | copyTransfers α β γ s t u P Q R ht hu c hc =>
    unfold GlueCongruent
    refine Eq.trans ?_ (Functor.map_comp _ _ _).symm
    erw [show (glueMultiGrabHeterogeneous F i l hnd hall).map c = _ from hc, lift_map_tensorHom]
    change (K s P (hall s) hnd).hom ≫ Δ[_] ≫
        ((eqToHom (show (F s).obj P = (F t).obj Q from ht) ≫ (K t Q (hall t) hnd).inv) ⊗ₘ
        (eqToHom (show (F s).obj P = (F u).obj R from hu) ≫ (K u R (hall u) hnd).inv)) ≫
        Functor.LaxMonoidal.μ (chainProduct F i l) (onChain t Q) (onChain u R) =
      ((K s P (hall s) hnd).hom ≫ Δ[(F s).obj P] ≫
          ((K s P (hall s) hnd).inv ⊗ₘ (K s P (hall s) hnd).inv) ≫
          Functor.LaxMonoidal.μ (chainProduct F i l) (onChain s P) (onChain s P)) ≫
        Functor.OplaxMonoidal.δ (chainProduct F i l) (onChain s P) (onChain s P) ≫
        (((K s P (hall s) hnd).hom ≫ eqToHom (show (F s).obj P = (F t).obj Q from ht) ≫
          (K t Q (hall t) hnd).inv) ⊗ₘ
        ((K s P (hall s) hnd).hom ≫ eqToHom (show (F s).obj P = (F u).obj R from hu) ≫
          (K u R (hall u) hnd).inv)) ≫
        Functor.LaxMonoidal.μ (chainProduct F i l) (onChain t Q) (onChain u R)
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_comp_tensorHom_assoc,
      Iso.inv_hom_id_assoc]

/-- The transfer move of the multi-grab category is sound for the glue for every predicate
`IsCopy` whose morphisms glue to the copy. -/
theorem MultiGrabMove.glueCongruent_of {IsCopy : ∀ {t : I} (Q : C t),
      ((⟨onChain t Q⟩ : MultiGrabTaped F) ⟶ ⟨onChain t Q⟩ ⊗ ⟨onChain t Q⟩) → Prop}
    (hcopy : ∀ {t : I} (Q : C t) c, IsCopy Q c → GlueCopy F i l hnd hall Q c)
    {X Y : MultiGrabTaped F} {f g : X ⟶ Y} (hfg : MultiGrabMove IsCopy f g) :
    GlueCongruent (glueMultiGrabHeterogeneous F i l hnd hall) f g := by
  refine MultiGrabMove.glueCongruent F i l hnd hall ?_
  cases hfg with
  | single α s t h h' g_s g_t hg => exact .single α s t h h' g_s g_t hg
  | grabCopy α s t P Q h c hc => exact .grabCopy α s t P Q h c (hcopy Q c hc)
  | copyTransfers α β γ s t u P Q R ht hu c hc =>
    exact .copyTransfers α β γ s t u P Q R ht hu c (hcopy P c hc)

variable {F} in
/-- The closure of the transfer move of the multi-grab category under composition, the
monoidal product, symmetry and transitivity. -/
abbrev MultiGrabMoveCongruence (IsCopy : ∀ {t : I} (Q : C t),
      ((⟨onChain t Q⟩ : MultiGrabTaped F) ⟶ ⟨onChain t Q⟩ ⊗ ⟨onChain t Q⟩) → Prop) :
    HomRel (MultiGrabTaped F) :=
  MonoidalCongruence (MultiGrabMove IsCopy)

/-- The closure of the transfer move of the multi-grab category is sound for the glue when
every morphism named a copy glues to the copy. -/
theorem MultiGrabMoveCongruence.glueCongruent {IsCopy : ∀ {t : I} (Q : C t),
      ((⟨onChain t Q⟩ : MultiGrabTaped F) ⟶ ⟨onChain t Q⟩ ⊗ ⟨onChain t Q⟩) → Prop}
    (hcopy : ∀ {t : I} (Q : C t) c, IsCopy Q c → GlueCopy F i l hnd hall Q c)
    {X Y : MultiGrabTaped F} {f g : X ⟶ Y} (hfg : MultiGrabMoveCongruence @IsCopy f g) :
    GlueCongruent (glueMultiGrabHeterogeneous F i l hnd hall) f g :=
  MonoidalCongruence.glueCongruent (MultiGrabMove.glueCongruent_of F i l hnd hall hcopy) hfg

/-- Several grabs of one name on one chain are a single grab followed by a copy on that
chain (the project notes, Copying and Saving in the Taped Category.md`, section
"Several grabs of one name", reading 2 covers reading 1). The multi-grab transfer of `P` on
`s` with two grabs of `Q` on `t` is congruent over the glue to the transfer with one grab
followed by a morphism `c` on the chain `t` whose glue is the copy $\Delta_{F_t(Q)}$,
between the isomorphisms that place `Q` at the position of `t`. The base morphism of the
chainwise copy, `chainCopy`, is such a `c` when `F t` preserves the copy, by
`glueMultiGrab_map_chainCopy`, and `multiGrab_two_glueCongruent_grab_chainCopy` is the statement
for it. The statement is the transfer
move of the ruling of 2026-11-26 applied to the copy: the copy built into the multi-grab
transfer, on the side of the drop, moves through the transfer onto the grabbing chain. -/
theorem multiGrab_two_glueCongruent_grab_copy (α : UID) (s t : I) (P : C s) (Q : C t)
    (h : heterogeneousLink F s t P Q)
    (c : (⟨onChain t Q⟩ : MultiGrabTaped F) ⟶ ⟨onChain t Q⟩ ⊗ ⟨onChain t Q⟩)
    (hc : (glueMultiGrabHeterogeneous F i l hnd hall).map c =
      (K t Q (hall t) hnd).hom ≫ Δ[(F t).obj Q] ≫
        ((K t Q (hall t) hnd).inv ⊗ₘ (K t Q (hall t) hnd).inv) ≫
        Functor.LaxMonoidal.μ (chainProduct F i l) _ _) :
    GlueCongruent (glueMultiGrabHeterogeneous F i l hnd hall)
      (multiGrab α s P [⟨t, Q, h⟩, ⟨t, Q, h⟩])
      (multiGrab α s P [⟨t, Q, h⟩] ≫ c) :=
  MultiGrabMove.glueCongruent F i l hnd hall (MultiGrabMove.grabCopy α s t P Q h c hc)

/-- Grabs of one name on two chains are a copy on the chain of the drop followed by two
single transfers with their own slot names, which is the form the paper can write. The
multi-grab transfer of `P` on `s` with grabs of `Q` on `t` and of `R` on `u` is congruent
over the glue to a morphism `c` on the chain `s` whose glue is the copy
$\Delta_{F_s(P)}$, followed by the transfers of the slots `β` and `γ`, side by side.

The form with one name asks less. It needs one slot and one name, and it needs no copy on
the chain `s`: the copy is taken in the target, in the slot, after the value was computed.
A chain whose category has no copy, or whose copy the functor of the chain does not
preserve, can still drop a value that several chains grab. -/
theorem multiGrab_glueCongruent_copy_transfers (α β γ : UID) (s t u : I) (P : C s)
    (Q : C t) (R : C u) (ht : heterogeneousLink F s t P Q)
    (hu : heterogeneousLink F s u P R)
    (c : (⟨onChain s P⟩ : MultiGrabTaped F) ⟶ ⟨onChain s P⟩ ⊗ ⟨onChain s P⟩)
    (hc : (glueMultiGrabHeterogeneous F i l hnd hall).map c =
      (K s P (hall s) hnd).hom ≫ Δ[(F s).obj P] ≫
        ((K s P (hall s) hnd).inv ⊗ₘ (K s P (hall s) hnd).inv) ≫
        Functor.LaxMonoidal.μ (chainProduct F i l) _ _) :
    GlueCongruent (glueMultiGrabHeterogeneous F i l hnd hall)
      (multiGrab α s P [⟨t, Q, ht⟩, ⟨u, R, hu⟩])
      (c ≫ (multiGrab β s P [⟨t, Q, ht⟩] ⊗ₘ multiGrab γ s P [⟨u, R, hu⟩])) :=
  MultiGrabMove.glueCongruent F i l hnd hall
    (MultiGrabMove.copyTransfers α β γ s t u P Q R ht hu c hc)

/-- The glue of a family of morphisms `g` from `P'` on the chain `s` to `P` on `s`, read as a
morphism $F_s(P') \to F_s(P)$ between the isomorphisms that remove the units of the other
chains. -/
def chainGlue (s : I) {P' P : C s} (g : onChain s P' ⟶ onChain s P) :
    (F s).obj P' ⟶ (F s).obj P :=
  (K s P' (hall s) hnd).inv ≫ (chainProduct F i l).map g ≫ (K s P (hall s) hnd).hom

/-- Sampling once and copying differs from sampling twice, and the difference is the
naturality of the copy. Let `g` be a morphism on the chain `s` followed by the multi-grab
transfer of its result to the chains `t` and `u`: the value is computed once, and both grabs
read it. Its glue equals the glue of the expression that copies the input of `g` on `s`,
runs `g` on each copy, and transfers each result with a slot of its own, exactly when the
glue of `g` commutes with the copy, $\tilde g \mathbin{;} \Delta =
\Delta \mathbin{;} (\tilde g \otimes \tilde g)$. In a Markov target this is the
copy half of `Deterministic`, and it fails for a morphism that samples. The two expressions
are therefore congruent in a cartesian target and are not congruent in general. This is the
formal content of the authors' remark of 2026-11-26 that the structural properties come from
the copy not being natural, before any algebra of randomness. -/
theorem glueCongruent_copy_before_iff (α β γ : UID) (s t u : I) {P' P : C s}
    (g : onChain s P' ⟶ onChain s P) (Q : C t) (R : C u) (ht : heterogeneousLink F s t P Q)
    (hu : heterogeneousLink F s u P R)
    (c : (⟨onChain s P'⟩ : MultiGrabTaped F) ⟶ ⟨onChain s P'⟩ ⊗ ⟨onChain s P'⟩)
    (hc : (glueMultiGrabHeterogeneous F i l hnd hall).map c =
      (K s P' (hall s) hnd).hom ≫ Δ[(F s).obj P'] ≫
        ((K s P' (hall s) hnd).inv ⊗ₘ (K s P' (hall s) hnd).inv) ≫
        Functor.LaxMonoidal.μ (chainProduct F i l) _ _) :
    GlueCongruent (glueMultiGrabHeterogeneous F i l hnd hall)
        ((base.map g : (⟨onChain s P'⟩ : MultiGrabTaped F) ⟶ ⟨onChain s P⟩) ≫
          multiGrab α s P [⟨t, Q, ht⟩, ⟨u, R, hu⟩])
        (c ≫ ((base.map g : (⟨onChain s P'⟩ : MultiGrabTaped F) ⟶ ⟨onChain s P⟩) ⊗ₘ
          (base.map g : (⟨onChain s P'⟩ : MultiGrabTaped F) ⟶ ⟨onChain s P⟩)) ≫
          (multiGrab β s P [⟨t, Q, ht⟩] ⊗ₘ multiGrab γ s P [⟨u, R, hu⟩])) ↔
      chainGlue F i l hnd hall s g ≫ Δ[(F s).obj P] =
        Δ[(F s).obj P'] ≫
          (chainGlue F i l hnd hall s g ⊗ₘ chainGlue F i l hnd hall s g) := by
  let W := ((eqToHom (show (F s).obj P = (F t).obj Q from ht) ≫ (K t Q (hall t) hnd).inv) ⊗ₘ
      (eqToHom (show (F s).obj P = (F u).obj R from hu) ≫ (K u R (hall u) hnd).inv)) ≫
    Functor.LaxMonoidal.μ (chainProduct F i l) (onChain t Q) (onChain u R)
  have hL : (glueMultiGrabHeterogeneous F i l hnd hall).map
      ((base.map g : (⟨onChain s P'⟩ : MultiGrabTaped F) ⟶ ⟨onChain s P⟩) ≫
          multiGrab α s P [⟨t, Q, ht⟩, ⟨u, R, hu⟩]) =
      (K s P' (hall s) hnd).hom ≫ (chainGlue F i l hnd hall s g ≫ Δ[(F s).obj P]) ≫ W := by
    refine (Functor.map_comp _ _ _).trans ?_
    change (chainProduct F i l).map g ≫ (K s P (hall s) hnd).hom ≫ Δ[(F s).obj P] ≫ W = _
    simp only [chainGlue, Category.assoc, Iso.hom_inv_id_assoc]
  have hR : (glueMultiGrabHeterogeneous F i l hnd hall).map
      (c ≫ ((base.map g : (⟨onChain s P'⟩ : MultiGrabTaped F) ⟶ ⟨onChain s P⟩) ⊗ₘ
          (base.map g : (⟨onChain s P'⟩ : MultiGrabTaped F) ⟶ ⟨onChain s P⟩)) ≫
          (multiGrab β s P [⟨t, Q, ht⟩] ⊗ₘ multiGrab γ s P [⟨u, R, hu⟩])) =
      (K s P' (hall s) hnd).hom ≫
        (Δ[(F s).obj P'] ≫
          (chainGlue F i l hnd hall s g ⊗ₘ chainGlue F i l hnd hall s g)) ≫ W := by
    refine (Functor.map_comp _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) (Functor.map_comp _ _ _)).trans ?_
    erw [hc, lift_map_tensorHom, lift_map_tensorHom]
    change ((K s P' (hall s) hnd).hom ≫ Δ[(F s).obj P'] ≫
        ((K s P' (hall s) hnd).inv ⊗ₘ (K s P' (hall s) hnd).inv) ≫
        Functor.LaxMonoidal.μ (chainProduct F i l) (onChain s P') (onChain s P')) ≫
      (Functor.OplaxMonoidal.δ (chainProduct F i l) (onChain s P') (onChain s P') ≫
        ((chainProduct F i l).map g ⊗ₘ (chainProduct F i l).map g) ≫
        Functor.LaxMonoidal.μ (chainProduct F i l) (onChain s P) (onChain s P)) ≫
      Functor.OplaxMonoidal.δ (chainProduct F i l) (onChain s P) (onChain s P) ≫
        (((K s P (hall s) hnd).hom ≫ eqToHom (show (F s).obj P = (F t).obj Q from ht) ≫
          (K t Q (hall t) hnd).inv) ⊗ₘ
        ((K s P (hall s) hnd).hom ≫ eqToHom (show (F s).obj P = (F u).obj R from hu) ≫
          (K u R (hall u) hnd).inv)) ≫
      Functor.LaxMonoidal.μ (chainProduct F i l) (onChain t Q) (onChain u R) = _
    simp only [chainGlue, W, Category.assoc, Functor.Monoidal.μ_δ_assoc,
      tensorHom_comp_tensorHom_assoc]
  unfold GlueCongruent
  erw [hL, hR]
  exact (cancel_epi (K s P' (hall s) hnd).hom).trans (cancel_mono W)

/-- When the glue of `g` is deterministic, as every morphism of a cartesian target is,
sampling once and copying is congruent to sampling twice. -/
theorem glueCongruent_copy_before_of_deterministic (α β γ : UID) (s t u : I) {P' P : C s}
    (g : onChain s P' ⟶ onChain s P) [Deterministic (chainGlue F i l hnd hall s g)] (Q : C t)
    (R : C u) (ht : heterogeneousLink F s t P Q) (hu : heterogeneousLink F s u P R)
    (c : (⟨onChain s P'⟩ : MultiGrabTaped F) ⟶ ⟨onChain s P'⟩ ⊗ ⟨onChain s P'⟩)
    (hc : (glueMultiGrabHeterogeneous F i l hnd hall).map c =
      (K s P' (hall s) hnd).hom ≫ Δ[(F s).obj P'] ≫
        ((K s P' (hall s) hnd).inv ⊗ₘ (K s P' (hall s) hnd).inv) ≫
        Functor.LaxMonoidal.μ (chainProduct F i l) _ _) :
    GlueCongruent (glueMultiGrabHeterogeneous F i l hnd hall)
        ((base.map g : (⟨onChain s P'⟩ : MultiGrabTaped F) ⟶ ⟨onChain s P⟩) ≫
          multiGrab α s P [⟨t, Q, ht⟩, ⟨u, R, hu⟩])
        (c ≫ ((base.map g : (⟨onChain s P'⟩ : MultiGrabTaped F) ⟶ ⟨onChain s P⟩) ⊗ₘ
          (base.map g : (⟨onChain s P'⟩ : MultiGrabTaped F) ⟶ ⟨onChain s P⟩)) ≫
          (multiGrab β s P [⟨t, Q, ht⟩] ⊗ₘ multiGrab γ s P [⟨u, R, hu⟩])) :=
  (glueCongruent_copy_before_iff F i l hnd hall α β γ s t u g Q R ht hu c hc).2
    (Deterministic.copy_natural _)

/-- The Markov relation of the multi-grab transfer for its last grab: the transfer with one
grab, followed by a morphism `d` whose glue is the deletion of the grabbed value, is
congruent to the transfer with no grab. -/
theorem multiGrab_one_discard_glueCongruent (α : UID) (s t : I) (P : C s) (Q : C t)
    (h : heterogeneousLink F s t P Q)
    (d : (⟨onChain t Q⟩ : MultiGrabTaped F) ⟶ 𝟙_ (MultiGrabTaped F))
    (hd : (glueMultiGrabHeterogeneous F i l hnd hall).map d =
      (K t Q (hall t) hnd).hom ≫ ε[(F t).obj Q] ≫
        Functor.LaxMonoidal.ε (chainProduct F i l)) :
    GlueCongruent (glueMultiGrabHeterogeneous F i l hnd hall)
      (multiGrab α s P [⟨t, Q, h⟩] ≫ d) (multiGrab α s P []) := by
  unfold GlueCongruent
  refine (Functor.map_comp _ _ _).trans ?_
  erw [hd]
  change ((K s P (hall s) hnd).hom ≫ eqToHom (show (F s).obj P = (F t).obj Q from h) ≫
      (K t Q (hall t) hnd).inv) ≫ (K t Q (hall t) hnd).hom ≫ ε[(F t).obj Q] ≫
        Functor.LaxMonoidal.ε (chainProduct F i l) =
    (K s P (hall s) hnd).hom ≫ ε[(F s).obj P] ≫ Functor.LaxMonoidal.ε (chainProduct F i l)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_discard_assoc]

/-- The Markov relation of the multi-grab transfer for its first grab: the transfer with
the grabs `g :: h :: grabs`, followed by a morphism `d` whose glue is the deletion of the
value grabbed by `g` and by the left unitor, is congruent to the transfer with the grabs
`h :: grabs`. It generalises the relation of `MarkovTaped`
(`para/algebra/TapedMarkov.lean`), a transfer followed by the deletion is the deletion,
which is the case of one grab and `multiGrab_one_discard_glueCongruent`. -/
theorem multiGrab_cons_discard_glueCongruent (α : UID) (s : I) (P : C s)
    (g h : GrabSite (heterogeneousLink F) s P) (grabs : List (GrabSite (heterogeneousLink F) s P))
    (d : (⟨onChain g.chain g.obj⟩ : MultiGrabTaped F) ⟶ 𝟙_ (MultiGrabTaped F))
    (hd : (glueMultiGrabHeterogeneous F i l hnd hall).map d =
      (K g.chain g.obj (hall _) hnd).hom ≫ ε[(F g.chain).obj g.obj] ≫
        Functor.LaxMonoidal.ε (chainProduct F i l)) :
    GlueCongruent (glueMultiGrabHeterogeneous F i l hnd hall)
      (multiGrab α s P (g :: h :: grabs) ≫
        (d ▷ (⟨grabFamily (h :: grabs)⟩ : MultiGrabTaped F)) ≫ (λ_ _).hom)
      (multiGrab α s P (h :: grabs)) := by
  unfold GlueCongruent
  refine (Functor.map_comp _ _ _).trans ?_
  erw [Functor.map_comp, Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_leftUnitor, hd]
  change ((K s P (hall s) hnd).hom ≫ Δ[(F s).obj P] ≫
      ((eqToHom (show (F s).obj P = (F g.chain).obj g.obj from g.permit) ≫
        (K g.chain g.obj (hall _) hnd).inv) ⊗ₘ
        grabWire (link := heterogeneousLink F) F i l hnd hall
          (fun _ _ _ _ h => eqToIso h) (h :: grabs)) ≫
      Functor.LaxMonoidal.μ (chainProduct F i l) (onChain g.chain g.obj)
        (grabFamily (h :: grabs))) ≫
    (Functor.OplaxMonoidal.δ (chainProduct F i l) (onChain g.chain g.obj)
        (grabFamily (h :: grabs)) ≫
      ((K g.chain g.obj (hall _) hnd).hom ≫ ε[(F g.chain).obj g.obj] ≫
        Functor.LaxMonoidal.ε (chainProduct F i l)) ▷ _ ≫
      Functor.LaxMonoidal.μ (chainProduct F i l) (𝟙_ _) (grabFamily (h :: grabs))) ≫
    Functor.OplaxMonoidal.δ (chainProduct F i l) (𝟙_ _) (grabFamily (h :: grabs)) ≫
      Functor.OplaxMonoidal.η (chainProduct F i l) ▷ _ ≫ (λ_ _).hom =
    (K s P (hall s) hnd).hom ≫ grabWire (link := heterogeneousLink F) F i l hnd hall
          (fun _ _ _ _ h => eqToIso h) (h :: grabs)
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, comp_whiskerRight,
    Functor.Monoidal.whiskerRight_ε_η_assoc]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, tensorHom_def]
  rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, eqToHom_discard,
    ComonObj.counit_comul_assoc, id_whiskerLeft]
  simp

/-- The copy on the chain `t`: the base morphism that is the copy $\Delta_Q$ of the chain
category on the chain `t` and the splitting of the unit by the left unitor on every other
chain. It is the copy of reading 1 of the ruling of 2026-11-26, taken on the grabbing chain. -/
def chainCopy {t : I} (Q : C t) [ComonObj Q] :
    (⟨onChain t Q⟩ : MultiGrabTaped F) ⟶ ⟨onChain t Q⟩ ⊗ ⟨onChain t Q⟩ :=
  FreeDirectedTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩ ⊗ ⟨_⟩)
    (onChainHom t Δ[Q] ≫ (FreeTapedCategory.onChainTensorIso t Q Q).hom)

/-- The copy on the chain `t` glues to the copy of the target, `GlueCopy`, when `F t` preserves
the copy: $F_t(\Delta_Q) = \Delta_{F_t(Q)} \mathbin{;} \mu_{Q,Q}$, with $\mu$ the structure
morphism of `F t`. The proof is the naturality of `chainProductChainIso` and its monoidality,
`FreeTapedCategory.chainProductChainIso_tensor`. A chain category that is a
`CopyDiscardCategory` gives the comonoid `Q`. -/
theorem glueMultiGrab_map_chainCopy {t : I} (Q : C t) [ComonObj Q]
    (hF : (F t).map Δ[Q] = Δ[(F t).obj Q] ≫ Functor.LaxMonoidal.μ (F t) Q Q) :
    GlueCopy F i l hnd hall Q (chainCopy F Q) := by
  unfold GlueCopy
  change (chainProduct F i l).map
    (onChainHom t Δ[Q] ≫ (FreeTapedCategory.onChainTensorIso t Q Q).hom) = _
  have h1 : (chainProduct F i l).map (onChainHom t Δ[Q]) =
      (K t Q (hall t) hnd).hom ≫ (F t).map Δ[Q] ≫ (K t (Q ⊗ Q) (hall t) hnd).inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact chainProductChainIso_onChainHom F i l t Δ[Q] (hall t) hnd
  rw [Functor.map_comp, h1, FreeTapedCategory.chainProductChainIso_tensor_inv, hF]
  simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc]
  rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- Reading 1 of the ruling of 2026-11-26 covered by reading 2, with no free copy: two grabs of
one name on the chain `t` are congruent over the glue to one grab followed by the copy on `t`,
`chainCopy`, when `F t` preserves the copy. -/
theorem multiGrab_two_glueCongruent_grab_chainCopy (α : UID) (s t : I) (P : C s) (Q : C t)
    [ComonObj Q] (h : heterogeneousLink F s t P Q)
    (hF : (F t).map Δ[Q] = Δ[(F t).obj Q] ≫ Functor.LaxMonoidal.μ (F t) Q Q) :
    GlueCongruent (glueMultiGrabHeterogeneous F i l hnd hall)
      (multiGrab α s P [⟨t, Q, h⟩, ⟨t, Q, h⟩])
      (multiGrab α s P [⟨t, Q, h⟩] ≫ chainCopy F Q) :=
  multiGrab_two_glueCongruent_grab_copy F i l hnd hall α s t P Q h _
    (glueMultiGrab_map_chainCopy F i l hnd hall Q hF)

/-- Grabs of one name on two chains are congruent over the glue to the copy on the chain of the
drop, `chainCopy`, followed by two transfers with their own names, when `F s` preserves the
copy. -/
theorem multiGrab_glueCongruent_chainCopy_transfers (α β γ : UID) (s t u : I) (P : C s)
    [ComonObj P] (Q : C t) (R : C u) (ht : heterogeneousLink F s t P Q)
    (hu : heterogeneousLink F s u P R)
    (hF : (F s).map Δ[P] = Δ[(F s).obj P] ≫ Functor.LaxMonoidal.μ (F s) P P) :
    GlueCongruent (glueMultiGrabHeterogeneous F i l hnd hall)
      (multiGrab α s P [⟨t, Q, ht⟩, ⟨u, R, hu⟩])
      (chainCopy F P ≫ (multiGrab β s P [⟨t, Q, ht⟩] ⊗ₘ multiGrab γ s P [⟨u, R, hu⟩])) :=
  multiGrab_glueCongruent_copy_transfers F i l hnd hall α β γ s t u P Q R ht hu _
    (glueMultiGrab_map_chainCopy F i l hnd hall P hF)

/-- `MultiGrabMove` with the copies on the chains as the predicate `IsCopy`, the morphisms equal
to `chainCopy` of an object whose copy `F t` preserves. Its closure is sound for the glue with no
hypothesis on the copies. -/
def IsChainCopy {t : I} (Q : C t)
    (c : (⟨onChain t Q⟩ : MultiGrabTaped F) ⟶ ⟨onChain t Q⟩ ⊗ ⟨onChain t Q⟩) : Prop :=
  ∃ _ : ComonObj Q, (F t).map Δ[Q] = Δ[(F t).obj Q] ≫ Functor.LaxMonoidal.μ (F t) Q Q ∧
    c = chainCopy F Q

/-- The closure of the transfer move of the multi-grab category, with the copies on the chains,
is sound for the glue. -/
theorem MultiGrabMoveCongruence.glueCongruent_chainCopy {X Y : MultiGrabTaped F} {f g : X ⟶ Y}
    (hfg : MultiGrabMoveCongruence (fun {t} Q c => IsChainCopy F (t := t) Q c) f g) :
    GlueCongruent (glueMultiGrabHeterogeneous F i l hnd hall) f g :=
  MultiGrabMoveCongruence.glueCongruent F i l hnd hall
    (fun Q _ ⟨_, hF, hc⟩ => hc ▸ glueMultiGrab_map_chainCopy F i l hnd hall Q hF) hfg

end Heterogeneous

end FreeMultiGrabCategory

end LeanNCD
