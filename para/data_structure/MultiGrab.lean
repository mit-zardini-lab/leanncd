/-
Written by Claude Opus 5.5, effort default, 2026-11-26.
-/
import para.data_structure.HeterogeneousTaped

/-!
# The multi-grab transfer

The authors ruled on 2026-11-26 (`lean/the project notes, and
the project notes, Copying and Saving in the Taped Category.md`, section "Several
grabs of one name") that several grabs of one name are a copy at the drop followed by
several grabs, which "happen to always have the same value as they stem from the same source
and are named the same for convenience". This file makes that reading the generator. A
multi-grab transfer of the slot `α` drops `P` on the chain `s` and grabs `Q k` on the chain
`t k`, for each grab `k` of a list. Its type is
$\boxtimes_i P_{[i = s]} \to \bigotimes_k \boxtimes_i (Q_k)_{[i = t_k]}$, the ordered
product of the families `onChain (t k) (Q k)`. With no grab it is a drop whose value is
discarded. With one grab it is the transfer $\tau^\alpha(P, Q)_{s,t}$ of
the paper. the diagram library writes the same step as one `Drop` and several
`Grab`s of one `TapeSlot` in `para/data_structure/Para.py`, and
`graphs/processing/TransferReadings.lean` models it, without categories, as a `TapedStep`
whose transfer holds a list of grabs.

* `GrabSite link s P` is one grab: its chain, its object, and the proof that `link` permits
  it. `grabFamily` is the ordered product of the grabbed families. It is defined with a case
  for one grab, so that `grabFamily [g]` is `onChain g.chain g.obj` by definition.
* `MultiGrabTransfer link` is the type of transfers, and `FreeMultiGrabCategory C link` is
  `FreeDirectedTapedCategory` over it. `MultiGrabTaped F` is the heterogeneous case.
* `FreeMultiGrabCategory.lift` and `FreeMultiGrabCategory.functor_ext` restate the lift
  principle with the image of a transfer given by slot, source and list of grabs.
* `FreeMultiGrabCategory.embed` sends the transfer of `FreeTapedCategory C link` to the
  multi-grab transfer with one grab. `HeterogeneousTaped.toMultiGrab` is its heterogeneous
  case.

A grab may sit on the chain of the drop, and several grabs may sit on one chain. The
heterogeneous taped category does not ask for $s \neq t$ (`heterogeneousLink` is the
equality $F_s(P) = F_t(Q)$ alone), and the embedding of its transfers needs the same freedom.
The glue is in `para/algebra/MultiGrabGlue.lean`.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe w v u v' u'

variable {I : Type w} [DecidableEq I] {C : I → Type u}

/-- One grab of a multi-grab transfer that drops `P` on the chain `s`: the chain `chain` on
which it grabs, the object `obj` it grabs, and the proof that `link` permits a transfer from
`P` on `s` to `obj` on `chain`. the diagram library's counterpart is one `Para.Grab` of the slot. -/
structure GrabSite (link : ∀ s t : I, C s → C t → Prop) (s : I) (P : C s) where
  /-- The chain on which the grab sits. -/
  chain : I
  /-- The object the grab places on its chain. -/
  obj : C chain
  /-- The grab is permitted by `link`. -/
  permit : link s chain P obj

variable [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]
variable {link : ∀ s t : I, C s → C t → Prop}

/-- The ordered product $\bigotimes_k \boxtimes_i (Q_k)_{[i = t_k]}$ of the families that
the grabs place, nested to the right. It is the unit for no grab and `onChain t Q` for the
single grab of `Q` on `t`. -/
def grabFamily {s : I} {P : C s} : List (GrabSite link s P) → ∀ i, C i
  | [] => 𝟙_ (∀ i, C i)
  | [g] => onChain g.chain g.obj
  | g :: h :: l => onChain g.chain g.obj ⊗ grabFamily (h :: l)

@[simp]
theorem grabFamily_nil {s : I} {P : C s} :
    grabFamily ([] : List (GrabSite link s P)) = 𝟙_ (∀ i, C i) := rfl

@[simp]
theorem grabFamily_singleton {s : I} {P : C s} (g : GrabSite link s P) :
    grabFamily [g] = onChain g.chain g.obj := rfl

theorem grabFamily_cons_cons {s : I} {P : C s} (g h : GrabSite link s P)
    (l : List (GrabSite link s P)) :
    grabFamily (g :: h :: l) = onChain g.chain g.obj ⊗ grabFamily (h :: l) := rfl

variable (link) in
/-- The multi-grab transfers. `MultiGrabTransfer.mk α s P grabs` drops `P` on the chain `s`
into the slot `α` and grabs the value of `α` once for each element of `grabs`, from
`onChain s P` to `grabFamily grabs`. -/
inductive MultiGrabTransfer : (∀ i, C i) → (∀ i, C i) → Type (max w u)
  | mk (α : UID) (s : I) (P : C s) (grabs : List (GrabSite link s P)) :
      MultiGrabTransfer (onChain s P) (grabFamily grabs)

variable (C link) in
/-- The free taped category whose transfers are the multi-grab transfers permitted by
`link`. -/
abbrev FreeMultiGrabCategory :=
  FreeDirectedTapedCategory C (MultiGrabTransfer link)

/-- The heterogeneous taped category with multi-grab transfers: a grab of `Q` on the chain
`t` from a drop of `P` on the chain `s` is permitted when $F_s(P) = F_t(Q)$. -/
abbrev MultiGrabTaped {D : Type u'} [Category.{v'} D] (F : ∀ i, C i ⥤ D) :=
  FreeMultiGrabCategory C (heterogeneousLink F)

namespace FreeMultiGrabCategory

open FreeDirectedTapedCategory

/-- The multi-grab transfer of the slot `α`, from `P` on the chain `s` to the grabs
`grabs`. -/
def multiGrab (α : UID) (s : I) (P : C s) (grabs : List (GrabSite link s P)) :
    (⟨onChain s P⟩ : FreeMultiGrabCategory C link) ⟶ ⟨grabFamily grabs⟩ :=
  FreeDirectedTapedCategory.transfer (.mk α s P grabs)

section Lift

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
variable (B : (∀ i, C i) ⥤ D) [B.Monoidal]
variable (τ : ∀ (_ : UID) (s : I) (P : C s) (grabs : List (GrabSite link s P)),
  B.obj (onChain s P) ⟶ B.obj (grabFamily grabs))

/-- The image of each multi-grab transfer, read from the image given for each slot, source
and list of grabs. -/
def liftTransfer : ∀ {X Y : ∀ i, C i}, MultiGrabTransfer link X Y → (B.obj X ⟶ B.obj Y)
  | _, _, .mk α s P grabs => τ α s P grabs

/-- The lift principle, `FreeDirectedTapedCategory.lift` with the image of a multi-grab
transfer given for each slot, source and list of grabs. No condition on `τ` is needed. -/
def lift : FreeMultiGrabCategory C link ⥤ D :=
  FreeDirectedTapedCategory.lift B (liftTransfer B τ)

@[simp]
theorem lift_obj (X : FreeMultiGrabCategory C link) : (lift B τ).obj X = B.obj X.chains :=
  rfl

@[simp]
theorem lift_map_base {X Y : ∀ i, C i} (f : X ⟶ Y) :
    (lift B τ).map (base.map f : (⟨X⟩ : FreeMultiGrabCategory C link) ⟶ ⟨Y⟩) = B.map f :=
  rfl

@[simp]
theorem lift_map_multiGrab (α : UID) (s : I) (P : C s) (grabs : List (GrabSite link s P)) :
    (lift B τ).map (multiGrab α s P grabs) = τ α s P grabs := rfl

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The lift sends a product of morphisms to the product of the images, conjugated by the
structure isomorphisms of `B`. -/
theorem lift_map_tensorHom {X Y X' Y' : FreeMultiGrabCategory C link} (f : X ⟶ Y)
    (g : X' ⟶ Y') :
    (lift B τ).map (f ⊗ₘ g) =
      δ B _ _ ≫ ((lift B τ).map f ⊗ₘ (lift B τ).map g) ≫ μ B _ _ :=
  FreeDirectedTapedCategory.lift_map_tensorHom B _ f g

/-- The functor given by the lift principle is strong monoidal. -/
instance lift_monoidal : (lift (link := link) B τ).Monoidal :=
  FreeDirectedTapedCategory.lift_monoidal B _

omit [MonoidalCategory D] in
/-- Two functors out of the free multi-grab category are equal when they agree on objects,
on base morphisms, on multi-grab transfers, and on products of morphisms. -/
theorem functor_ext {F G : FreeMultiGrabCategory C link ⥤ D}
    (hobj : ∀ X, F.obj X = G.obj X)
    (hbase : ∀ {X Y : ∀ i, C i} (f : X ⟶ Y),
      F.map (base.map f : (⟨X⟩ : FreeMultiGrabCategory C link) ⟶ ⟨Y⟩) =
        eqToHom (hobj _) ≫ G.map (base.map f) ≫ eqToHom (hobj _).symm)
    (htransfer : ∀ (α : UID) (s : I) (P : C s) (grabs : List (GrabSite link s P)),
      F.map (multiGrab α s P grabs) =
        eqToHom (hobj _) ≫ G.map (multiGrab α s P grabs) ≫ eqToHom (hobj _).symm)
    (htensor : ∀ {X Y X' Y' : FreeMultiGrabCategory C link} (f : X ⟶ Y) (g : X' ⟶ Y'),
      F.map f = eqToHom (hobj _) ≫ G.map f ≫ eqToHom (hobj _).symm →
      F.map g = eqToHom (hobj _) ≫ G.map g ≫ eqToHom (hobj _).symm →
      F.map (f ⊗ₘ g) = eqToHom (hobj _) ≫ G.map (f ⊗ₘ g) ≫ eqToHom (hobj _).symm) :
    F = G :=
  FreeDirectedTapedCategory.functor_ext hobj hbase
    (fun t => match t with | .mk α s P grabs => htransfer α s P grabs) htensor

end Lift

/-- The embedding of the free taped category into the free multi-grab category. It is the
identity on base morphisms and sends the transfer $\tau^\alpha$ from `P` on `s` to `Q` on
`t` to the multi-grab transfer with the single grab of `Q` on `t`, whose target
`grabFamily [⟨t, Q, h⟩]` is `onChain t Q` by definition. It is built with
`FreeTapedCategory.lift` and is strong monoidal. -/
def embed : FreeTapedCategory C link ⥤ FreeMultiGrabCategory C link :=
  FreeTapedCategory.lift base (fun α s t P Q h => multiGrab α s P [⟨t, Q, h⟩])

instance : (embed (C := C) (link := link)).Monoidal :=
  FreeTapedCategory.lift_monoidal _ _

@[simp]
theorem embed_map_base {X Y : ∀ i, C i} (f : X ⟶ Y) :
    (embed (link := link)).map (base.map f : (⟨X⟩ : FreeTapedCategory C link) ⟶ ⟨Y⟩) =
      base.map f := rfl

@[simp]
theorem embed_map_transfer (α : UID) (s t : I) (P : C s) (Q : C t) (h : link s t P Q) :
    embed.map (FreeTapedCategory.transfer α s t P Q h) = multiGrab α s P [⟨t, Q, h⟩] := rfl

end FreeMultiGrabCategory

/-- The embedding of the heterogeneous taped category into the heterogeneous taped category
with multi-grab transfers, sending $\tau^\alpha(P, Q)_{s,t}$ to the multi-grab transfer with
one grab. -/
abbrev HeterogeneousTaped.toMultiGrab {D : Type u'} [Category.{v'} D] (F : ∀ i, C i ⥤ D) :
    HeterogeneousTaped F ⥤ MultiGrabTaped F :=
  FreeMultiGrabCategory.embed

end LeanNCD
