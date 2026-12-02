/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.data_structure.HeterogeneousTaped
import para.data_structure.Contravariant

/-!
# The multidirectional heterogeneous taped category

The multidirectional heterogeneous taped category (MDHTC) of *Models are Morphisms* (the
appendix "The Multidirectional Heterogeneous Taped Category" of
the paper) gives each chain `i` a category $\mathcal{C}_i$, a
strong monoidal functor $F_i : \mathcal{C}_i \to \mathcal{T}$ into a target category, and a
direction $d_i$. A reverse chain holds expressions of $\mathcal{C}_i^{\mathrm{op}}$. A
preorder $\preceq$ on the chains states which chain may pass data to which, and a transfer
from `s` to `t` needs $s \neq t$ and $s \preceq t$.

The authors ruled on 2026-11-25 (`lean/the project notes, the second and third rulings) that the MDHTC
is defined by the variance of the functor of each chain, with the preorder and the condition
that equivalent chains share a direction as first-order data. `VariantTapedData` in
`para/data_structure/VariantTaped.lean` is the definition that follows the ruling.
`MultidirectionalData` in this file is the earlier presentation, which follows the appendix:
each chain carries a direction tag, and the condition on the preorder is the separate
proposition `MultidirectionalData.Ordered`. `VariantTaped.equivalence` is an isomorphism of
categories between the two.

A transfer onto a reverse chain cannot be stated in `FreeTapedCategory`, whose transfers all
have the type `onChain s P ⟶ onChain t Q`. The transfer of the two-chain category
$\mathcal{M}(\mathcal{C})$ is $\tau(P) : P \boxtimes P^{\mathrm{op}} \to \mathbf{1} \boxtimes
\mathbf{1}$, which places the object of the reverse chain in its domain. The grab of a slot
read in $\mathrm{GB}(\mathcal{C})^{\mathrm{op}}$ has the type $P^{\mathrm{op}} \to
\mathbf{1}^{\mathrm{op}}$ for the same reason. The category of this file is therefore built
with the free construction `FreeDirectedTapedCategory C Transfer` of
`para/data_structure/FreeTaped.lean`, in which the transfers between two families of objects
are a type `Transfer X Y` given as a parameter. `FreeTapedCategory C link` is the case of the
same construction in which a transfer from `P` on `s` to `Q` on `t` has the type
`onChain s P ⟶ onChain t Q`. The functors `MultidirectionalTaped.toHeterogeneous` and
`Taped.toMultidirectional` compare the two cases when every chain is covariant.

`MultidirectionalData.Transfer` places the object of a reverse chain on the other side of
the transfer, and `MultidirectionalTaped S` is the category of the data `S`. The two-chain
category `MultidirectionalCategory C` of the paper is an
enumerated instance.

the diagram library's counterpart is `para/data_structure/MultiCategory.py`, whose rows are covariant or
`Contravariant`. the diagram library checks that a column does not mix the two directions and checks
nothing about the transfers.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory Opposite CovariantOrContravariant

universe z w v u v' u'

namespace Directed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An object of a chain placed on the domain side of a transfer that drops or grabs it:
the object itself on a covariant chain, and the unit on a contravariant chain. -/
def domainSide : ∀ {d : CovariantOrContravariant}, Directed d C → Directed d C
  | covariant, P => P
  | contravariant, _ => 𝟙_ _

/-- An object of a chain placed on the codomain side of a transfer that drops or grabs it:
the unit on a covariant chain, and the object itself on a contravariant chain. -/
def codomainSide : ∀ {d : CovariantOrContravariant}, Directed d C → Directed d C
  | covariant, _ => 𝟙_ _
  | contravariant, P => P

theorem domainSide_of_covariant :
    ∀ {d : CovariantOrContravariant} (_ : d = covariant) (P : Directed d C),
      domainSide P = P
  | _, rfl, _ => rfl

theorem codomainSide_of_covariant :
    ∀ {d : CovariantOrContravariant} (_ : d = covariant) (P : Directed d C),
      codomainSide P = 𝟙_ _
  | _, rfl, _ => rfl

end Directed

/-- The data of a multidirectional heterogeneous taped category $\boxtimes_{i \in I}
(\mathcal{C}_i, F_i, d_i)$ over the chains `C i` and the target category `D`, from the
appendix "The Multidirectional Heterogeneous Taped Category" of
the paper. `order` is the preorder $\preceq$ on the chains,
`functor i` is $F_i$, and `direction i` is $d_i$. the diagram library's `MultiCategory` holds the
directions of its rows and no preorder. -/
structure MultidirectionalData (I : Type w) (C : I → Type u) [∀ i, Category.{v} (C i)]
    [∀ i, MonoidalCategory (C i)] (D : Type u') [Category.{v'} D] [MonoidalCategory D] where
  /-- The preorder $\preceq$ on the chains. Data passes from `s` to `t` only when
  $s \preceq t$. -/
  order : Preorder I
  /-- The functor $F_i : \mathcal{C}_i \to \mathcal{T}$ of each chain. -/
  functor : ∀ i, C i ⥤ D
  /-- The functors are strong monoidal, as the paper asks. -/
  functorMonoidal : ∀ i, (functor i).Monoidal
  /-- The direction $d_i$ of each chain. -/
  direction : I → CovariantOrContravariant

namespace MultidirectionalData

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
variable (S : MultidirectionalData I C D)

/-- The relation $s \preceq t$. -/
def Precedes (s t : I) : Prop := S.order.le s t

/-- The category held by the chain `i`, `C i` on a forward chain and `(C i)ᵒᵖ` on a reverse
chain. -/
abbrev Chain (i : I) : Type u := Directed (S.direction i) (C i)

/-- The side condition of the paper on the preorder: if $d_s = {\rightarrow}$,
$d_t = {\leftarrow}$ and $s \preceq t$, then $t \not\preceq s$. A reverse chain that loads
from a forward chain then cannot pass data back to it. The condition is equivalent to the
condition that equivalent chains share a direction, by
`MultidirectionalData.ordered_iff_phasesShareDirection` in
`para/processing/Schedule.lean`, and `VariantTapedData` holds it in that form as a field. -/
def Ordered : Prop :=
  ∀ s t, S.direction s = covariant → S.direction t = contravariant →
    S.Precedes s t → ¬ S.Precedes t s

/-- The condition on a transfer from `P` on the chain `s` to `Q` on the chain `t`:
$s \neq t$, $s \preceq t$, and $F_s(P) = F_t(Q)$ in the target category, with the objects
of a reverse chain read in `C i` through `Directed.toBase`. -/
def link (s t : I) (P : S.Chain s) (Q : S.Chain t) : Prop :=
  s ≠ t ∧ S.Precedes s t ∧ (S.functor s).obj (Directed.toBase P) =
    (S.functor t).obj (Directed.toBase Q)

variable [DecidableEq I]

/-- The object `P` of the chain `s` placed on the domain side of a transfer: on its own
chain when the chain is forward, and as the unit when the chain is reverse. -/
def domainPart (s : I) (P : S.Chain s) : S.Chain s := Directed.domainSide P

/-- The object `P` of the chain `s` placed on the codomain side of a transfer: as the unit
when the chain is forward, and on its own chain when the chain is reverse. -/
def codomainPart (s : I) (P : S.Chain s) : S.Chain s := Directed.codomainSide P

omit [DecidableEq I] in
theorem codomainPart_of_covariant {s : I} (hs : S.direction s = covariant)
    (P : S.Chain s) : S.codomainPart s P = 𝟙_ _ :=
  Directed.codomainSide_of_covariant hs P

omit [DecidableEq I] in
theorem domainPart_of_covariant {s : I} (hs : S.direction s = covariant)
    (P : S.Chain s) : S.domainPart s P = P :=
  Directed.domainSide_of_covariant hs P

/-- The domain of the transfer from `P` on `s` to `Q` on `t`. A forward chain contributes
its object to the domain, and a reverse chain contributes its object to the domain when
it is the target. Every other chain holds the unit. -/
def transferSource (s t : I) (P : S.Chain s) (Q : S.Chain t) : ∀ i, S.Chain i :=
  Function.update (Function.update (fun i => 𝟙_ (S.Chain i)) s (S.domainPart s P)) t
    (S.codomainPart t Q)

/-- The codomain of the transfer from `P` on `s` to `Q` on `t`. -/
def transferTarget (s t : I) (P : S.Chain s) (Q : S.Chain t) : ∀ i, S.Chain i :=
  Function.update (Function.update (fun i => 𝟙_ (S.Chain i)) s (S.codomainPart s P)) t
    (S.domainPart t Q)

/-- The transfers of the multidirectional heterogeneous taped category. The transfer of
the slot `α` drops `P` on the chain `s` and grabs `Q` on the chain `t`. On a forward chain
a drop consumes its object and a grab produces it. On a reverse chain the two exchange
sides, since the chain is read in the opposite category. -/
inductive Transfer : (∀ i, S.Chain i) → (∀ i, S.Chain i) → Type (max w u)
  | mk (α : UID) (s t : I) (P : S.Chain s) (Q : S.Chain t) (h : S.link s t P Q) :
      Transfer (S.transferSource s t P Q) (S.transferTarget s t P Q)

end MultidirectionalData

/-- The multidirectional heterogeneous taped category $\boxtimes_{i \in I} (\mathcal{C}_i,
F_i, d_i)$ of the appendix "The Multidirectional Heterogeneous Taped Category" of
the paper. -/
abbrev MultidirectionalTaped {I : Type w} [DecidableEq I] {C : I → Type u}
    [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)] {D : Type u'} [Category.{v'} D]
    [MonoidalCategory D] (S : MultidirectionalData I C D) :=
  FreeDirectedTapedCategory S.Chain S.Transfer

namespace MultidirectionalTaped

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
variable (S : MultidirectionalData I C D)

/-- The transfer $\tau(P_s, P_t)^s_t$ of the slot `α`. -/
def transfer (α : UID) (s t : I) (P : S.Chain s) (Q : S.Chain t) (h : S.link s t P Q) :
    (⟨S.transferSource s t P Q⟩ : MultidirectionalTaped S) ⟶ ⟨S.transferTarget s t P Q⟩ :=
  FreeDirectedTapedCategory.transfer (.mk α s t P Q h)

end MultidirectionalTaped

namespace MultidirectionalData

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
variable (S : MultidirectionalData I C D)

/-- The relation "the chain `s` transfers to the chain `t`": some transfer from `s` to `t`
exists. -/
def TransfersTo (s t : I) : Prop := ∃ (P : S.Chain s) (Q : S.Chain t), S.link s t P Q

/-- Transfers go only down the preorder. -/
theorem precedes_of_transfersTo {s t : I} (h : S.TransfersTo s t) : S.Precedes s t := by
  obtain ⟨_, _, h⟩ := h
  exact h.2.1

/-- A sequence of transfers, each from a chain to the next, also goes down the preorder. -/
theorem precedes_of_transGen {s t : I} (h : Relation.TransGen S.TransfersTo s t) :
    S.Precedes s t := by
  induction h with
  | single h => exact S.precedes_of_transfersTo h
  | tail _ h ih => exact S.order.le_trans _ _ _ ih (S.precedes_of_transfersTo h)

/-- Two chains that transfer in both directions are equivalent in the preorder. -/
theorem equivalent_of_transfersTo_both {s t : I} (hst : S.TransfersTo s t)
    (hts : S.TransfersTo t s) : S.Precedes s t ∧ S.Precedes t s :=
  ⟨S.precedes_of_transfersTo hst, S.precedes_of_transfersTo hts⟩

/-- With the side condition `Ordered`, a reverse chain does not transfer to a forward chain
that transfers to it. A reverse chain therefore never passes data back to a forward chain
it reads from. -/
theorem not_transfersTo_of_ordered (hS : S.Ordered) {s t : I}
    (hs : S.direction s = covariant) (ht : S.direction t = contravariant)
    (hst : S.TransfersTo s t) : ¬ S.TransfersTo t s := fun hts =>
  hS s t hs ht (S.precedes_of_transfersTo hst) (S.precedes_of_transfersTo hts)

/-- The side condition extends to sequences of transfers: no sequence of transfers leads
from a reverse chain back to a forward chain that transfers to it. -/
theorem not_transGen_of_ordered (hS : S.Ordered) {s t : I}
    (hs : S.direction s = covariant) (ht : S.direction t = contravariant)
    (hst : S.TransfersTo s t) : ¬ Relation.TransGen S.TransfersTo t s := fun hts =>
  hS s t hs ht (S.precedes_of_transfersTo hst) (S.precedes_of_transGen hts)

/-- When the preorder is antisymmetric, no sequence of transfers returns to the chain it
started from. Each transfer joins two distinct chains, and the chains of a cycle would all
be equal. -/
theorem not_transGen_self (hanti : ∀ s t, S.Precedes s t → S.Precedes t s → s = t)
    (s : I) : ¬ Relation.TransGen S.TransfersTo s s := by
  intro h
  obtain ⟨t, hst, hts⟩ := Relation.TransGen.head'_iff.mp h
  obtain ⟨_, _, hne, hle, _⟩ := hst
  have hts' : S.Precedes t s := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hts with heq | htr
    · exact heq ▸ S.order.le_refl _
    · exact S.precedes_of_transGen htr
  exact hne (hanti s t hle hts')

end MultidirectionalData

/-- The preorder that relates every pair of chains, which the taped and the heterogeneous
taped categories use. -/
@[implicit_reducible]
def indiscretePreorder (I : Type w) : Preorder I where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

section SpecialCases

variable {I : Type w} [DecidableEq I]

theorem MultidirectionalData.transferSource_of_covariant {C : I → Type u}
    [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)] {D : Type u'} [Category.{v'} D]
    [MonoidalCategory D] (S : MultidirectionalData I C D) {s t : I} (hst : s ≠ t)
    (ht : S.direction t = covariant) (P : S.Chain s) (Q : S.Chain t) :
    S.transferSource s t P Q =
      Function.update (fun i => 𝟙_ (S.Chain i)) s (S.domainPart s P) := by
  rw [MultidirectionalData.transferSource, S.codomainPart_of_covariant ht]
  exact Function.update_eq_self_iff.mpr
    (Function.update_of_ne hst.symm (S.domainPart s P) (fun i => 𝟙_ (S.Chain i))).symm

theorem MultidirectionalData.transferTarget_of_covariant {C : I → Type u}
    [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)] {D : Type u'} [Category.{v'} D]
    [MonoidalCategory D] (S : MultidirectionalData I C D) {s t : I}
    (hs : S.direction s = covariant) (P : S.Chain s) (Q : S.Chain t) :
    S.transferTarget s t P Q =
      Function.update (fun i => 𝟙_ (S.Chain i)) t (S.domainPart t Q) := by
  rw [MultidirectionalData.transferTarget, S.codomainPart_of_covariant hs,
    Function.update_eq_self (f := fun i => 𝟙_ (S.Chain i))]

/-- The data of the heterogeneous taped category $\boxtimes_{i \in I} (\mathcal{C}_i, F_i)$
as a multidirectional heterogeneous taped category: every chain forward and the preorder
that relates every pair of chains. This is the second special case of the appendix. -/
def MultidirectionalData.heterogeneous {C : I → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, MonoidalCategory (C i)] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal] : MultidirectionalData I C D where
  order := indiscretePreorder I
  functor := F
  functorMonoidal := inferInstance
  direction _ := covariant

/-- The data of the taped category `Taped I C`: every chain forward and holding `C`, every
functor the identity, and the preorder that relates every pair of chains. This is the first
special case of the appendix. -/
abbrev MultidirectionalData.taped (I : Type w) (C : Type u) [Category.{v} C]
    [MonoidalCategory C] : MultidirectionalData I (fun _ => C) C :=
  MultidirectionalData.heterogeneous (fun _ => 𝟭 C)

/-- Every multidirectional heterogeneous taped category whose chains are all forward maps to
the heterogeneous taped category of the same functors. The functor is the identity on base
morphisms and sends each transfer to the transfer of the same slot. The preorder and the
condition $s \neq t$ are forgotten. -/
def MultidirectionalTaped.toHeterogeneous {C : I → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, MonoidalCategory (C i)] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
    (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal] :
    MultidirectionalTaped (MultidirectionalData.heterogeneous (I := I) F) ⥤
      HeterogeneousTaped F :=
  letI B : (∀ i, (MultidirectionalData.heterogeneous (I := I) F).Chain i) ⥤
      HeterogeneousTaped F := FreeTapedCategory.base
  letI : B.Monoidal := FreeTapedCategory.base_monoidal
  FreeDirectedTapedCategory.lift B fun {_ _} τ =>
    match τ with
    | .mk α s t P Q h =>
      eqToHom (congrArg FreeTapedCategory.mk
          ((MultidirectionalData.heterogeneous F).transferSource_of_covariant h.1 rfl
            P Q)) ≫
        FreeTapedCategory.transfer α s t P Q h.2.2 ≫
        eqToHom (congrArg FreeTapedCategory.mk
          ((MultidirectionalData.heterogeneous F).transferTarget_of_covariant rfl P Q).symm)

/-- The taped category maps to the multidirectional heterogeneous taped category of
`MultidirectionalData.taped`. The functor is the identity on base morphisms and sends each
transfer to the transfer of the same slot. -/
def Taped.toMultidirectional (I : Type w) [DecidableEq I] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] : Taped I C ⥤ MultidirectionalTaped (MultidirectionalData.taped I C) :=
  letI B : (∀ _ : I, C) ⥤ MultidirectionalTaped (MultidirectionalData.taped I C) :=
    FreeDirectedTapedCategory.base
  letI : B.Monoidal := FreeDirectedTapedCategory.base_monoidal
  FreeTapedCategory.lift B fun α s t P Q h =>
      eqToHom (congrArg FreeDirectedTapedCategory.mk
          ((MultidirectionalData.taped I C).transferSource_of_covariant h.1 rfl P Q).symm) ≫
        MultidirectionalTaped.transfer (MultidirectionalData.taped I C) α s t P Q
          ⟨h.1, trivial, congrArg (𝟭 C).obj h.2⟩ ≫
        eqToHom (congrArg FreeDirectedTapedCategory.mk
          ((MultidirectionalData.taped I C).transferTarget_of_covariant rfl P Q))

end SpecialCases

/-- The two chains of the multidirectional taped category $\mathcal{M}(\mathcal{C})$, the
forward chain and the reverse chain. -/
inductive TwoChain
  | forward
  | reverse
  deriving DecidableEq, Repr

namespace TwoChain

/-- The preorder in which the forward chain precedes the reverse chain. -/
def Precedes : TwoChain → TwoChain → Prop
  | reverse, forward => False
  | _, _ => True

instance : Preorder TwoChain where
  le := Precedes
  le_refl a := by cases a <;> trivial
  le_trans a b c := by cases a <;> cases b <;> cases c <;> simp [Precedes]

instance decidableLE : ∀ a b : TwoChain, Decidable (a ≤ b)
  | reverse, forward => isFalse id
  | forward, forward => isTrue trivial
  | forward, reverse => isTrue trivial
  | reverse, reverse => isTrue trivial

@[simp]
theorem not_reverse_le_forward : ¬ reverse ≤ forward := id

/-- The direction of each chain. -/
def direction : TwoChain → CovariantOrContravariant
  | forward => covariant
  | reverse => contravariant

end TwoChain

/-- The data of the multidirectional taped category $\mathcal{M}(\mathcal{C})$ of
the paper, Definition "Multidirectional Taped Category": two
chains holding `C`, the first forward and the second reverse, both with the identity
functor, and the preorder in which the forward chain precedes the reverse chain. This is
the third special case of the appendix, an enumerated instance of the general definition. -/
def MultidirectionalData.twoChain (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    MultidirectionalData TwoChain (fun _ => C) C where
  order := inferInstance
  functor _ := 𝟭 C
  functorMonoidal _ := inferInstance
  direction := TwoChain.direction

/-- The two-chain data satisfies the side condition `Ordered`. -/
theorem MultidirectionalData.twoChain_ordered (C : Type u) [Category.{v} C]
    [MonoidalCategory C] : (MultidirectionalData.twoChain C).Ordered := by
  intro s t hs ht _ hts
  cases s <;> cases t
  · exact absurd ht (by simp [MultidirectionalData.twoChain, TwoChain.direction])
  · exact TwoChain.not_reverse_le_forward hts
  · exact absurd hs (by simp [MultidirectionalData.twoChain, TwoChain.direction])
  · exact absurd hs (by simp [MultidirectionalData.twoChain, TwoChain.direction])

/-- The multidirectional taped category $\mathcal{M}(\mathcal{C})$ of
the paper, Definition "Multidirectional Taped Category". It is
an enumerated instance of the multidirectional heterogeneous taped category, with two chains
holding `C`, the forward chain before the reverse chain. -/
abbrev MultidirectionalCategory (C : Type u) [Category.{v} C] [MonoidalCategory C] :=
  MultidirectionalTaped (MultidirectionalData.twoChain C)

namespace MultidirectionalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The family $X \boxtimes W^{\mathrm{op}}$, with `X` on the forward chain and `op W` on
the reverse chain. -/
def pair (X W : C) : ∀ i, (MultidirectionalData.twoChain C).Chain i :=
  Function.update (Function.update (fun i => 𝟙_ ((MultidirectionalData.twoChain C).Chain i))
    .forward (X : C)) .reverse (op W : Cᵒᵖ)

/-- The object $X \boxtimes W^{\mathrm{op}}$ of $\mathcal{M}(\mathcal{C})$. -/
abbrev obj (X W : C) : MultidirectionalCategory C := ⟨pair X W⟩

/-- The transfer $\tau(P) : P \boxtimes P^{\mathrm{op}} \to \mathbf{1} \boxtimes
\mathbf{1}$ of the slot `α`, which saves `P` on the forward chain and loads it on the
reverse chain. Its domain and codomain, `transferSource` and `transferTarget` of the general
definition, are `pair P P` and `pair 𝟙 𝟙` by definition. -/
def transfer (α : UID) (P : C) : obj P P ⟶ obj (𝟙_ C) (𝟙_ C) :=
  MultidirectionalTaped.transfer (MultidirectionalData.twoChain C) α .forward .reverse
    P (op P) ⟨by decide, trivial, rfl⟩

/-- The family of morphisms $f \boxtimes g^{\mathrm{op}}$, for `f : X ⟶ Y` on the forward
chain and `g : Z ⟶ W` read backwards on the reverse chain. -/
def pairHom {X W Y Z : C} (f : X ⟶ Y) (g : Z ⟶ W) : pair X W ⟶ pair Y Z
  | .forward => (f : X ⟶ Y)
  | .reverse => (g.op : op W ⟶ op Z)

/-- The base morphism $f \boxtimes g^{\mathrm{op}} : X \boxtimes W^{\mathrm{op}} \to Y
\boxtimes Z^{\mathrm{op}}$. -/
def base {X W Y Z : C} (f : X ⟶ Y) (g : Z ⟶ W) : obj X W ⟶ obj Y Z :=
  FreeDirectedTapedCategory.baseHom (pairHom f g)

/-- Base morphisms compose chain by chain, the reverse chain in the opposite order,
$(f \boxtimes g^{\mathrm{op}}) ; (f' \boxtimes g'^{\mathrm{op}}) = (f ; f') \boxtimes
(g' ; g)^{\mathrm{op}}$. -/
theorem base_comp {X W Y Z U V : C} (f : X ⟶ Y) (g : Z ⟶ W) (f' : Y ⟶ U) (g' : V ⟶ Z) :
    base f g ≫ base f' g' = base (f ≫ f') (g' ≫ g) := by
  rw [base, base, base, ← FreeDirectedTapedCategory.baseHom_comp]
  congr 1
  funext i
  cases i <;> rfl

theorem base_id (X W : C) : base (𝟙 X) (𝟙 W) = 𝟙 (obj X W) := by
  rw [base, ← FreeDirectedTapedCategory.baseHom_id]
  congr 1
  funext i
  cases i <;> rfl

/-- The family of identities that compares $(X \boxtimes W^{\mathrm{op}}) \otimes (Y
\boxtimes Z^{\mathrm{op}})$ with $(X \otimes Y) \boxtimes (W \otimes Z)^{\mathrm{op}}$. The
two families agree on each chain, which is the paper's (A1). -/
def tensorPairHom (X W Y Z : C) : pair X W ⊗ pair Y Z ⟶ pair (X ⊗ Y) (W ⊗ Z)
  | .forward => 𝟙 (X ⊗ Y)
  | .reverse => 𝟙 (op (W ⊗ Z))

/-- The inverse of `tensorPairHom`. -/
def tensorPairInv (X W Y Z : C) : pair (X ⊗ Y) (W ⊗ Z) ⟶ pair X W ⊗ pair Y Z
  | .forward => 𝟙 (X ⊗ Y)
  | .reverse => 𝟙 (op (W ⊗ Z))

/-- The isomorphism $(X \boxtimes W^{\mathrm{op}}) \otimes (Y \boxtimes Z^{\mathrm{op}})
\cong (X \otimes Y) \boxtimes (W \otimes Z)^{\mathrm{op}}$, the paper's (A1), as a base
isomorphism. The two sides are equal on each chain and differ only as functions on the
chains. -/
def tensorObjIso (X W Y Z : C) : obj X W ⊗ obj Y Z ≅ obj (X ⊗ Y) (W ⊗ Z) :=
  FreeDirectedTapedCategory.baseIso (X := obj X W ⊗ obj Y Z) (Y := obj (X ⊗ Y) (W ⊗ Z))
    { hom := tensorPairHom X W Y Z
      inv := tensorPairInv X W Y Z
      hom_inv_id := by
        funext i
        cases i
        · exact Category.comp_id (𝟙 (X ⊗ Y))
        · exact Category.comp_id (𝟙 (op (W ⊗ Z)))
      inv_hom_id := by
        funext i
        cases i
        · exact Category.comp_id (𝟙 (X ⊗ Y))
        · exact Category.comp_id (𝟙 (op (W ⊗ Z))) }

end MultidirectionalCategory

end LeanNCD
