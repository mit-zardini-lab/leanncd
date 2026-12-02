/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.processing.Schedule

/-!
# The multidirectional heterogeneous taped category, defined by the variance of each chain

The authors ruled on 2026-11-25 that the multidirectional heterogeneous taped category (MDHTC)
of *Models are Morphisms* is defined by letting the functor of each chain,
$F_i : \mathcal{C}_i \to \mathcal{T}$, be covariant or contravariant. The direction of a
chain is the variance of its functor. The ruling revises the appendix "The Multidirectional
Heterogeneous Taped Category" of the paper, which gives every
chain a covariant functor and a separate direction $d_i$.

`VariantTapedData` holds the data in the terms of the ruling. The chain `i` holds
expressions of its own category `C i`. Its functor has the variance `variance i`, and a
contravariant functor from `C i` to `T` is a functor `(C i)ᵒᵖ ⥤ T`. Both cases are written
`Directed (variance i) (C i) ⥤ T`, since `Directed covariant (C i)` is `C i` and
`Directed contravariant (C i)` is `(C i)ᵒᵖ`. The preorder on the chains and the condition
that equivalent chains share a variance are fields, because the ruling makes both part of
the definition.

A transfer of an object of `T` from the chain `s` to the chain `t` drops the object on `s`
and grabs it on `t`. In `T` the drop has the type $P \to \mathbf{1}$ and the grab the type
$\mathbf{1} \to P$. `CovariantOrContravariant.readBack` reads each type back into the
category of its chain: a covariant functor keeps the domain and the codomain, and a
contravariant functor exchanges them. The objects of the transfer in the chain categories
follow, and `VariantTaped V` is the free taped category on these transfers.

`VariantTapedData.Agrees` relates the data to a `MultidirectionalData` whose chains are the
same categories, and `VariantTaped.equivalence` is an isomorphism of categories between
`VariantTaped V` and `MultidirectionalTaped S` that is the identity on base morphisms and
sends each transfer to the transfer of the same slot. The two-chain category
$\mathcal{M}(\mathcal{C})$, the taped category and the heterogeneous taped category are
instances, and so is a three-phase category, forward before reverse before forward.

The reverse chain of $\mathcal{M}(\mathcal{C})$ needs a contravariant functor into
$\mathcal{C}$ that is the identity on objects. A functor `Cᵒᵖ ⥤ C` that is the identity on
objects does not exist in general. Three readings were considered.

- The reverse chain holds `Cᵒᵖ`, and its contravariant functor is `(Cᵒᵖ)ᵒᵖ ⥤ C`, Mathlib's
  strong monoidal `unopUnop C`, which sends $P^{\mathrm{op}}$ to $P$ and $g^{\mathrm{op}}$
  to $g$. This file uses this reading.
- A contravariant functor from `C i` to `T` is a functor `C i ⥤ Tᵒᵖ`. The reverse chain of
  $\mathcal{M}(\mathcal{C})$ then holds `Cᵒᵖ` with the functor `𝟭 Cᵒᵖ`. The two readings
  differ by `Functor.op`, and Mathlib has no monoidal structure on `Functor.op`.
- The link uses only the object map of each functor, so a variance and an object map
  suffice to state the transfers. The glue applies each functor to morphisms, so this
  reading cannot state the glue.

`VariantTaped V` is not defined as `MultidirectionalTaped` of a `MultidirectionalData`.
`MultidirectionalData` makes the chain of direction `d` hold `Directed d (C i)`, so data
whose chain holds `C i` would be sent to a chain holding `((C i)ᵒᵖ)ᵒᵖ` on a reverse chain.
The two definitions are related by `VariantTaped.equivalence` instead.

the diagram library's counterpart is `para/data_structure/MultiCategory.py`, whose rows are covariant or
`Contravariant`.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory Opposite CovariantOrContravariant

universe z w v u v' u'

namespace CovariantOrContravariant

/-- The type of a morphism of the target category, a pair (domain, codomain), read back
into the category of a chain through a functor of variance `d`. A covariant functor keeps
the pair, and a contravariant functor exchanges its two objects. -/
def readBack {X : Type*} : CovariantOrContravariant → X × X → X × X
  | covariant, p => p
  | contravariant, p => p.swap

@[simp]
theorem readBack_covariant {X : Type*} (p : X × X) : readBack covariant p = p := rfl

@[simp]
theorem readBack_contravariant {X : Type*} (p : X × X) :
    readBack contravariant p = p.swap := rfl

end CovariantOrContravariant

namespace Directed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The drop $P \to \mathbf{1}$ read back on a chain places `P` on the side that
`Directed.domainSide` gives: the domain on a covariant chain and the codomain on a
contravariant chain. -/
theorem readBack_drop_fst :
    ∀ (d : CovariantOrContravariant) (P : Directed d C),
      (readBack d (P, 𝟙_ (Directed d C))).1 = domainSide P
  | covariant, _ => rfl
  | contravariant, _ => rfl

/-- The codomain of the drop $P \to \mathbf{1}$ read back on a chain is
`Directed.codomainSide P`: the unit on a covariant chain and `P` on a contravariant chain. -/
theorem readBack_drop_snd :
    ∀ (d : CovariantOrContravariant) (P : Directed d C),
      (readBack d (P, 𝟙_ (Directed d C))).2 = codomainSide P
  | covariant, _ => rfl
  | contravariant, _ => rfl

/-- The grab $\mathbf{1} \to P$ read back on a chain places `P` on the side that
`Directed.codomainSide` gives: the codomain on a covariant chain and the domain on a
contravariant chain. On a contravariant chain the grab of the target is a drop of the
chain. -/
theorem readBack_grab_fst :
    ∀ (d : CovariantOrContravariant) (P : Directed d C),
      (readBack d (𝟙_ (Directed d C), P)).1 = codomainSide P
  | covariant, _ => rfl
  | contravariant, _ => rfl

/-- The codomain of the grab $\mathbf{1} \to P$ read back on a chain is
`Directed.domainSide P`: `P` on a covariant chain and the unit on a contravariant chain. -/
theorem readBack_grab_snd :
    ∀ (d : CovariantOrContravariant) (P : Directed d C),
      (readBack d (𝟙_ (Directed d C), P)).2 = domainSide P
  | covariant, _ => rfl
  | contravariant, _ => rfl

/-- The functor from a chain of direction `d` over the category `Directed d C` back to `C`.
On a covariant chain it is the identity. On a contravariant chain it is Mathlib's
`unopUnop C : Cᵒᵖᵒᵖ ⥤ C`, which is the contravariant functor from `Cᵒᵖ` to `C` that sends
$X^{\mathrm{op}}$ to $X$. -/
def unDirect : ∀ (d : CovariantOrContravariant) (C : Type u) [Category.{v} C],
    Directed d (Directed d C) ⥤ C
  | covariant, C, _ => 𝟭 C
  | contravariant, C, _ => unopUnop C

/-- `unDirect` is strong monoidal. -/
instance unDirect_monoidal : ∀ (d : CovariantOrContravariant), (unDirect d C).Monoidal
  | covariant => inferInstanceAs (𝟭 C).Monoidal
  | contravariant => inferInstanceAs (unopUnop C).Monoidal

omit [MonoidalCategory C] in
/-- `unDirect` sends the object of a chain that names `P` back to the object `P` names. -/
theorem unDirect_obj_ofBase :
    ∀ (d : CovariantOrContravariant) (P : Directed d C),
      (unDirect d C).obj (ofBase d P) = toBase P
  | covariant, _ => rfl
  | contravariant, _ => rfl

end Directed

/-- The data of a multidirectional heterogeneous taped category in the terms of the authors'
ruling of 2026-11-25, which revises the appendix Definition "Multidirectional Heterogeneous
Taped Category" of the paper. The chain `i` holds expressions
of `C i`. Its functor $F_i$ into the target `T` is covariant or contravariant according to
`variance i`, and the direction of the chain is that variance. A contravariant functor from
`C i` to `T` is a functor `(C i)ᵒᵖ ⥤ T`, so both cases are written
`Directed (variance i) (C i) ⥤ T`. The chain category stays `C i` in both cases, and the
variance is carried by the functor alone.

The preorder $\preceq$ on the chains is a field, since the ruling makes it first-order data.
`phasesShareDirection` states that two chains equivalent in the preorder, a phase, share a
variance. the diagram library's `MultiCategory` holds the directions of its rows and no preorder. -/
structure VariantTapedData (I : Type w) (C : I → Type u) [∀ i, Category.{v} (C i)]
    [∀ i, MonoidalCategory (C i)] (T : Type u') [Category.{v'} T] [MonoidalCategory T] where
  /-- The preorder $\preceq$ on the chains. -/
  order : Preorder I
  /-- The variance of the functor of each chain, which is the direction of the chain. -/
  variance : I → CovariantOrContravariant
  /-- The functor $F_i$ of each chain, covariant or contravariant according to
  `variance i`. -/
  functor : ∀ i, Directed (variance i) (C i) ⥤ T
  /-- The functors are strong monoidal, as the paper asks. -/
  functorMonoidal : ∀ i, (functor i).Monoidal
  /-- Equivalent chains share a variance. -/
  phasesShareDirection : @PhasesShareDirection I order variance

namespace VariantTapedData

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {T : Type u'} [Category.{v'} T] [MonoidalCategory T]
variable (V : VariantTapedData I C T)

/-- The relation $s \preceq t$. -/
def Precedes (s t : I) : Prop := V.order.le s t

/-- The image $F_i(P)$ in the target of the object `P` of the chain `i`. The object map of a
contravariant functor sends `P` through `op P`. -/
def image (i : I) (P : C i) : T := (V.functor i).obj (Directed.ofBase (V.variance i) P)

/-- The condition on a transfer from `P` on the chain `s` to `Q` on the chain `t`, from the
ruling: $s \neq t$, $s \preceq t$, and $F_s(P) = F_t(Q)$ in the target. Two equivalent
chains of one variance may transfer in both directions, and incomparable chains may not
transfer. -/
def link (s t : I) (P : C s) (Q : C t) : Prop :=
  s ≠ t ∧ V.Precedes s t ∧ V.image s P = V.image t Q

/-- The drop of `P` on the chain `i`, the target morphism $F_i(P) \to \mathbf{1}$, read back
into `C i` as a pair (domain, codomain). -/
def dropType (i : I) (P : C i) : C i × C i := readBack (V.variance i) (P, 𝟙_ (C i))

/-- The grab of `Q` on the chain `i`, the target morphism $\mathbf{1} \to F_i(Q)$, read back
into `C i` as a pair (domain, codomain). -/
def grabType (i : I) (Q : C i) : C i × C i := readBack (V.variance i) (𝟙_ (C i), Q)

variable [DecidableEq I]

/-- The domain of the transfer from `P` on `s` to `Q` on `t`: the domain of the drop on `s`,
the domain of the grab on `t`, and the unit on every other chain. -/
def transferSource (s t : I) (P : C s) (Q : C t) : ∀ i, C i :=
  Function.update (Function.update (fun i => 𝟙_ (C i)) s (V.dropType s P).1) t
    (V.grabType t Q).1

/-- The codomain of the transfer from `P` on `s` to `Q` on `t`: the codomain of the drop on
`s`, the codomain of the grab on `t`, and the unit on every other chain. -/
def transferTarget (s t : I) (P : C s) (Q : C t) : ∀ i, C i :=
  Function.update (Function.update (fun i => 𝟙_ (C i)) s (V.dropType s P).2) t
    (V.grabType t Q).2

/-- The transfers. The transfer of the slot `α` drops `P` on `s` and grabs `Q` on `t`, read
back through the variance of each functor. -/
inductive Transfer : (∀ i, C i) → (∀ i, C i) → Type (max w u)
  | mk (α : UID) (s t : I) (P : C s) (Q : C t) (h : V.link s t P Q) :
      Transfer (V.transferSource s t P Q) (V.transferTarget s t P Q)

section FourCases

variable {V} {s t : I}

private theorem update_unit_unit :
    Function.update (Function.update (fun i => 𝟙_ (C i)) s (𝟙_ (C s))) t (𝟙_ (C t)) =
      fun i => 𝟙_ (C i) := by
  rw [Function.update_eq_self, Function.update_eq_self]

private theorem update_unit_left (Q : C t) :
    Function.update (Function.update (fun i => 𝟙_ (C i)) s (𝟙_ (C s))) t Q =
      Function.update (fun i => 𝟙_ (C i)) t Q := by
  rw [Function.update_eq_self]

private theorem update_unit_right (hst : s ≠ t) (P : C s) :
    Function.update (Function.update (fun i => 𝟙_ (C i)) s P) t (𝟙_ (C t)) =
      Function.update (fun i => 𝟙_ (C i)) s P := by
  rw [Function.update_eq_self_iff]
  exact (Function.update_of_ne hst.symm P (fun i => 𝟙_ (C i))).symm

/-- A covariant source and a covariant target: the transfer has the type
$P \boxtimes \mathbf{1} \to \mathbf{1} \boxtimes Q$, the transfer of the taped category. -/
theorem transfer_covariant_covariant (hst : s ≠ t) (hs : V.variance s = covariant)
    (ht : V.variance t = covariant) (P : C s) (Q : C t) :
    V.transferSource s t P Q = Function.update (fun i => 𝟙_ (C i)) s P ∧
      V.transferTarget s t P Q = Function.update (fun i => 𝟙_ (C i)) t Q := by
  refine ⟨?_, ?_⟩ <;>
    simp only [transferSource, transferTarget, dropType, grabType, hs, ht, readBack_covariant,
      update_unit_right hst, update_unit_left]

/-- A covariant source and a contravariant target: both objects are in the domain, and the
transfer has the type $P \boxtimes Q^{\mathrm{op}} \to \mathbf{1} \boxtimes \mathbf{1}$.
The transfer $\tau(P)$ of $\mathcal{M}(\mathcal{C})$ is of this kind. -/
theorem transfer_covariant_contravariant (hs : V.variance s = covariant)
    (ht : V.variance t = contravariant) (P : C s) (Q : C t) :
    V.transferSource s t P Q =
        Function.update (Function.update (fun i => 𝟙_ (C i)) s P) t Q ∧
      V.transferTarget s t P Q = fun i => 𝟙_ (C i) := by
  refine ⟨?_, ?_⟩ <;>
    simp only [transferSource, transferTarget, dropType, grabType, hs, ht, readBack_covariant,
      readBack_contravariant, Prod.swap_prod_mk, update_unit_unit]

/-- A contravariant source and a covariant target: both objects are in the codomain, and
the transfer has the type $\mathbf{1} \boxtimes \mathbf{1} \to P^{\mathrm{op}} \boxtimes Q$.
-/
theorem transfer_contravariant_covariant (hs : V.variance s = contravariant)
    (ht : V.variance t = covariant) (P : C s) (Q : C t) :
    V.transferSource s t P Q = (fun i => 𝟙_ (C i)) ∧
      V.transferTarget s t P Q =
        Function.update (Function.update (fun i => 𝟙_ (C i)) s P) t Q := by
  refine ⟨?_, ?_⟩ <;>
    simp only [transferSource, transferTarget, dropType, grabType, hs, ht, readBack_covariant,
      readBack_contravariant, Prod.swap_prod_mk, update_unit_unit]

/-- A contravariant source and a contravariant target: the transfer has the type
$\mathbf{1} \boxtimes Q^{\mathrm{op}} \to P^{\mathrm{op}} \boxtimes \mathbf{1}$, so in the
chain categories the object moves from `t` to `s`. -/
theorem transfer_contravariant_contravariant (hst : s ≠ t)
    (hs : V.variance s = contravariant) (ht : V.variance t = contravariant) (P : C s)
    (Q : C t) :
    V.transferSource s t P Q = Function.update (fun i => 𝟙_ (C i)) t Q ∧
      V.transferTarget s t P Q = Function.update (fun i => 𝟙_ (C i)) s P := by
  refine ⟨?_, ?_⟩ <;>
    simp only [transferSource, transferTarget, dropType, grabType, hs, ht,
      readBack_contravariant, Prod.swap_prod_mk, update_unit_right hst, update_unit_left]

end FourCases

omit [DecidableEq I] in
/-- Every list of transfers that go down the preorder, one transfer to a step, has a
schedule. The condition that equivalent chains share a variance is a field of the data, so
`schedulable_of_allowed` applies to every MDHTC. -/
theorem schedulable {ts : List (StepTransfer I)} (hts : @Allowed I V.order ts) :
    Schedulable V.variance ts :=
  @schedulable_of_allowed I V.order V.variance V.phasesShareDirection ts hts

end VariantTapedData

/-- The multidirectional heterogeneous taped category of the data `V`: the free taped
category whose chain `i` holds `C i` and whose transfers are `V.Transfer`. -/
abbrev VariantTaped {I : Type w} [DecidableEq I] {C : I → Type u}
    [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)] {T : Type u'} [Category.{v'} T]
    [MonoidalCategory T] (V : VariantTapedData I C T) :=
  FreeDirectedTapedCategory C V.Transfer

namespace VariantTaped

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {T : Type u'} [Category.{v'} T] [MonoidalCategory T]
variable (V : VariantTapedData I C T)

/-- The transfer $\tau(P_s, P_t)^s_t$ of the slot `α`. -/
def transfer (α : UID) (s t : I) (P : C s) (Q : C t) (h : V.link s t P Q) :
    (⟨V.transferSource s t P Q⟩ : VariantTaped V) ⟶ ⟨V.transferTarget s t P Q⟩ :=
  FreeDirectedTapedCategory.transfer (.mk α s t P Q h)

end VariantTaped

namespace FreeDirectedTapedCategory

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)]
variable {Tr Tr' : (∀ i, C i) → (∀ i, C i) → Type z}

/-- The base functor is strict: its tensor structure morphism is the identity. -/
theorem base_μ (X Y : ∀ i, C i) :
    Functor.LaxMonoidal.μ (base (C := C) (Transfer := Tr)) X Y = 𝟙 _ := rfl

/-- The inverse tensor structure morphism of the base functor is the identity. -/
theorem base_δ (X Y : ∀ i, C i) :
    Functor.OplaxMonoidal.δ (base (C := C) (Transfer := Tr)) X Y = 𝟙 _ := rfl

/-- Two free taped categories over the same chains, with transfer maps `τ` and `τ'` that
are inverse to each other, are isomorphic. The functors given by the lift principle with
the base functor compose to the identity when `τ'` undoes `τ` on each transfer. -/
theorem lift_base_comp_lift_base
    (τ : ∀ {X Y : ∀ i, C i}, Tr X Y →
      ((⟨X⟩ : FreeDirectedTapedCategory C Tr') ⟶ ⟨Y⟩))
    (τ' : ∀ {X Y : ∀ i, C i}, Tr' X Y →
      ((⟨X⟩ : FreeDirectedTapedCategory C Tr) ⟶ ⟨Y⟩))
    (h : ∀ {X Y : ∀ i, C i} (t : Tr X Y), (lift base τ').map (τ t) = transfer t) :
    lift base τ ⋙ lift base τ' = 𝟭 _ := by
  have hmap : ∀ {X Y : FreeDirectedTapedCategory C Tr} (f : X ⟶ Y),
      (lift base τ').map ((lift base τ).map f) = f := by
    rintro X Y ⟨e⟩
    induction e with
    | base f => rfl
    | transfer t => exact h t
    | comp f g ihf ihg =>
      change (lift base τ').map ((lift base τ).map (homOf f ≫ homOf g)) = homOf f ≫ homOf g
      rw [Functor.map_comp, Functor.map_comp]
      exact congrArg₂ (· ≫ ·) (ihf (homOf f)) (ihg (homOf g))
    | tensor f g ihf ihg =>
      change (lift base τ').map ((lift base τ).map (homOf f ⊗ₘ homOf g)) =
        homOf f ⊗ₘ homOf g
      erw [lift_map_tensorHom, base_δ, base_μ, Category.id_comp, Category.comp_id,
        lift_map_tensorHom, base_δ, base_μ, Category.id_comp, Category.comp_id]
      exact congrArg₂ (· ⊗ₘ ·) (ihf (homOf f)) (ihg (homOf g))
  exact Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (hmap f))

/-- A morphism conjugated by two casts and then by their reverses is the morphism itself.
-/
private theorem eqToHom_conj_cancel {E : Type*} [Category E] {A B A' B' : E} (r : A = A')
    (r' : A' = A) (s' : B = B') (s : B' = B) (f : A ⟶ B) (M : A' ⟶ B')
    (hM : M = eqToHom r' ≫ f ≫ eqToHom s') : eqToHom r ≫ M ≫ eqToHom s = f := by
  subst hM r s'
  simp

/-- A morphism conjugated by two casts whose ends agree is the morphism itself. -/
private theorem eq_of_eqToHom_conj {E : Type*} [Category E] {A B : E} (p : A = A) (q : B = B)
    (f M : A ⟶ B) (hM : M = eqToHom p ≫ f ≫ eqToHom q) : M = f := by
  simp [hM]

end FreeDirectedTapedCategory

namespace VariantTapedData

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {T : Type u'} [Category.{v'} T] [MonoidalCategory T]
variable {S : MultidirectionalData I C T}

/-- The data `V` agrees with the existing `MultidirectionalData S` when its chains are the
chains `S.Chain i` of `S`, its preorder is that of `S`, its variances are the directions of
`S`, and its functors send each object of a chain to the image that `S.link` compares. -/
structure Agrees (S : MultidirectionalData I C T) (V : VariantTapedData I S.Chain T) :
    Prop where
  order_eq : V.order = S.order
  variance_eq : ∀ i, V.variance i = S.direction i
  image_eq : ∀ i (P : S.Chain i), V.image i P = (S.functor i).obj (Directed.toBase P)

variable {V : VariantTapedData I S.Chain T}

/-- Data that agree have the same condition on transfers. -/
theorem Agrees.link_iff (hV : V.Agrees S) (s t : I) (P : S.Chain s) (Q : S.Chain t) :
    V.link s t P Q ↔ S.link s t P Q := by
  unfold link MultidirectionalData.link Precedes MultidirectionalData.Precedes
  rw [hV.order_eq]
  simp only [hV.image_eq]

variable [DecidableEq I]

/-- The transfer read back from a drop and a grab has the domain that the existing
`MultidirectionalData.transferSource` gives. -/
theorem Agrees.transferSource_eq (hV : V.Agrees S) (s t : I) (P : S.Chain s)
    (Q : S.Chain t) : V.transferSource s t P Q = S.transferSource s t P Q := by
  simp only [transferSource, MultidirectionalData.transferSource, dropType, grabType,
    MultidirectionalData.domainPart, MultidirectionalData.codomainPart, hV.variance_eq,
    Directed.readBack_drop_fst, Directed.readBack_grab_fst]

/-- The transfer read back from a drop and a grab has the codomain that the existing
`MultidirectionalData.transferTarget` gives. -/
theorem Agrees.transferTarget_eq (hV : V.Agrees S) (s t : I) (P : S.Chain s)
    (Q : S.Chain t) : V.transferTarget s t P Q = S.transferTarget s t P Q := by
  simp only [transferTarget, MultidirectionalData.transferTarget, dropType, grabType,
    MultidirectionalData.domainPart, MultidirectionalData.codomainPart, hV.variance_eq,
    Directed.readBack_drop_snd, Directed.readBack_grab_snd]

end VariantTapedData

namespace VariantTaped

open FreeDirectedTapedCategory

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {T : Type u'} [Category.{v'} T] [MonoidalCategory T]
variable {S : MultidirectionalData I C T} {V : VariantTapedData I S.Chain T}

/-- The image of a transfer of `V` in `MultidirectionalTaped S`. -/
def transferToMultidirectional (hV : V.Agrees S) :
    ∀ {X Y : ∀ i, S.Chain i}, V.Transfer X Y →
      ((⟨X⟩ : MultidirectionalTaped S) ⟶ ⟨Y⟩)
  | _, _, .mk α s t P Q h =>
    eqToHom (congrArg FreeDirectedTapedCategory.mk (hV.transferSource_eq s t P Q)) ≫
      MultidirectionalTaped.transfer S α s t P Q ((hV.link_iff s t P Q).1 h) ≫
      eqToHom (congrArg FreeDirectedTapedCategory.mk (hV.transferTarget_eq s t P Q).symm)

/-- The image of a transfer of `S` in `VariantTaped V`. -/
def transferOfMultidirectional (hV : V.Agrees S) :
    ∀ {X Y : ∀ i, S.Chain i}, S.Transfer X Y → ((⟨X⟩ : VariantTaped V) ⟶ ⟨Y⟩)
  | _, _, .mk α s t P Q h =>
    eqToHom (congrArg FreeDirectedTapedCategory.mk (hV.transferSource_eq s t P Q).symm) ≫
      VariantTaped.transfer V α s t P Q ((hV.link_iff s t P Q).2 h) ≫
      eqToHom (congrArg FreeDirectedTapedCategory.mk (hV.transferTarget_eq s t P Q))

/-- The functor from `VariantTaped V` to `MultidirectionalTaped S`, the identity on base
morphisms, sending each transfer to the transfer of the same slot. -/
def toMultidirectional (hV : V.Agrees S) : VariantTaped V ⥤ MultidirectionalTaped S :=
  lift base (transferToMultidirectional hV)

/-- The functor from `MultidirectionalTaped S` to `VariantTaped V`, the identity on base
morphisms, sending each transfer to the transfer of the same slot. -/
def ofMultidirectional (hV : V.Agrees S) : MultidirectionalTaped S ⥤ VariantTaped V :=
  lift base (transferOfMultidirectional hV)

/-- `toMultidirectional` followed by `ofMultidirectional` is the identity functor. -/
theorem toMultidirectional_comp_ofMultidirectional (hV : V.Agrees S) :
    toMultidirectional hV ⋙ ofMultidirectional hV = 𝟭 _ := by
  refine lift_base_comp_lift_base _ _ ?_
  rintro _ _ ⟨α, s, t, P, Q, h⟩
  change (ofMultidirectional hV).map (eqToHom _ ≫ MultidirectionalTaped.transfer S α s t P Q _ ≫
    eqToHom _) = _
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact eqToHom_conj_cancel _ _ _ _ _ _ rfl

/-- `ofMultidirectional` followed by `toMultidirectional` is the identity functor. -/
theorem ofMultidirectional_comp_toMultidirectional (hV : V.Agrees S) :
    ofMultidirectional hV ⋙ toMultidirectional hV = 𝟭 _ := by
  refine lift_base_comp_lift_base _ _ ?_
  rintro _ _ ⟨α, s, t, P, Q, h⟩
  change (toMultidirectional hV).map (eqToHom _ ≫ VariantTaped.transfer V α s t P Q _ ≫
    eqToHom _) = _
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  exact eqToHom_conj_cancel _ _ _ _ _ _ rfl

/-- `VariantTaped V` and `MultidirectionalTaped S` are isomorphic categories when `V` agrees
with `S`. The two functors are the identity on base morphisms and on the slots of
transfers, and they compose to the identity functor in both orders, so the equivalence is
an isomorphism of categories. Every result proved for `MultidirectionalTaped S` transfers
along it. -/
def equivalence (hV : V.Agrees S) : VariantTaped V ≌ MultidirectionalTaped S :=
  CategoryTheory.Equivalence.mk (toMultidirectional hV) (ofMultidirectional hV)
    (eqToIso (toMultidirectional_comp_ofMultidirectional hV).symm)
    (eqToIso (ofMultidirectional_comp_toMultidirectional hV))

/-- `toMultidirectional` is the identity on base morphisms. -/
@[simp]
theorem toMultidirectional_baseHom (hV : V.Agrees S) {X Y : ∀ i, S.Chain i} (f : X ⟶ Y) :
    (toMultidirectional hV).map (baseHom (Transfer := V.Transfer) (X := ⟨X⟩) (Y := ⟨Y⟩) f) =
      baseHom (Transfer := S.Transfer) (X := ⟨X⟩) (Y := ⟨Y⟩) f := rfl

end VariantTaped

namespace VariantTapedData

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {T : Type u'} [Category.{v'} T] [MonoidalCategory T]

/-- Every `MultidirectionalData` that satisfies the paper's side condition `Ordered` gives
data in the terms of the ruling. The chain `i` holds `S.Chain i`, which is `C i` or
`(C i)ᵒᵖ`, and its functor is `S.functor i` read through `Directed.unDirect`. On a reverse
chain this functor is contravariant from `(C i)ᵒᵖ` to `T`. The side condition is the
condition that equivalent chains share a direction, by
`MultidirectionalData.ordered_iff_phasesShareDirection`. -/
def ofMultidirectionalData (S : MultidirectionalData I C T) (hS : S.Ordered) :
    VariantTapedData I S.Chain T where
  order := S.order
  variance := S.direction
  functor i := Directed.unDirect (S.direction i) (C i) ⋙ S.functor i
  functorMonoidal i :=
    letI := S.functorMonoidal i
    inferInstance
  phasesShareDirection := (S.ordered_iff_phasesShareDirection).1 hS

/-- The data built from `MultidirectionalData` agree with it. -/
theorem ofMultidirectionalData_agrees (S : MultidirectionalData I C T) (hS : S.Ordered) :
    (ofMultidirectionalData S hS).Agrees S where
  order_eq := rfl
  variance_eq _ := rfl
  image_eq i P := congrArg (S.functor i).obj (Directed.unDirect_obj_ofBase _ P)

end VariantTapedData

section Instances

/-- The data of the multidirectional taped category $\mathcal{M}(\mathcal{C})$ of
the paper, Definition "Multidirectional Taped Category", in the
terms of the ruling. The forward chain holds `C` with the covariant identity functor. The
reverse chain holds `Cᵒᵖ` with the contravariant functor `unopUnop C`, which sends
$P^{\mathrm{op}}$ to $P$ and a morphism $g^{\mathrm{op}}$ to $g$. The functor `Cᵒᵖ ⥤ C`
that is the identity on objects does not exist in general, and the contravariant identity
is the functor `(Cᵒᵖ)ᵒᵖ ⥤ C` instead. The forward chain precedes the reverse chain. -/
def VariantTapedData.twoChain (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    VariantTapedData TwoChain (MultidirectionalData.twoChain C).Chain C where
  order := inferInstance
  variance := TwoChain.direction
  functor
    | .forward => 𝟭 C
    | .reverse => unopUnop C
  functorMonoidal
    | .forward => inferInstanceAs (𝟭 C).Monoidal
    | .reverse => inferInstanceAs (unopUnop C).Monoidal
  phasesShareDirection s t hst hts := by
    cases s <;> cases t
    · rfl
    · exact absurd hts TwoChain.not_reverse_le_forward
    · exact absurd hst TwoChain.not_reverse_le_forward
    · rfl

/-- The two-chain data of the ruling agree with `MultidirectionalData.twoChain`. -/
theorem VariantTapedData.twoChain_agrees (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    (VariantTapedData.twoChain C).Agrees (MultidirectionalData.twoChain C) where
  order_eq := rfl
  variance_eq _ := rfl
  image_eq i _ := by cases i <;> rfl

namespace VariantTaped

open MultidirectionalCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The isomorphism of categories between the two-chain instance of the ruling and the
multidirectional taped category $\mathcal{M}(\mathcal{C})$. -/
def twoChainEquivalence :
    VariantTaped (VariantTapedData.twoChain C) ≌ MultidirectionalCategory C :=
  equivalence (VariantTapedData.twoChain_agrees C)

variable {C}

/-- The general transfer from the forward chain to the reverse chain of the object `P`. Its
domain and codomain, read back from a drop on the covariant chain and a grab on the
contravariant chain, are $P \boxtimes P^{\mathrm{op}}$ and
$\mathbf{1} \boxtimes \mathbf{1}$ by definition. -/
def twoChainTransfer (α : UID) (P : C) :
    (⟨pair P P⟩ : VariantTaped (VariantTapedData.twoChain C)) ⟶ ⟨pair (𝟙_ C) (𝟙_ C)⟩ :=
  VariantTaped.transfer (VariantTapedData.twoChain C) α .forward .reverse P (op P)
    ⟨by decide, trivial, rfl⟩

/-- The general transfer from the forward chain to the reverse chain is the paper's
$\tau(P) : P \boxtimes P^{\mathrm{op}} \to \mathbf{1} \boxtimes \mathbf{1}$. -/
theorem twoChainEquivalence_transfer (α : UID) (P : C) :
    (twoChainEquivalence C).functor.map (twoChainTransfer α P) =
      MultidirectionalCategory.transfer α P := by
  exact FreeDirectedTapedCategory.eq_of_eqToHom_conj _ _ _ _ rfl

end VariantTaped

variable {I : Type w} [DecidableEq I]

/-- The data of the heterogeneous taped category $\boxtimes_{i \in I} (\mathcal{C}_i, F_i)$
in the terms of the ruling: every functor covariant and the preorder that relates every
pair of chains. This is the second special case of the appendix. -/
def VariantTapedData.heterogeneous {C : I → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, MonoidalCategory (C i)] {T : Type u'} [Category.{v'} T] [MonoidalCategory T]
    (F : ∀ i, C i ⥤ T) [∀ i, (F i).Monoidal] :
    VariantTapedData I (MultidirectionalData.heterogeneous (I := I) F).Chain T where
  order := indiscretePreorder I
  variance _ := covariant
  functor := F
  functorMonoidal i := (inferInstance : (F i).Monoidal)
  phasesShareDirection := @phasesShareDirection_of_constant I (indiscretePreorder I) _
    (fun _ _ => rfl)

omit [DecidableEq I] in
/-- The heterogeneous data of the ruling agree with `MultidirectionalData.heterogeneous`.
-/
theorem VariantTapedData.heterogeneous_agrees {C : I → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, MonoidalCategory (C i)] {T : Type u'} [Category.{v'} T] [MonoidalCategory T]
    (F : ∀ i, C i ⥤ T) [∀ i, (F i).Monoidal] :
    (VariantTapedData.heterogeneous F).Agrees (MultidirectionalData.heterogeneous (I := I) F)
    where
  order_eq := rfl
  variance_eq _ := rfl
  image_eq _ _ := rfl

/-- The heterogeneous instance of the ruling maps to the heterogeneous taped category
`HeterogeneousTaped F`, through `MultidirectionalTaped.toHeterogeneous`. -/
def VariantTaped.toHeterogeneous {C : I → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, MonoidalCategory (C i)] {T : Type u'} [Category.{v'} T] [MonoidalCategory T]
    (F : ∀ i, C i ⥤ T) [∀ i, (F i).Monoidal] :
    VariantTaped (VariantTapedData.heterogeneous (I := I) F) ⥤ HeterogeneousTaped F :=
  VariantTaped.toMultidirectional (VariantTapedData.heterogeneous_agrees F) ⋙
    MultidirectionalTaped.toHeterogeneous F

/-- The data of the taped category `Taped I C` in the terms of the ruling: every chain
holding `C`, every functor the covariant identity, and the preorder that relates every
pair of chains. This is the first special case of the appendix. -/
abbrev VariantTapedData.taped (I : Type w) [DecidableEq I] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] :
    VariantTapedData I (MultidirectionalData.taped I C).Chain C :=
  VariantTapedData.heterogeneous (fun _ => 𝟭 C)

/-- The taped category maps to the taped instance of the ruling. -/
def Taped.toVariant (I : Type w) [DecidableEq I] (C : Type u) [Category.{v} C]
    [MonoidalCategory C] : Taped I C ⥤ VariantTaped (VariantTapedData.taped I C) :=
  Taped.toMultidirectional I C ⋙
    VariantTaped.ofMultidirectional (VariantTapedData.heterogeneous_agrees (fun _ => 𝟭 C))

end Instances

/-- The three chains of a training step: the forward pass, the reverse pass of
backpropagation, and the update of the parameters that follows it. -/
inductive ThreePhase
  | forward
  | reverse
  | update
  deriving DecidableEq, Repr

namespace ThreePhase

/-- The position of each chain in the order of the phases. -/
def rank : ThreePhase → ℕ
  | forward => 0
  | reverse => 1
  | update => 2

/-- Distinct chains have distinct positions. -/
theorem rank_injective : Function.Injective rank := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- The order forward before reverse before update. -/
instance : PartialOrder ThreePhase := PartialOrder.lift rank rank_injective

instance decidableLE : ∀ a b : ThreePhase, Decidable (a ≤ b) :=
  fun a b => inferInstanceAs (Decidable (rank a ≤ rank b))

/-- The variance of each chain: the reverse pass is contravariant, and the forward pass and
the update are covariant. -/
def variance : ThreePhase → CovariantOrContravariant
  | forward => covariant
  | reverse => contravariant
  | update => covariant

end ThreePhase

/-- The data of the three-phase category, forward before reverse before forward, over a
monoidal category `C`. Each chain holds `C` or `Cᵒᵖ` according to its variance, with the
covariant identity or the contravariant identity `unopUnop C` as its functor. The order is
a partial order, so each phase is one chain and the phases share their variances. -/
def VariantTapedData.threePhase (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    VariantTapedData ThreePhase (fun i => Directed (ThreePhase.variance i) C) C where
  order := inferInstance
  variance := ThreePhase.variance
  functor
    | .forward => 𝟭 C
    | .reverse => unopUnop C
    | .update => 𝟭 C
  functorMonoidal
    | .forward => inferInstanceAs (𝟭 C).Monoidal
    | .reverse => inferInstanceAs (unopUnop C).Monoidal
    | .update => inferInstanceAs (𝟭 C).Monoidal
  phasesShareDirection := phasesShareDirection_of_partialOrder _

namespace ThreePhase

/-- The transfers of one training step: the forward pass saves an activation for the
reverse pass at the step 1, the reverse pass passes a gradient to the update at the step 2,
and the forward pass passes the parameters to the update at the step 3. -/
def trainingStep : List (StepTransfer ThreePhase) :=
  [⟨1, forward, reverse, by decide⟩, ⟨2, reverse, update, by decide⟩,
    ⟨3, forward, update, by decide⟩]

/-- The transfers of the training step go down the order, one to a step. -/
theorem trainingStep_allowed : Allowed trainingStep := by
  refine ⟨?_, ?_⟩
  · intro a ha b hb e
    simp only [trainingStep, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all
  · intro x hx
    simp only [trainingStep, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> decide

/-- The training step has a schedule. -/
theorem trainingStep_schedulable (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    Schedulable (VariantTapedData.threePhase C).variance trainingStep :=
  (VariantTapedData.threePhase C).schedulable trainingStep_allowed

end ThreePhase

end LeanNCD
