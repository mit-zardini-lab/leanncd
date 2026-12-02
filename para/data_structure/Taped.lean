/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
Cleaned up by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.data_structure.FreeTaped
import data_structure.UID

/-!
# The free taped category

`FreeTapedCategory C link` is the free construction behind the taped category of *Models
are Morphisms* (the paper, Definition "Taped Category", and
the paper) and the heterogeneous taped category
(the paper). the diagram library's counterpart is
`para/data_structure/MultiCategory.py`, which holds one expression per chain.

`FreeTapedCategory C link` is the case of `FreeDirectedTapedCategory` of
`para/data_structure/FreeTaped.lean` whose transfers have the type
`onChain s P ⟶ onChain t Q`. A transfer of the slot `α` from `P` on the chain `s` to `Q` on
the chain `t` exists when `link s t P Q` holds, and `TapedTransfer link` is the type of
these transfers. The objects, the expressions, the relations and the monoidal structure are
those of `FreeDirectedTapedCategory`, and the namespace `FreeTapedCategory` exports their
names.

The main results are the sliding of transfers, `FreeTapedCategory.transfer_sliding`, and
the lift principle, `FreeTapedCategory.lift` with `FreeTapedCategory.lift_monoidal` and
`FreeTapedCategory.functor_ext`, in which the image of a transfer is given for each slot,
chains and objects. The functors `FreeTapedCategory.linkMap` and
`FreeTapedCategory.chainwiseMap` are built with the lift principle. `Taped I C` is the taped
category.

`FreeTapedCategory` is the free construction, over monoidal chains. The heterogeneous taped
category of the authors' ruling of 2026-11-26 is `HTC` in `para/data_structure/HTC.lean`, the
quotient of the free construction by the naturality of the chainwise braiding at transfers,
over symmetric monoidal chains and target. Its case with identity functors is `TapedHTC`.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe w v u v' u'

variable {I : Type w} [DecidableEq I] {C : I → Type u}

/-- The family with the object `P` on the chain `s` and the unit on every other chain. The
paper writes it as the case expression $\boxtimes_{i \in I} (P \text{ if } i = s,
\ \mathbf{1} \text{ else})$ in the type of a transfer. -/
def onChain [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)] (s : I) (P : C s) :
    ∀ i, C i :=
  Function.update (fun i => 𝟙_ (C i)) s P

section onChain

variable [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]

/-- The family `onChain s P` holds `P` on the chain `s`. -/
theorem onChain_self (s : I) (P : C s) : onChain s P s = P :=
  Function.update_self s P _

/-- The family `onChain s P` holds the unit on every chain other than `s`. -/
theorem onChain_of_ne {s i : I} (P : C s) (h : i ≠ s) : onChain s P i = 𝟙_ (C i) :=
  Function.update_of_ne h P _

end onChain

/-- The transfers of the free taped category. `TapedTransfer.mk α s t P Q h` is the transfer
$\tau^\alpha$ of the slot `α`, which drops `P` on the chain `s` and grabs `Q` on the chain
`t`, from `onChain s P` to `onChain t Q`. It exists when `link s t P Q` holds. -/
inductive TapedTransfer [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]
    (link : ∀ s t : I, C s → C t → Prop) : (∀ i, C i) → (∀ i, C i) → Type (max w u)
  | mk (α : UID) (s t : I) (P : C s) (Q : C t) (h : link s t P Q) :
      TapedTransfer link (onChain s P) (onChain t Q)

/-- The free taped category over the chains `C i` whose transfers are permitted by `link`.
It is the case of `FreeDirectedTapedCategory` whose transfers have the type
`onChain s P ⟶ onChain t Q`, one for each slot and each `P` and `Q` with `link s t P Q`.
An object is an `I`-family of objects written $\boxtimes_{i \in I} X_i$ in the paper. The
relation `link` is a parameter of the type so that each choice of `link` carries its own
category instance. -/
abbrev FreeTapedCategory (C : I → Type u) [∀ i, Category.{v} (C i)]
    [∀ i, MonoidalCategory (C i)] (link : ∀ s t : I, C s → C t → Prop) :=
  FreeDirectedTapedCategory C (TapedTransfer link)

namespace FreeTapedCategory

export FreeDirectedTapedCategory (mk ext ext_iff Expression HomEquiv setoidHom category
  homOf homOf_comp baseHom id_eq_baseHom baseHom_comp baseHom_id base base_obj base_map
  tensorHom baseIso monoidalCategoryStruct tensorObj_chains tensorUnit_chains
  associator_hom_eq leftUnitor_hom_eq rightUnitor_hom_eq baseHom_tensor baseHom_whiskerRight
  baseHom_whiskerLeft base_monoidal)

variable [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]
variable {link : ∀ s t : I, C s → C t → Prop}

/-- The free taped category is a monoidal category, with the chainwise monoidal structure
of `FreeDirectedTapedCategory.monoidalCategory`. -/
abbrev monoidalCategory : MonoidalCategory (FreeTapedCategory C link) :=
  FreeDirectedTapedCategory.monoidalCategory

/-- The transfer $\tau^\alpha$ of the slot `α`, which carries `P` on the chain `s` to `Q`
on the chain `t`. The paper writes $\tau(P_s, P_t)^s_t$ in the heterogeneous case and
$\tau(P)^\alpha_{s,t}$ in the named taped case. -/
def transfer (α : UID) (s t : I) (P : C s) (Q : C t) (h : link s t P Q) :
    (⟨onChain s P⟩ : FreeTapedCategory C link) ⟶ ⟨onChain t Q⟩ :=
  FreeDirectedTapedCategory.transfer (.mk α s t P Q h)

theorem transfer_eq (α : UID) (s t : I) (P : C s) (Q : C t) (h : link s t P Q) :
    transfer α s t P Q h = FreeDirectedTapedCategory.transfer (.mk α s t P Q h) := rfl

section Sliding

variable [∀ i, BraidedCategory (C i)]

/-- The transfer over auxiliary objects `X`, as the taped category of
the paper states it,
$\tau(P)^s_t : \boxtimes_i (X_i \otimes P_{[i = s]}) \to \boxtimes_i (P_{[i = t]} \otimes
X_i)$. It is the bare transfer beside the identity of `X`, followed by the symmetry of the
chains. -/
def transferOver (X : ∀ i, C i) (α : UID) (s t : I) (P : C s) (Q : C t) (h : link s t P Q) :
    ((⟨X⟩ : FreeTapedCategory C link) ⊗ ⟨onChain s P⟩) ⟶ ⟨onChain t Q⟩ ⊗ ⟨X⟩ :=
  ((⟨X⟩ : FreeTapedCategory C link) ◁ transfer α s t P Q h) ≫
    baseHom (β_ X (onChain t Q)).hom

/-- The sliding of transfers (the paper, item "Sliding
Transfers"): a base morphism beside the source of a transfer slides to the target. The
statement holds in the free taped category without a relation of its own, since it follows
from bifunctoriality and the naturality of the symmetry of the chains. -/
theorem transfer_sliding {X Y : ∀ i, C i} (f : X ⟶ Y) (α : UID) (s t : I) (P : C s)
    (Q : C t) (h : link s t P Q) :
    (baseHom (X := ⟨X⟩) (Y := ⟨Y⟩) f ▷ ⟨onChain s P⟩) ≫ transferOver Y α s t P Q h =
      transferOver X α s t P Q h ≫ (⟨onChain t Q⟩ ◁ baseHom (X := ⟨X⟩) (Y := ⟨Y⟩) f) := by
  simp only [transferOver, Category.assoc]
  rw [← whisker_exchange_assoc]
  congr 1
  rw [← baseHom_whiskerRight (X := ⟨X⟩) (Y := ⟨Y⟩) f ⟨onChain t Q⟩,
    ← baseHom_whiskerLeft ⟨onChain t Q⟩ (Y := ⟨X⟩) (Z := ⟨Y⟩) f, ← baseHom_comp,
    ← baseHom_comp]
  congr 1
  exact BraidedCategory.braiding_naturality_left f (onChain t Q)

end Sliding

section Lift

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
variable (B : (∀ i, C i) ⥤ D) [B.Monoidal]
variable (τ : ∀ (_ : UID) (s t : I) (P : C s) (Q : C t), link s t P Q →
  (B.obj (onChain s P) ⟶ B.obj (onChain t Q)))

/-- The image of each transfer, read from the image `τ α s t P Q h` given for each slot,
chains and objects. -/
def liftTransfer : ∀ {X Y : ∀ i, C i}, TapedTransfer link X Y → (B.obj X ⟶ B.obj Y)
  | _, _, .mk α s t P Q h => τ α s t P Q h

/-- The lift principle of the free taped category, `FreeDirectedTapedCategory.lift` with the
image of each transfer given for each slot, chains and objects. A strong monoidal functor `B`
out of the chainwise product category and a choice `τ` of image for each transfer determine a
functor out of the free taped category. No condition on `τ` is needed, since every relation
of the free taped category is a law of monoidal categories. The cut of the paper takes `B` to
be the evaluation at a chain, and the glue takes `B` to be the monoidal product of the
chains. -/
def lift : FreeTapedCategory C link ⥤ D :=
  FreeDirectedTapedCategory.lift B (liftTransfer B τ)

@[simp]
theorem lift_obj (X : FreeTapedCategory C link) : (lift B τ).obj X = B.obj X.chains := rfl

@[simp]
theorem lift_map_base {X Y : ∀ i, C i} (f : X ⟶ Y) :
    (lift B τ).map (base.map f : (⟨X⟩ : FreeTapedCategory C link) ⟶ ⟨Y⟩) = B.map f := rfl

@[simp]
theorem lift_map_transfer (α : UID) (s t : I) (P : C s) (Q : C t) (h : link s t P Q) :
    (lift B τ).map (transfer α s t P Q h) = τ α s t P Q h := rfl

open Functor.LaxMonoidal Functor.OplaxMonoidal in
/-- The lift sends a product of morphisms to the product of the images, conjugated by the
structure isomorphisms of `B`. -/
theorem lift_map_tensorHom {X Y X' Y' : FreeTapedCategory C link} (f : X ⟶ Y)
    (g : X' ⟶ Y') :
    (lift B τ).map (f ⊗ₘ g) =
      δ B _ _ ≫ ((lift B τ).map f ⊗ₘ (lift B τ).map g) ≫ μ B _ _ :=
  FreeDirectedTapedCategory.lift_map_tensorHom B _ f g

/-- The functor given by the lift principle is strong monoidal, with the structure
isomorphisms of `B`. -/
instance lift_monoidal : (lift (link := link) B τ).Monoidal :=
  FreeDirectedTapedCategory.lift_monoidal B _

omit [MonoidalCategory D] in
/-- Two functors out of the free taped category are equal when they agree on objects, on
base morphisms, on transfers, and on products of morphisms. -/
theorem functor_ext {F G : FreeTapedCategory C link ⥤ D}
    (hobj : ∀ X, F.obj X = G.obj X)
    (hbase : ∀ {X Y : ∀ i, C i} (f : X ⟶ Y),
      F.map (base.map f : (⟨X⟩ : FreeTapedCategory C link) ⟶ ⟨Y⟩) =
        eqToHom (hobj _) ≫ G.map (base.map f) ≫ eqToHom (hobj _).symm)
    (htransfer : ∀ (α : UID) (s t : I) (P : C s) (Q : C t) (h : link s t P Q),
      F.map (transfer α s t P Q h) =
        eqToHom (hobj _) ≫ G.map (transfer α s t P Q h) ≫ eqToHom (hobj _).symm)
    (htensor : ∀ {X Y X' Y' : FreeTapedCategory C link} (f : X ⟶ Y) (g : X' ⟶ Y'),
      F.map f = eqToHom (hobj _) ≫ G.map f ≫ eqToHom (hobj _).symm →
      F.map g = eqToHom (hobj _) ≫ G.map g ≫ eqToHom (hobj _).symm →
      F.map (f ⊗ₘ g) = eqToHom (hobj _) ≫ G.map (f ⊗ₘ g) ≫ eqToHom (hobj _).symm) :
    F = G :=
  FreeDirectedTapedCategory.functor_ext hobj hbase
    (fun t => match t with | .mk α s t P Q h => htransfer α s t P Q h) htensor

end Lift

/-- A transfer permitted by `link` is permitted by any weaker relation `link'`, so the
identity on base morphisms and transfers is a functor between the two free taped
categories. It is built with `FreeTapedCategory.lift`. -/
def linkMap {link' : ∀ s t : I, C s → C t → Prop}
    (hlink : ∀ s t P Q, link s t P Q → link' s t P Q) :
    FreeTapedCategory C link ⥤ FreeTapedCategory C link' :=
  lift base (fun α s t P Q h => transfer α s t P Q (hlink s t P Q h))

section Chainwise

variable {C' : I → Type u'} [∀ i, Category.{v'} (C' i)] [∀ i, MonoidalCategory (C' i)]
variable (G : ∀ i, C i ⥤ C' i) [∀ i, (G i).Monoidal]

/-- A family of strong monoidal functors sends the family with `P` on the chain `s` to the
family with `G s P` on the chain `s`, up to the unit isomorphisms of the other chains. -/
def onChainMapIso (s : I) (P : C s) :
    (fun i => (G i).obj (onChain s P i)) ≅ onChain s ((G s).obj P) :=
  Pi.isoMk fun i =>
    if h : i = s then by
      subst h
      exact (G i).mapIso (eqToIso (onChain_self i P)) ≪≫ eqToIso (onChain_self i _).symm
    else
      (G i).mapIso (eqToIso (onChain_of_ne P h)) ≪≫ (Functor.Monoidal.εIso (G i)).symm ≪≫
        eqToIso (onChain_of_ne _ h).symm

/-- The functor between free taped categories induced by a family of strong monoidal
functors `G i : C i ⥤ C' i`, one on each chain. It sends a base morphism to the base
morphism of the images and a transfer of `P` and `Q` to the transfer of `G s P` and
`G t Q`, which `hG` permits. Lifting a taped expression over an axis, chain by chain, is a
functor of this form. -/
def chainwiseMap {link' : ∀ s t : I, C' s → C' t → Prop}
    (hG : ∀ s t P Q, link s t P Q → link' s t ((G s).obj P) ((G t).obj Q)) :
    FreeTapedCategory C link ⥤ FreeTapedCategory C' link' :=
  lift (Functor.pi' (fun i => Pi.eval C i ⋙ G i) ⋙ base) (fun α s t P Q h =>
    baseHom (X := ⟨_⟩) (Y := ⟨_⟩) (onChainMapIso G s P).hom ≫
      transfer α s t ((G s).obj P) ((G t).obj Q) (hG s t P Q h) ≫
      baseHom (X := ⟨_⟩) (Y := ⟨_⟩) (onChainMapIso G t Q).inv)

end Chainwise

end FreeTapedCategory

/-- The `I`-fold taped category $\boxtimes_{i \in I} \mathcal{C}$ of
the paper, Definition "Taped Category". Every chain holds the
monoidal category `C`, and a transfer carries one object `P` between two distinct chains,
so a transfer exists from `P` on `s` to `Q` on `t` when `s ≠ t` and `P = Q`. -/
def tapedLink (I : Type w) (C : Type u) : I → I → C → C → Prop :=
  fun s t P Q => s ≠ t ∧ P = Q

/-- The taped category over the chains `I` and the monoidal category `C`. -/
abbrev Taped (I : Type w) [DecidableEq I] (C : Type u) [Category.{v} C] [MonoidalCategory C] :=
  FreeTapedCategory (fun _ : I => C) (tapedLink I C)

/-- The transfer of the taped category, carrying `P` from the chain `s` to the chain `t`. -/
def Taped.transfer {I : Type w} [DecidableEq I] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] (α : UID) {s t : I} (hst : s ≠ t) (P : C) :
    (⟨onChain (C := fun _ => C) s P⟩ : Taped I C) ⟶ ⟨onChain (C := fun _ => C) t P⟩ :=
  FreeTapedCategory.transfer (C := fun _ => C) α s t P P
    (show tapedLink I C s t P P from ⟨hst, rfl⟩)

end LeanNCD
