/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.algebra.GlueCoherence

/-!
# The inner broadcast of a taped category

*Models are Morphisms* (the paper, section "Broadcasting the
Taped Category") reads a broadcast over a heterogeneous taped category such as
$\mathbf{BS} \boxtimes \mathbf{BS}^{\mathrm{det}}$ as the lift of every chain, and says that
"a broadcast is distributive over tapes". The lift of a seed on the chain of $\mathbf{BS}$
is a seed for each index, which the paper calls the inner broadcast. the diagram library's counterpart
is the lift of a seed of an inner slot in `para/registries/object_lift.py`, which prepends
the lifted axes to the array the seed reads.

`innerBroadcast n` lifts every chain over an axis of size `n` with
`FreeTapedCategory.chainwiseMap` of the functors `liftFunctor (C i) n`. It sends a base
family to the family of lifts and a transfer of `P` to a transfer of $[P; n]$, so a
transfer is lifted as one transfer of the lifted object. A transfer of the lifted category
must still be permitted by the relation `link'` of the target, which is the hypothesis
`hG` of `chainwiseMap`. For the heterogeneous taped category the hypothesis follows when
every $F_i$ commutes with the lift on objects, which `LiftCommutes` states.

The glue of the inner broadcast is the lift of the glue, `glueInnerBroadcastIso`. The
isomorphism is natural at a transfer for any braided target, `glueInnerBroadcast_transfer`.
It is compatible with the monoidal product, `glueInnerBroadcast_μ`, when the braiding of
the target is symmetric and every $F_i$ preserves the braiding. The isomorphism is built
from both facts, so it carries the same two hypotheses. `glueTapedInnerBroadcastIso`
concludes that the glue of the inner broadcast of the taped category over a symmetric
category is the lift of its glue. The coherence lemmas about the product of chains, and the
propositions `BraidingSymmetric` and `PreservesBraiding` that state the two hypotheses, are
in `para/algebra/GlueCoherence.lean`.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe w v u v' u'

variable {I : Type w}

section Inner

variable [DecidableEq I]

variable {C : I → Type u} [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]
  [∀ i, BraidedCategory (C i)]

/-- The inner broadcast over an axis of size `n`, which lifts every chain of a free taped
category: $[\boxtimes_i \mathcal{C}_i; a]$ read as $\boxtimes_i [\mathcal{C}_i; a]$. The
hypothesis `hG` says that the lift of a permitted transfer is permitted. -/
def innerBroadcast (n : Nat) {link : ∀ s t : I, C s → C t → Prop}
    {link' : ∀ s t : I, C s → C t → Prop}
    (hG : ∀ s t P Q, link s t P Q →
      link' s t ((liftFunctor (C s) n).obj P) ((liftFunctor (C t) n).obj Q)) :
    FreeTapedCategory C link ⥤ FreeTapedCategory C link' :=
  FreeTapedCategory.chainwiseMap (fun i => liftFunctor (C i) n) hG

variable (n : Nat) {link : ∀ s t : I, C s → C t → Prop}
  {link' : ∀ s t : I, C s → C t → Prop}
  (hG : ∀ s t P Q, link s t P Q →
      link' s t ((liftFunctor (C s) n).obj P) ((liftFunctor (C t) n).obj Q))

/-- The inner broadcast is a strong monoidal functor, so it sends a product of taped
expressions to the product of the broadcasts. -/
instance : (innerBroadcast n hG).Monoidal :=
  inferInstanceAs (FreeTapedCategory.lift _ _).Monoidal

/-- The inner broadcast lifts the object of every chain. -/
@[simp]
theorem innerBroadcast_obj (X : FreeTapedCategory C link) :
    (innerBroadcast n hG).obj X = ⟨fun i => (liftFunctor (C i) n).obj (X.chains i)⟩ := rfl

/-- A broadcast is distributive over tapes on base morphisms: the broadcast of the base
morphism $\boxtimes_i f_i$ is the base morphism $\boxtimes_i [f_i; n]$. -/
theorem innerBroadcast_map_base {X Y : ∀ i, C i} (f : X ⟶ Y) :
    (innerBroadcast n hG).map
        (FreeTapedCategory.base.map f : (⟨X⟩ : FreeTapedCategory C link) ⟶ ⟨Y⟩) =
      FreeTapedCategory.base.map (X := fun i => (liftFunctor (C i) n).obj (X i))
        (Y := fun i => (liftFunctor (C i) n).obj (Y i)) (fun i => lift n (f i)) := rfl

/-- A broadcast is distributive over tapes on transfers: the broadcast of the transfer of
`P` on `s` to `Q` on `t` is the transfer of $[P; n]$ to $[Q; n]$ under the same slot,
between the lifted families, which `onChainMapIso` identifies with the families that hold
$[P; n]$ and $[Q; n]$ alone. -/
theorem innerBroadcast_map_transfer (α : UID) (s t : I) (P : C s) (Q : C t)
    (h : link s t P Q) :
    (innerBroadcast n hG).map (FreeTapedCategory.transfer α s t P Q h) =
      FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (fun i => liftFunctor (C i) n) s P).hom ≫
        FreeTapedCategory.transfer α s t ((liftFunctor (C s) n).obj P)
          ((liftFunctor (C t) n).obj Q) (hG s t P Q h) ≫
        FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (fun i => liftFunctor (C i) n) t Q).inv := rfl

/-- A broadcast is distributive over composites. -/
theorem innerBroadcast_map_comp {X Y Z : FreeTapedCategory C link} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    (innerBroadcast n hG).map (f ≫ g) =
      (innerBroadcast n hG).map f ≫ (innerBroadcast n hG).map g :=
  Functor.map_comp _ f g

/-- A broadcast is distributive over products, up to the structure isomorphisms of the
lift, which interleave the copies of the two factors by the braiding of each chain. -/
theorem innerBroadcast_map_tensor {X Y X' Y' : FreeTapedCategory C link} (f : X ⟶ Y)
    (g : X' ⟶ Y') :
    (innerBroadcast n hG).map (f ⊗ₘ g) =
      Functor.OplaxMonoidal.δ (innerBroadcast n hG) X X' ≫
        ((innerBroadcast n hG).map f ⊗ₘ (innerBroadcast n hG).map g) ≫
        Functor.LaxMonoidal.μ (innerBroadcast n hG) Y Y' :=
  Functor.Monoidal.map_tensor _ f g

end Inner

section LiftCommutes

variable {C : I → Type u} [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D]

/-- The functors `F i` of a heterogeneous taped category commute with the lift over an
axis of size `n` on objects: $F_i([P; n]) = [F_i(P); n]$. The equality holds when each
`F i` preserves the product and the unit of objects on the nose, as an inclusion of a
subcategory does (`LiftCommutes.of_strict`). -/
def LiftCommutes (F : ∀ i, C i ⥤ D) (n : Nat) : Prop :=
  ∀ i (P : C i), (F i).obj ((liftFunctor (C i) n).obj P) = (liftFunctor D n).obj ((F i).obj P)

/-- A functor that preserves the product and the unit of objects on the nose commutes
with the lift. -/
theorem LiftCommutes.of_strict (F : ∀ i, C i ⥤ D)
    (hunit : ∀ i, (F i).obj (𝟙_ (C i)) = 𝟙_ D)
    (htensor : ∀ i (X Y : C i), (F i).obj (X ⊗ Y) = (F i).obj X ⊗ (F i).obj Y) :
    ∀ n, LiftCommutes F n
  | 0 => fun i _ => hunit i
  | n + 1 => fun i P => by
      change (F i).obj ((liftFunctor (C i) n).obj P ⊗ P) = (liftFunctor D n).obj _ ⊗ _
      rw [htensor, LiftCommutes.of_strict F hunit htensor n i P]
      rfl

/-- The identity functors commute with every lift, so the homogeneous case of the
heterogeneous taped category satisfies `LiftCommutes`. -/
theorem LiftCommutes.id {C : Type u} [Category.{v} C] [MonoidalCategory C] (n : Nat) :
    LiftCommutes (fun _ : I => 𝟭 C) n := fun _ _ => rfl

/-- The lift of a transfer permitted in the heterogeneous taped category is permitted:
$F_s(P) = F_t(Q)$ gives $F_s([P; n]) = [F_s(P); n] = [F_t(Q); n] = F_t([Q; n])$. -/
theorem LiftCommutes.heterogeneousLink {F : ∀ i, C i ⥤ D} {n : Nat}
    (hF : LiftCommutes F n) (s t : I) (P : C s) (Q : C t)
    (h : heterogeneousLink F s t P Q) :
    heterogeneousLink F s t ((liftFunctor (C s) n).obj P) ((liftFunctor (C t) n).obj Q) := by
  change (F s).obj _ = (F t).obj _
  rw [hF s P, hF t Q, h]

/-- The lift of a transfer of the taped category is a transfer of the taped category. -/
theorem tapedLink_lift {C : Type u} [Category.{v} C] [MonoidalCategory C] (n : Nat)
    (s t : I) (P Q : C) (h : tapedLink I C s t P Q) :
    tapedLink I C s t ((liftFunctor C n).obj P) ((liftFunctor C n).obj Q) :=
  ⟨h.1, h.2 ▸ rfl⟩

end LiftCommutes

/-- The inner broadcast of the heterogeneous taped category, when the functors `F i`
commute with the lift. -/
def innerBroadcastHeterogeneous [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {D : Type u'}
    [Category.{v'} D] [MonoidalCategory D] (F : ∀ i, C i ⥤ D) (n : Nat) (hF : LiftCommutes F n) :
    HeterogeneousTaped F ⥤ HeterogeneousTaped F :=
  innerBroadcast n hF.heterogeneousLink

instance [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {D : Type u'}
    [Category.{v'} D] [MonoidalCategory D] (F : ∀ i, C i ⥤ D) (n : Nat)
    (hF : LiftCommutes F n) : (innerBroadcastHeterogeneous F n hF).Monoidal :=
  inferInstanceAs (innerBroadcast n _).Monoidal

/-- The inner broadcast of the taped category $\boxtimes_{i \in I} \mathcal{C}$. -/
def innerBroadcastTaped [DecidableEq I] (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (n : Nat) : Taped I C ⥤ Taped I C :=
  innerBroadcast (C := fun _ => C) n (tapedLink_lift n)

instance [DecidableEq I] (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (n : Nat) : (innerBroadcastTaped (I := I) C n).Monoidal :=
  inferInstanceAs (innerBroadcast (C := fun _ => C) n _).Monoidal

section GlueOfBroadcast

variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [BraidedCategory D]
variable {C : I → Type u} [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]
  [∀ i, BraidedCategory (C i)] (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal] (n : Nat)

omit [BraidedCategory D] in
/-- A family of morphisms between two strong monoidal functors, compatible with their
products of objects, is natural at a product of morphisms when it is natural at each
factor. -/
theorem naturality_tensor_of_μ {T : Type*} [Category T] [MonoidalCategory T]
    (A B : T ⥤ D) [A.Monoidal] [B.Monoidal] (c : ∀ X, A.obj X ⟶ B.obj X)
    (hμ : ∀ X Y, Functor.LaxMonoidal.μ A X Y ≫ c (X ⊗ Y) =
      (c X ⊗ₘ c Y) ≫ Functor.LaxMonoidal.μ B X Y)
    {X Y X' Y' : T} (f : X ⟶ Y) (g : X' ⟶ Y') (hf : A.map f ≫ c Y = c X ≫ B.map f)
    (hg : A.map g ≫ c Y' = c X' ≫ B.map g) :
    A.map (f ⊗ₘ g) ≫ c (Y ⊗ Y') = c (X ⊗ X') ≫ B.map (f ⊗ₘ g) := by
  have hδ : c (X ⊗ X') ≫ Functor.OplaxMonoidal.δ B X X' =
      Functor.OplaxMonoidal.δ A X X' ≫ (c X ⊗ₘ c X') := by
    rw [← cancel_epi (Functor.LaxMonoidal.μ A X X'), reassoc_of% (hμ X X')]
    simp
  rw [Functor.Monoidal.map_tensor, Functor.Monoidal.map_tensor, Category.assoc,
    Category.assoc, hμ, reassoc_of% hδ, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, hf, hg]

section GlueInner

variable [DecidableEq I] {link link' : ∀ s t : I, C s → C t → Prop}
  (hG : ∀ s t P Q, link s t P Q →
      link' s t ((liftFunctor (C s) n).obj P) ((liftFunctor (C t) n).obj Q))
  (i : I) (l : List I) (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l)
  (share : ∀ s t P Q, link s t P Q → ((F s).obj P ≅ (F t).obj Q))
  (share' : ∀ s t P Q, link' s t P Q → ((F s).obj P ≅ (F t).obj Q))

/-- The component at a taped object `X` of the isomorphism between the glue of the inner
broadcast and the lift of the glue, $\Gamma([X; n]) \cong [\Gamma(X); n]$. -/
def glueInnerBroadcastComponent (X : FreeTapedCategory C link) :
    (innerBroadcast n hG ⋙ glue F i l hnd hall share').obj X ≅
      (glue F i l hnd hall share ⋙ liftFunctor D n).obj X :=
  (chainProductLiftIso F n i l).app X.chains

/-- The isomorphism `glueInnerBroadcastComponent` is natural at a transfer, when the
object `share'` identifies on the lifted chains is the lift of the object `share`
identifies: $\Gamma([\tau; n]) \mathbin{;} c = c \mathbin{;} [\Gamma(\tau); n]$. The
proof combines the squares of `chainProduct_map_onChainMapIso_chain` at the source and at
the target of the transfer, which compare `chainProductChainIso`, the removal of the units
of the other chains, before and after the lift. -/
theorem glueInnerBroadcast_transfer
    (hshare : ∀ s t P Q (h : link s t P Q),
      share' s t _ _ (hG s t P Q h) = (liftComparison (F s) n).app P ≪≫
        (liftFunctor D n).mapIso (share s t P Q h) ≪≫ ((liftComparison (F t) n).app Q).symm)
    (α : UID) (s t : I) (P : C s) (Q : C t) (h : link s t P Q) :
    (innerBroadcast n hG ⋙ glue F i l hnd hall share').map
        (FreeTapedCategory.transfer α s t P Q h) ≫
      (glueInnerBroadcastComponent F n hG i l hnd hall share share' ⟨onChain t Q⟩).hom =
    (glueInnerBroadcastComponent F n hG i l hnd hall share share' ⟨onChain s P⟩).hom ≫
      (glue F i l hnd hall share ⋙ liftFunctor D n).map
        (FreeTapedCategory.transfer α s t P Q h) := by
  have hsh := congrArg Iso.hom (hshare s t P Q h)
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv] at hsh
  exact transfer_square (liftFunctor D n) _ _ _
    (chainProductChainIso F i l t ((liftFunctor (C t) n).obj Q) (hall t) hnd)
    ((chainProduct F i l).mapIso
      (FreeTapedCategory.onChainMapIso (fun k => liftFunctor (C k) n) t Q))
    _ _ _ ((liftComparison (F t) n).app Q) _ (chainProductChainIso F i l t Q (hall t) hnd) _
    (chainProduct_map_onChainMapIso_chain F n i l s P (hall s) hnd)
    (chainProduct_map_onChainMapIso_chain F n i l t Q (hall t) hnd) hsh

omit [BraidedCategory D] [∀ i, (F i).Monoidal] in
/-- The product structure of the inner broadcast is the base morphism of the product
structures of the lifts, chain by chain. -/
theorem innerBroadcast_μ (X Y : FreeTapedCategory C link) :
    Functor.LaxMonoidal.μ (innerBroadcast n hG) X Y =
      FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
        (Functor.LaxMonoidal.μ (Functor.pi' (fun j => Pi.eval C j ⋙ liftFunctor (C j) n))
          X.chains Y.chains) := by
  change Functor.LaxMonoidal.μ
    (Functor.pi' (fun j => Pi.eval C j ⋙ liftFunctor (C j) n) ⋙ FreeTapedCategory.base)
    X.chains Y.chains = _
  rw [Functor.LaxMonoidal.comp_μ]
  exact Category.id_comp _

/-- The isomorphism `glueInnerBroadcastComponent` is compatible with the product of taped
objects, so it is a monoidal natural transformation. The hypotheses are that the braiding
of the target `D` is symmetric, `BraidingSymmetric D`, and that every chain functor `F i`
preserves the braiding, `PreservesBraiding (F i)`. The proof is `chainProductLiftIso_μ`.
The module docstring of `para/algebra/GlueCoherence.lean` argues by hand that the equation
fails in a braided category that is not symmetric, since its two sides differ by a double
braiding. The hand argument is not a theorem of the formalization. -/
theorem glueInnerBroadcast_μ (hD : BraidingSymmetric D) (hF : ∀ i, PreservesBraiding (F i))
    (X Y : FreeTapedCategory C link) :
    Functor.LaxMonoidal.μ (innerBroadcast n hG ⋙ glue F i l hnd hall share') X Y ≫
        (glueInnerBroadcastComponent F n hG i l hnd hall share share' (X ⊗ Y)).hom =
      ((glueInnerBroadcastComponent F n hG i l hnd hall share share' X).hom ⊗ₘ
        (glueInnerBroadcastComponent F n hG i l hnd hall share share' Y).hom) ≫
        Functor.LaxMonoidal.μ (glue F i l hnd hall share ⋙ liftFunctor D n) X Y := by
  rw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ, innerBroadcast_μ, Category.assoc]
  exact chainProductLiftIso_μ F n hD hF i l X.chains Y.chains

/-- The glue of the inner broadcast is the lift of the glue,
$\Gamma \circ [-; n] \cong [-; n] \circ \Gamma$, as a natural isomorphism of functors out
of the free taped category, when the braiding of `D` is symmetric and every `F i`
preserves the braiding. Its naturality at a transfer is `glueInnerBroadcast_transfer` and
at a product `glueInnerBroadcast_μ`. -/
def glueInnerBroadcastIso (hD : BraidingSymmetric D) (hF : ∀ i, PreservesBraiding (F i))
    (hshare : ∀ s t P Q (h : link s t P Q),
      share' s t _ _ (hG s t P Q h) = (liftComparison (F s) n).app P ≪≫
        (liftFunctor D n).mapIso (share s t P Q h) ≪≫ ((liftComparison (F t) n).app Q).symm) :
    innerBroadcast n hG ⋙ glue F i l hnd hall share' ≅
      glue F i l hnd hall share ⋙ liftFunctor D n :=
  NatIso.ofComponents (glueInnerBroadcastComponent F n hG i l hnd hall share share')
    (fun {X Y} f => by
      induction f using Quotient.inductionOn with
      | h e =>
        induction e with
        | base f => exact (chainProductLiftIso F n i l).hom.naturality f
        | transfer τ =>
            obtain ⟨α, s, t, P, Q, h⟩ := τ
            exact glueInnerBroadcast_transfer F n hG i l hnd hall share share' hshare α s t P Q h
        | comp f g ihf ihg =>
            change (innerBroadcast n hG ⋙ glue F i l hnd hall share').map
                (FreeTapedCategory.homOf f ≫ FreeTapedCategory.homOf g) ≫ _ =
              _ ≫ (glue F i l hnd hall share ⋙ liftFunctor D n).map
                (FreeTapedCategory.homOf f ≫ FreeTapedCategory.homOf g)
            rw [Functor.map_comp, Functor.map_comp, Category.assoc]
            erw [ihg]
            rw [← Category.assoc]
            erw [ihf]
            rw [Category.assoc]
            rfl
        | tensor f g ihf ihg =>
            exact naturality_tensor_of_μ (innerBroadcast n hG ⋙ glue F i l hnd hall share')
              (glue F i l hnd hall share ⋙ liftFunctor D n)
              (fun X => (glueInnerBroadcastComponent F n hG i l hnd hall share share' X).hom)
              (fun X Y => (glueInnerBroadcast_μ F n hG i l hnd hall share share' hD hF X Y))
              (FreeTapedCategory.homOf f) (FreeTapedCategory.homOf g) ihf ihg)

end GlueInner

end GlueOfBroadcast

section GlueOfTapedBroadcast

variable [DecidableEq I] {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

omit [DecidableEq I] [SymmetricCategory C] in
/-- In the taped category the object a lifted transfer carries is the lift of the object
the transfer carries, so the hypothesis of `glueInnerBroadcastIso` holds. -/
theorem tapedShare_lift (n : Nat) (s t : I) (P Q : C) (h : tapedLink I C s t P Q) :
    eqToIso (tapedLink_lift n s t P Q h).2 =
      (liftComparison (𝟭 C) n).app P ≪≫ (liftFunctor C n).mapIso (eqToIso h.2) ≪≫
        ((liftComparison (𝟭 C) n).app Q).symm := by
  obtain ⟨_, rfl⟩ := h
  ext
  simp

/-- The glue of the inner broadcast of the taped category over a symmetric category is the
lift of its glue. -/
def glueTapedInnerBroadcastIso (n : Nat) (i : I) (l : List I) (hnd : (i :: l).Nodup)
    (hall : ∀ s, s ∈ i :: l) :
    innerBroadcastTaped C n ⋙ glueTaped i l hnd hall ≅ glueTaped i l hnd hall ⋙ liftFunctor C n :=
  glueInnerBroadcastIso (C := fun _ => C) (fun _ => 𝟭 C) n (tapedLink_lift n) i l hnd hall
    (fun _ _ _ _ h => eqToIso h.2) (fun _ _ _ _ h => eqToIso h.2)
    (BraidingSymmetric.of_symmetric C) (fun _ => PreservesBraiding.id)
    (fun s t P Q h => tapedShare_lift n s t P Q h)

end GlueOfTapedBroadcast

end LeanNCD
