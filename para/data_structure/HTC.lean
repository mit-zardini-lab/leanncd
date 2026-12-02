/-
Written by Claude Opus 5.5, effort default, 2026-11-26.
-/
import para.algebra.TapedRearrangement
import para.registries.StandardLevels

/-!
# The heterogeneous taped category

The authors ruled on 2026-11-26 (`lean/the project notes and
the project notes, Copying and Saving in the Taped Category.md`): "The
rearrangement properties should come from the allowed / natural rearrangements of the
underlying category. I'm pretty sure HTCs require SMC similar to traditional para (research
some of those papers) in order to have a graph representation and grab / drop data be placed
anywhere."

This file makes the heterogeneous taped category (HTC) of that ruling a definition. Its chain
categories $\mathcal{C}_i$ and its target $\mathcal{T}$ are symmetric monoidal. Its functors
$F_i : \mathcal{C}_i \to \mathcal{T}$ are strong monoidal and preserve the braiding. The HTC
is the free taped category with the transfers of `heterogeneousLink F`, modulo the naturality
of the chainwise braiding at every transfer. `HeterogeneousTaped F` of
`para/data_structure/HeterogeneousTaped.lean` is the free construction, and
`free_heterogeneous_not_braided` shows that it is not braided by the chainwise braiding.

the paper asks only for categories and functors.
the paper says that the heterogeneous taped category "itself
forms an SMC", which needs the requirement and the relation of this file. The requirement
follows Para. $\mathrm{Para}(\mathcal{C})$ is built over a symmetric monoidal category
$\mathcal{C}$, and it is a symmetric monoidal bicategory (Capucci, Gavranović, Hedges and
Rischel, *Towards Foundations of Categorical Cybernetics*, arXiv:2105.06332). The morphisms
of a free symmetric monoidal category are the acyclic hypergraphs with interfaces, up to
isomorphism (Bonchi, Gadducci, Kissinger, Sobociński and Zanasi, *Rewriting modulo symmetric
monoidal structure*, LICS 2016). A taped expression has a graph representation, and a grab or
a drop can be moved to any position, only when the wires may cross in any order, which is the
symmetry.

## Definitions

* `HTCData F` holds the hypothesis on the functors: each `F i` preserves the braiding. The
  symmetry of the chains and of the target are instance arguments, so that the braiding of
  each category is the one its `SymmetricCategory` instance provides and no second braiding
  appears. The preservation is a proposition, `PreservesBraiding` of
  `para/algebra/GlueCoherence.lean`, for the reason given there: a class `Functor.Braided`
  would bring a second monoidal structure of `F i`.
* `HTC F h` is `FreeTapedCategory.BraidedTaped C (heterogeneousLink F)`. It carries the
  hypothesis `h` in its signature and does not use it in its definition: the quotient is
  defined for any functors. The hypothesis is used by `HTC.glue`, whose definition needs the
  functors to preserve the braiding. It is symmetric monoidal (`HTC.symmetricCategory`).
  `HTC.quotient` is the functor from the free construction, and `HTC.transfer_braiding`
  states the relation at a transfer.
* `HTC.glue` is the glue into the target, `glueSymmetric` of
  `para/algebra/TapedRearrangement.lean`. `HTC.glue_spec` states that the glue of the free
  construction is the quotient followed by `HTC.glue`, and `HTC.glue_unique` that `HTC.glue`
  is the only functor with this property. `HTC.glue_unique` states that the quotient functor
  is an epimorphism of categories, and `HTC.lift` with `HTC.lift_spec` carries the
  factorisation. `HTC.lift` is the same factorisation for any
  semantics given by the lift principle.
* `TapedHTC I C` is the case $F_i = \mathrm{Id}$, and `TapedHTC.ofTaped` is the functor into
  it from the quotient of the taped category of the paper.
* `standardLevelsHTCData` makes the standard levels (parameters, seeds, main) an HTC, given
  that the inclusion of the deterministic chain preserves the braiding.
* `MDHTC V h` is the multidirectional case, `BraidedVariantTaped V`, with symmetric chains in
  every direction. `VariantTapedData.FunctorsPreserveBraiding` is the hypothesis on its
  functors. It is a separate proposition, so the structure `VariantTapedData` is unchanged.

## Which result needs which structure

The rows are read from the `variable` lines and signatures of the Lean files.

- The free construction, `FreeTapedCategory` and `HeterogeneousTaped`, needs monoidal chains.
- The cut, `FreeTapedCategory.cut` of `para/algebra/Cut.lean`, needs symmetric chains.
- The glue, `glue` of `para/algebra/Glue.lean`, needs monoidal chains, a braided target and
  strong monoidal functors.
- The compatibility of the glue with a lift, `chainProductLiftIso_μ` of
  `para/algebra/GlueCoherence.lean`, needs braided chains, a braided target whose braiding is
  symmetric (`BraidingSymmetric`), and functors that preserve the braiding.
- The braided quotient is braided, by `FreeDirectedTapedCategory.braidedCategory`, when the
  chains are braided. The relation is the naturality of the braiding at transfers.
- The HTC is symmetric, by `FreeDirectedTapedCategory.symmetricCategory` and
  `HTC.symmetricCategory`, when the chains are symmetric, with the same relation.
- The glue through the braided quotient, `FreeTapedCategory.glueBraided`, needs braided
  chains, a braided target, and a product of the chains `chainProduct F i l` that preserves
  the braiding.
- The glue of the HTC, `glueSymmetric` and `HTC.glue`, needs braided chains (symmetric in
  `HTC`), a symmetric target, and functors that preserve the braiding.
- The Markov quotient is a copy-discard category, `FreeTapedCategory.copyDiscardCategory` of
  `para/algebra/TapedMarkov.lean`, when the chains are copy-discard categories. Its relation
  is the naturality at transfers of the braiding and of the deletion. It is a Markov
  category, `FreeTapedCategory.markovCategory`, when the chains are Markov categories.
- The glue of the Markov quotient, `FreeTapedCategory.glueMarkov`, needs copy-discard chains,
  a Markov target, and a product of the chains that preserves the braiding and the deletion.
- The grab-drop category `GB C` of `para/data_structure/GrabDrop.lean` needs a braided `C`,
  and its monoidal structure, `GB.monoidalCategory` of `para/algebra/GrabDropMonoidal.lean`,
  needs a symmetric `C`.

`HTC.glue` is a strong monoidal functor, `HTC.glue_monoidal`, by
`MonoidalQuotient.lift_monoidal`: the factorisation of a strong monoidal functor through a
monoidal quotient is strong monoidal.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe w v u v' u'

namespace MonoidalQuotient

variable {M : Type*} [Category M] [MonoidalCategory M] {r : HomRel M}
  {D : Type*} [Category D] [MonoidalCategory D] (G : M ⥤ D) [G.Monoidal]
  (H : ∀ {X Y : M} (f g : X ⟶ Y), r f g → G.map f = G.map g)

/-- The factorisation `MonoidalQuotient.lift` of a strong monoidal functor through a monoidal
quotient is strong monoidal, with the structure isomorphisms of the functor. -/
instance lift_monoidal : (lift G H).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso G
      μIso := fun X Y => Functor.Monoidal.μIso G X.as Y.as
      μIso_hom_natural_left := fun f Z =>
        CategoryTheory.Quotient.induction _
          (P := fun {X Y} f => (lift G H).map f ▷ (lift G H).obj Z ≫
              (Functor.Monoidal.μIso G Y.as Z.as).hom =
            (Functor.Monoidal.μIso G X.as Z.as).hom ≫ (lift G H).map (f ▷ Z))
          (fun f => Functor.LaxMonoidal.μ_natural_left G f Z.as) f
      μIso_hom_natural_right := fun Z f =>
        CategoryTheory.Quotient.induction _
          (P := fun {X Y} f => (lift G H).obj Z ◁ (lift G H).map f ≫
              (Functor.Monoidal.μIso G Z.as Y.as).hom =
            (Functor.Monoidal.μIso G Z.as X.as).hom ≫ (lift G H).map (Z ◁ f))
          (fun f => Functor.LaxMonoidal.μ_natural_right G Z.as f) f
      associativity := fun X Y Z => Functor.LaxMonoidal.associativity G X.as Y.as Z.as
      left_unitality := fun X => Functor.LaxMonoidal.left_unitality G X.as
      right_unitality := fun X => Functor.LaxMonoidal.right_unitality G X.as }

end MonoidalQuotient

section HTC

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, SymmetricCategory (C i)]
  {T : Type u'} [Category.{v'} T] [MonoidalCategory T] [SymmetricCategory T]

/-- The hypothesis of the heterogeneous taped category of the ruling of 2026-11-26 on its
functors $F_i : \mathcal{C}_i \to \mathcal{T}$: each preserves the braiding. The chains and
the target are symmetric monoidal by the instance arguments, and each `F i` is strong
monoidal by the instance `(F i).Monoidal`, as the paper asks. -/
structure HTCData (F : ∀ i, C i ⥤ T) [∀ i, (F i).Monoidal] : Prop where
  /-- Each functor of a chain preserves the braiding. -/
  preservesBraiding : ∀ i, PreservesBraiding (F i)

/-- The heterogeneous taped category $\boxtimes_{i \in I} (\mathcal{C}_i, F_i)$ of the ruling
of 2026-11-26. It is the free taped category whose transfers carry `P` on the chain `s` to
`Q` on the chain `t` when $F_s(P) = F_t(Q)$, modulo the naturality of the chainwise braiding
at every transfer. The chains and the target are symmetric monoidal, and the last argument
holds the hypothesis on the functors. -/
abbrev HTC (F : ∀ i, C i ⥤ T) [∀ i, (F i).Monoidal] (_ : HTCData F) :=
  FreeTapedCategory.BraidedTaped C (heterogeneousLink F)

namespace HTC

variable (F : ∀ i, C i ⥤ T) [∀ i, (F i).Monoidal] (h : HTCData F)

/-- The heterogeneous taped category is symmetric monoidal, by
`FreeDirectedTapedCategory.symmetricCategory`, since every chain is. -/
instance symmetricCategory : SymmetricCategory (HTC F h) :=
  FreeDirectedTapedCategory.symmetricCategory

/-- The functor from the free construction `HeterogeneousTaped F` to the heterogeneous taped
category, which sends an expression to its class. -/
def quotient : HeterogeneousTaped F ⥤ HTC F h :=
  CategoryTheory.Quotient.functor _

/-- The quotient functor is strong monoidal. -/
instance : (quotient F h).Monoidal :=
  inferInstanceAs (CategoryTheory.Quotient.functor _).Monoidal

/-- The transfer $\tau(P_s, P_t)^s_t$ of the slot `α` in the heterogeneous taped category,
given the equality $F_s(P_s) = F_t(P_t)$ in the target. -/
def transfer (α : UID) {s t : I} (P : C s) (Q : C t) (e : (F s).obj P = (F t).obj Q) :
    (⟨⟨onChain s P⟩⟩ : HTC F h) ⟶ ⟨⟨onChain t Q⟩⟩ :=
  (quotient F h).map (HeterogeneousTaped.transfer F α P Q e)

/-- A transfer commutes with the braiding in the heterogeneous taped category:
$(\tau \otimes Z) \mathbin{;} \beta_{B, Z} = \beta_{A, Z} \mathbin{;} (Z \otimes \tau)$. In the
free construction it does not, by `free_heterogeneous_not_braided`. -/
theorem transfer_braiding (α : UID) {s t : I} (P : C s) (Q : C t)
    (e : (F s).obj P = (F t).obj Q) (Z : HTC F h) :
    (transfer F h α P Q e ▷ Z) ≫ (β_ _ Z).hom = (β_ _ Z).hom ≫ (Z ◁ transfer F h α P Q e) :=
  BraidedCategory.braiding_naturality_left _ _

/-- Two functors out of the heterogeneous taped category are equal when they agree on the free
construction. -/
theorem functor_ext {D : Type*} [Category D] (Φ Ψ : HTC F h ⥤ D)
    (hΦΨ : quotient F h ⋙ Φ = quotient F h ⋙ Ψ) : Φ = Ψ :=
  CategoryTheory.Quotient.lift_unique' _ Φ Ψ hΦΨ

/-- The functor out of the heterogeneous taped category given by the lift principle from a
strong monoidal functor `G` into a braided category that preserves the braiding, and any
images `τ` of the transfers. It is `FreeTapedCategory.liftBraided`. -/
def lift {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
    (G : (∀ i, C i) ⥤ D) [G.Monoidal] (hG : PreservesBraiding G)
    (τ : ∀ (_ : UID) (s t : I) (P : C s) (Q : C t), heterogeneousLink F s t P Q →
      (G.obj (onChain s P) ⟶ G.obj (onChain t Q))) :
    HTC F h ⥤ D :=
  FreeTapedCategory.liftBraided G hG τ

/-- The functor `HTC.lift` agrees with the lift principle on the free construction. -/
theorem lift_spec {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
    (G : (∀ i, C i) ⥤ D) [G.Monoidal] (hG : PreservesBraiding G)
    (τ : ∀ (_ : UID) (s t : I) (P : C s) (Q : C t), heterogeneousLink F s t P Q →
      (G.obj (onChain s P) ⟶ G.obj (onChain t Q))) :
    quotient F h ⋙ lift F h G hG τ = FreeTapedCategory.lift G τ :=
  MonoidalQuotient.lift_spec _ (FreeTapedCategory.lift_respects_braidingRelation G hG τ)

/-- The glue $\Gamma$ of the heterogeneous taped category into the target, with the chains in
the order of the list `i :: l`. It is `glueSymmetric`, whose hypotheses are the symmetry of
the target and `h`. -/
def glue (i : I) (l : List I) (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l) :
    HTC F h ⥤ T :=
  glueSymmetric F h.preservesBraiding i l hnd hall (fun _ _ _ _ e => eqToIso e)

/-- The glue of the free construction factors through the heterogeneous taped category: it is
the quotient followed by `HTC.glue`. -/
theorem glue_spec (i : I) (l : List I) (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l) :
    quotient F h ⋙ glue F h i l hnd hall = glueHeterogeneous F i l hnd hall :=
  glueSymmetric_spec F h.preservesBraiding i l hnd hall _

/-- The factorisation of the glue is unique: a functor out of the heterogeneous taped category
whose composite with the quotient is the glue of the free construction is `HTC.glue`. With
`glue_spec` this is the universal property of the quotient for the glue. -/
theorem glue_unique (i : I) (l : List I) (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l)
    (Φ : HTC F h ⥤ T) (hΦ : quotient F h ⋙ Φ = glueHeterogeneous F i l hnd hall) :
    Φ = glue F h i l hnd hall :=
  functor_ext F h _ _ (hΦ.trans (glue_spec F h i l hnd hall).symm)

/-- The glue of the heterogeneous taped category is strong monoidal, by
`MonoidalQuotient.lift_monoidal`: it is the factorisation of the strong monoidal glue of the
free construction through the monoidal quotient. -/
instance glue_monoidal (i : I) (l : List I) (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l) :
    (glue F h i l hnd hall).Monoidal :=
  MonoidalQuotient.lift_monoidal _ (FreeTapedCategory.lift_respects_braidingRelation _
    (chainProduct_preservesBraiding F h.preservesBraiding i l) _)

end HTC

end HTC

section TapedHTC

variable (I : Type w) [DecidableEq I] (C : Type u) [Category.{v} C] [MonoidalCategory C]
  [SymmetricCategory C]

omit [DecidableEq I] in
/-- The identity functors of a symmetric category satisfy the hypothesis of the heterogeneous
taped category. -/
theorem identityHTCData : HTCData (fun _ : I => 𝟭 C) :=
  ⟨fun _ => PreservesBraiding.id⟩

/-- The taped category of the paper as a heterogeneous taped
category: every chain holds the symmetric category `C` and every functor is the identity. -/
abbrev TapedHTC := HTC (fun _ : I => 𝟭 C) (identityHTCData I C)

/-- The functor from the taped category modulo the naturality of the braiding at transfers,
whose transfers need distinct chains, to `TapedHTC I C`. It is the identity on base morphisms
and transfers. It is the quotient form of `Taped.toHeterogeneous`. -/
def TapedHTC.ofTaped :
    FreeTapedCategory.BraidedTaped (fun _ : I => C) (tapedLink I C) ⥤ TapedHTC I C :=
  FreeTapedCategory.liftBraided
    (FreeTapedCategory.baseQuotient
      (FreeTapedCategory.braidingRearrangement (fun _ : I => C) (heterogeneousLink _)))
    (FreeTapedCategory.baseQuotient_preservesBraiding
      FreeTapedCategory.containsBraiding_braidingRearrangement)
    (fun α _ _ P Q e => HTC.transfer _ (identityHTCData I C) α P Q e.2)

/-- The functor `TapedHTC.ofTaped` agrees with `Taped.toHeterogeneous` followed by the
quotient: it is the identity on base morphisms and transfers. -/
theorem TapedHTC.ofTaped_spec :
    CategoryTheory.Quotient.functor _ ⋙ TapedHTC.ofTaped I C =
      Taped.toHeterogeneous I C ⋙ HTC.quotient _ (identityHTCData I C) := by
  refine FreeTapedCategory.functor_ext (fun _ => rfl) (fun f => ?_) (fun α s t P Q h => ?_)
    (fun f g hf hg => ?_)
  · erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
  · erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
  · erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at hf hg ⊢
    simp only [Functor.comp_map, TapedHTC.ofTaped, FreeTapedCategory.liftBraided,
      MonoidalQuotient.lift, Quotient.lift_map_functor_map, Taped.toHeterogeneous,
      FreeTapedCategory.linkMap] at hf hg ⊢
    erw [FreeTapedCategory.lift_map_tensorHom, FreeTapedCategory.lift_map_tensorHom, hf, hg]
    erw [Functor.map_comp, Functor.map_comp, Functor.OplaxMonoidal.comp_δ,
      Functor.LaxMonoidal.comp_μ]
    have hδ : ∀ A B, Functor.OplaxMonoidal.δ (Quotient.functor (WhiskerClosure
        (NaturalAt (fun {_ _} => FreeDirectedTapedCategory.IsTransfer)
          (FreeTapedCategory.braidingRearrangement (fun _ : I => C)
            (heterogeneousLink fun _ : I => 𝟭 C))))) A B = 𝟙 _ := fun _ _ => rfl
    have hμ : ∀ A B, Functor.LaxMonoidal.μ (Quotient.functor (WhiskerClosure
        (NaturalAt (fun {_ _} => FreeDirectedTapedCategory.IsTransfer)
          (FreeTapedCategory.braidingRearrangement (fun _ : I => C)
            (heterogeneousLink fun _ : I => 𝟭 C))))) A B = 𝟙 _ := fun _ _ => rfl
    have hδb : ∀ A B, Functor.OplaxMonoidal.δ (FreeDirectedTapedCategory.base (C := fun _ : I => C)
        (Transfer := TapedTransfer (heterogeneousLink fun _ : I => 𝟭 C))) A B = 𝟙 _ :=
      fun _ _ => rfl
    have hμb : ∀ A B, Functor.LaxMonoidal.μ (FreeDirectedTapedCategory.base (C := fun _ : I => C)
        (Transfer := TapedTransfer (heterogeneousLink fun _ : I => 𝟭 C))) A B = 𝟙 _ :=
      fun _ _ => rfl
    erw [hδ, hμ, hδb, hμb]
    repeat (first | erw [Category.id_comp] | erw [Category.comp_id])
    exact (MonoidalQuotient.mk_tensorHom _ _).symm

end TapedHTC

section StandardLevelsHTC

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] [MarkovCategory M]
  {Det : Type u} [Category.{v} Det] [MonoidalCategory Det] [SymmetricCategory Det]

/-- The chain of each standard level is symmetric: `Det` for the parameters and the main
chain, and the Markov category `M` for the seeds. -/
instance levelSymmetric : ∀ l, SymmetricCategory (levelChains M Det l)
  | .parameters => inferInstanceAs (SymmetricCategory Det)
  | .seeds => inferInstanceAs (SymmetricCategory M)
  | .main => inferInstanceAs (SymmetricCategory Det)

/-- The standard levels $(\mathbf{BS}^{\mathrm{det}}, \hookrightarrow) \boxtimes
(\mathbf{BS}, \mathrm{Id}) \boxtimes (\mathbf{BS}^{\mathrm{det}}, \hookrightarrow)$ satisfy
the hypothesis of the heterogeneous taped category when the inclusion `ι` of the
deterministic chain preserves the braiding. The hypothesis is taken as given, as
`para/registries/StandardLevels.lean` takes the monoidal structure of `ι`. -/
theorem standardLevelsHTCData (ι : Det ⥤ M) [ι.Monoidal] (hι : PreservesBraiding ι) :
    HTCData (levelFunctor ι) :=
  ⟨fun
    | .parameters => hι
    | .seeds => PreservesBraiding.id
    | .main => hι⟩

/-- The heterogeneous taped category of the standard levels. -/
abbrev StandardLevelsHTC (ι : Det ⥤ M) [ι.Monoidal] (hι : PreservesBraiding ι) :=
  HTC (levelFunctor ι) (standardLevelsHTCData ι hι)

/-- The glue of the standard levels through their heterogeneous taped category, in the order
parameters, seeds, main. -/
def glueStandardLevelsHTC (ι : Det ⥤ M) [ι.Monoidal] (hι : PreservesBraiding ι) :
    StandardLevelsHTC ι hι ⥤ M :=
  HTC.glue _ _ .parameters [.seeds, .main] Level.standardOrder_nodup Level.mem_standardOrder

end StandardLevelsHTC

section MDHTC

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {T : Type u'} [Category.{v'} T] [MonoidalCategory T]

/-- Each functor of the multidirectional data `V` preserves the braiding. A contravariant
functor is a functor out of `(C i)ᵒᵖ`, braided by `Directed.braidedCategory`. The hypothesis
is a separate proposition so that the many constructions of `VariantTapedData` need no new
field. -/
def VariantTapedData.FunctorsPreserveBraiding [∀ i, BraidedCategory (C i)] [BraidedCategory T]
    (V : VariantTapedData I C T) : Prop :=
  ∀ i, letI := V.functorMonoidal i; PreservesBraiding (V.functor i)

variable [∀ i, SymmetricCategory (C i)] [SymmetricCategory T]

/-- The multidirectional heterogeneous taped category of the rulings of 2026-11-25 and
2026-11-26: the free taped category of `VariantTaped V` modulo the naturality of the
chainwise braiding at transfers, with symmetric chains and a symmetric target, and functors
that preserve the braiding, which the second argument states. -/
abbrev MDHTC (V : VariantTapedData I C T) (_ : V.FunctorsPreserveBraiding) :=
  BraidedVariantTaped V

/-- The multidirectional heterogeneous taped category is symmetric monoidal in every
direction of its chains, by the instance for `BraidedVariantTaped` in
`para/algebra/TapedRearrangement.lean`. -/
instance MDHTC.symmetricCategory (V : VariantTapedData I C T)
    (h : V.FunctorsPreserveBraiding) : SymmetricCategory (MDHTC V h) :=
  inferInstanceAs (SymmetricCategory (BraidedVariantTaped V))

end MDHTC

section NotBraided

/-- One wire on each of the two chains of the free heterogeneous taped category over `Width`
with identity functors. -/
def everyChainOneWireHeterogeneous : HeterogeneousTaped (fun _ : Bool => 𝟭 Width) :=
  ⟨fun _ => oneWire⟩

/-- The separating functor out of the free heterogeneous taped category over two chains of
`Width` with identity functors. It is the functor `separating` of
`para/algebra/TapedSymmetric.lean` for this link. -/
def separatingHeterogeneous : HeterogeneousTaped (fun _ : Bool => 𝟭 Width) ⥤ Type :=
  FreeTapedCategory.lift bitsOnTrue fun _ _ _ _ _ _ => TypeCat.ofHom fun _ _ => true

/-- The free construction `HeterogeneousTaped` is not braided by the chainwise braiding. Over
two chains of `Width` with identity functors, the transfer of one wire from the chain `false`
to the chain `true` does not commute with the chainwise braiding, since the functor
`separatingHeterogeneous` sends the two sides to different functions. In `HTC` the two sides
are equal, by `HTC.transfer_braiding`. -/
theorem free_heterogeneous_not_braided (α : UID) :
    (HeterogeneousTaped.transfer (fun _ : Bool => 𝟭 Width) α (s := false) (t := true) oneWire
        oneWire rfl ▷ everyChainOneWireHeterogeneous) ≫
        FreeTapedCategory.chainBraiding _ everyChainOneWireHeterogeneous ≠
      FreeTapedCategory.chainBraiding _ everyChainOneWireHeterogeneous ≫
        (everyChainOneWireHeterogeneous ◁ HeterogeneousTaped.transfer (fun _ : Bool => 𝟭 Width) α
          (s := false) (t := true) oneWire oneWire rfl) := by
  intro h
  have hbit := congrArg (fun f => (separatingHeterogeneous.map f) (fun _ => false)
    ⟨0, by decide⟩) h
  change true = false at hbit
  exact Bool.noConfusion hbit

end NotBraided

end LeanNCD
