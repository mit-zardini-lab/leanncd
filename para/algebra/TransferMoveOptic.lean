/-
Written by Claude Opus 5.5, effort default, 2026-11-26.
-/
import para.algebra.VariantTransferMove
import para.algebra.OpticNormalForm

/-!
# The transfer move through optics

The authors ruled on 2026-11-26 that the congruence over the glue "should be able to stem from a
symbolic transfer rule", and that the rule covers the reorderings of backpropagation
(the project notes, Copying and Saving in the Taped Category.md`). This file proves
the rule sound for the functor $\Phi$ into optics on the two-chain category
$\mathcal{M}(\mathcal{C})$ of the paper, and closes it under
composition and the monoidal product.

- `VariantTransferMove.twoChain_glueCongruent`: every instance of the general move
  `VariantTransferMove` of `para/algebra/VariantTransferMove.lean` on the two-chain data has
  sides with the same image under the isomorphism `VariantTaped.twoChainEquivalence` followed
  by $\Phi$. A transfer of the two-chain data goes from the forward chain to the reverse
  chain, the only pair with $s \neq t$ and $s \preceq t$, so the move has one shape: the
  morphism on the covariant forward chain before the transfer, and its opposite on the
  contravariant reverse chain before the transfer.
- `TwoChainMove C` is the move on $\mathcal{M}(\mathcal{C})$: the image of
  `VariantTransferMove` under the isomorphism, and the change of the slot of a transfer.
  `TwoChainMoveCongruence C` is its closure `MonoidalCongruence`.
  `TwoChainMoveCongruence.glueCongruent_toLens` proves the closure sound for the strong
  monoidal functor `toLens` into lenses, and `TwoChainMoveCongruence.glueCongruent` for
  $\Phi$, which is `toLens` followed by `Lens.toOptic`.
  `VariantTransferMove.twoChain_glueCongruent_of` proves the general move sound for every functor that identifies the two sides of (A3).
- `TwoChainMove.sliding` is relation (A3) of the paper as an instance, and
  `TwoChainMoveCongruence.whiskered` derives the move beside an identity, the form that the
  normal form `normalExpression` of `para/algebra/OpticNormalForm.lean` uses.
  `transferMove_twoChain` of `para/processing/SavedValue.lean` is proved from it.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory Opposite CovariantOrContravariant MultidirectionalCategory

universe v u

namespace VariantTransferMove

section Sound

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {E : Type*} [Category E]

/-- The two sides of `VariantTransferMove.twoChain`, relation (A3), have the same image under
the isomorphism with $\mathcal{M}(\mathcal{C})$ followed by a functor `G` that identifies the
two sides of (A3). -/
theorem glueCongruent_twoChain_sliding_of {G : MultidirectionalCategory C ⥤ E}
    (hG : ∀ (α : UID) {M M' : C} (h : M ⟶ M'),
      G.map (base h (𝟙 M') ≫ transfer α M') = G.map (base (𝟙 M) h ≫ transfer α M))
    (α : UID) {M M' : C} (h : M ⟶ M') :
    GlueCongruent ((VariantTaped.twoChainEquivalence C).functor ⋙ G)
      (FreeDirectedTapedCategory.baseHom (X := ⟨pair M M'⟩) (Y := ⟨pair M' M'⟩)
          (pairHom h (𝟙 M')) ≫ VariantTaped.twoChainTransfer α M')
      (FreeDirectedTapedCategory.baseHom (X := ⟨pair M M'⟩) (Y := ⟨pair M M⟩)
          (pairHom (𝟙 M) h) ≫ VariantTaped.twoChainTransfer α M) := by
  unfold GlueCongruent
  simp only [Functor.comp_map, Functor.map_comp, VariantTaped.twoChainEquivalence_transfer]
  exact hG α h

/-- The transfer move on the two-chain category is sound for every functor `G` out of
$\mathcal{M}(\mathcal{C})$ that identifies the two sides of (A3). For every pair of morphisms
related by `VariantTransferMove` on `VariantTapedData.twoChain C`, the images under the
isomorphism `VariantTaped.twoChainEquivalence C` have the same image under `G`. The transfer
goes from the forward chain to the reverse chain, and the other three pairs of chains admit no
transfer. After the equalities of the move are substituted, the two sides are the two sides of
(A3). -/
theorem twoChain_glueCongruent_of {G : MultidirectionalCategory C ⥤ E}
    (hG : ∀ (α : UID) {M M' : C} (h : M ⟶ M'),
      G.map (base h (𝟙 M') ≫ transfer α M') = G.map (base (𝟙 M) h ≫ transfer α M))
    {X Y : VariantTaped (VariantTapedData.twoChain C)} {f g : X ⟶ Y}
    (hfg : VariantTransferMove (VariantTapedData.twoChain C) f g) :
    GlueCongruent ((VariantTaped.twoChainEquivalence C).functor ⋙ G) f g := by
  cases hfg with
  | @move α s t P P' Q Q' h h' g_s g_t hg =>
    cases s <;> cases t
    · exact absurd rfl h.1
    · obtain ⟨Q⟩ := Q
      obtain ⟨Q'⟩ := Q'
      obtain ⟨h₁, h₂, e⟩ := h
      obtain ⟨h₁', h₂', e'⟩ := h'
      change P = Q at e
      change P' = Q' at e'
      subst e e'
      change g_s = eqToHom rfl ≫ g_t.unop ≫ eqToHom rfl at hg
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hg
      subst hg
      have e₁ := updateTwoHom_twoChain (C := C) g_t.unop (𝟙 P')
      have e₂ := updateTwoHom_twoChain (C := C) (𝟙 P) g_t.unop
      erw [op_id] at e₁
      have hid : ∀ A : ∀ i, (MultidirectionalData.twoChain C).Chain i,
          FreeDirectedTapedCategory.baseHom
            (Transfer := (VariantTapedData.twoChain C).Transfer) (X := ⟨A⟩) (Y := ⟨A⟩) (𝟙 A) =
            𝟙 _ := fun _ => rfl
      erw [e₁, e₂, updateTwoHom_id, hid, Category.comp_id, Category.comp_id]
      exact glueCongruent_twoChain_sliding_of hG α g_t.unop
    · exact absurd h.2.1 TwoChain.not_reverse_le_forward
    · exact absurd rfl h.1


/-- The transfer move on the two-chain category is sound for the functor into lenses. -/
theorem twoChain_glueCongruent_toLens {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    {X Y : VariantTaped (VariantTapedData.twoChain C)} {f g : X ⟶ Y}
    (hfg : VariantTransferMove (VariantTapedData.twoChain C) f g) :
    GlueCongruent ((VariantTaped.twoChainEquivalence C).functor ⋙ toLens) f g :=
  twoChain_glueCongruent_of (fun α _ _ h => toLens_transfer_sliding α h) hfg

/-- The transfer move is sound for $\Phi$ on the two-chain category: for every pair of
morphisms related by `VariantTransferMove` on `VariantTapedData.twoChain C`, the images under
the isomorphism `VariantTaped.twoChainEquivalence C` with $\mathcal{M}(\mathcal{C})$ have the
same optic. -/
theorem twoChain_glueCongruent {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
    [BraidedCategory C] {X Y : VariantTaped (VariantTapedData.twoChain C)} {f g : X ⟶ Y}
    (hfg : VariantTransferMove (VariantTapedData.twoChain C) f g) :
    GlueCongruent ((VariantTaped.twoChainEquivalence C).functor ⋙ toOptic) f g :=
  twoChain_glueCongruent_of (fun α _ _ h => toOptic_transfer_sliding α h) hfg

end Sound

end VariantTransferMove

namespace MultidirectionalCategory

section Move

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The transfer move on the two-chain category $\mathcal{M}(\mathcal{C})$. `ofVariant` is the
image of the general move `VariantTransferMove` of the two-chain data under the isomorphism
`VariantTaped.twoChainEquivalence C`. `rename` changes the slot of a transfer, which the glue
forgets and the cut keeps. -/
inductive TwoChainMove : HomRel (MultidirectionalCategory C)
  | ofVariant {X Y : VariantTaped (VariantTapedData.twoChain C)} {f g : X ⟶ Y} :
      VariantTransferMove (VariantTapedData.twoChain C) f g →
        TwoChainMove ((VariantTaped.twoChainEquivalence C).functor.map f)
          ((VariantTaped.twoChainEquivalence C).functor.map g)
  | rename (α β : UID) (P : C) : TwoChainMove (transfer α P) (transfer β P)

/-- The closure of the transfer move on $\mathcal{M}(\mathcal{C})$ under composition, the
monoidal product, symmetry and transitivity. -/
abbrev TwoChainMoveCongruence : HomRel (MultidirectionalCategory C) :=
  MonoidalCongruence (TwoChainMove C)

variable {C}

/-- Relation (A3), "Transfers slide", of the paper is an instance of the
transfer move: $(h \boxtimes \mathrm{id}) \mathbin{;} \tau^\alpha(M') \sim
(\mathrm{id} \boxtimes h^{\mathrm{op}}) \mathbin{;} \tau^\alpha(M)$. It is the image of
`VariantTransferMove.twoChain` under the isomorphism. -/
theorem TwoChainMove.sliding (α : UID) {M M' : C} (h : M ⟶ M') :
    TwoChainMove C (base h (𝟙 M') ≫ transfer α M') (base (𝟙 M) h ≫ transfer α M) := by
  have key := TwoChainMove.ofVariant (VariantTransferMove.twoChain (C := C) α h)
  rw [Functor.map_comp, Functor.map_comp] at key
  erw [VariantTaped.twoChainEquivalence_transfer, VariantTaped.twoChainEquivalence_transfer]
    at key
  exact key

/-- (A3) with a change of slot, in the closure. -/
theorem TwoChainMoveCongruence.sliding (α β : UID) {M M' : C} (h : M ⟶ M') :
    TwoChainMoveCongruence C (base h (𝟙 M') ≫ transfer α M') (base (𝟙 M) h ≫ transfer β M) :=
  (MonoidalCongruence.of (TwoChainMove.sliding α h)).trans
    ((MonoidalCongruence.refl _).comp (MonoidalCongruence.of (TwoChainMove.rename α β M)))

/-- A base morphism on the left of a product of objects, followed by the inverse comparison
`tensorObjIso`, is the inverse comparison followed by the base morphism beside the identity:
$((\mathrm{id}_Y \otimes f) \boxtimes (\mathrm{id}_Z \otimes g)^{\mathrm{op}}) ; c^{-1} =
c^{-1} ; (\mathrm{id} \otimes (f \boxtimes g^{\mathrm{op}}))$. -/
theorem base_whiskerLeft_tensorObjIso_inv (Y Z : C) {P M P' M' : C} (f : P ⟶ P')
    (g : M' ⟶ M) :
    base (Y ◁ f) (Z ◁ g) ≫ (tensorObjIso Y Z P' M').inv =
      (tensorObjIso Y Z P M).inv ≫ (obj Y Z ◁ base f g) := by
  simp only [tensorObjIso, FreeDirectedTapedCategory.baseIso, base]
  rw [← FreeDirectedTapedCategory.baseHom_whiskerLeft, ← FreeDirectedTapedCategory.baseHom_comp,
    ← FreeDirectedTapedCategory.baseHom_comp]
  congr 1
  funext i
  cases i
  · change Y ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ Y ◁ f
    simp
  · change (Z ◁ g).op ≫ 𝟙 _ = 𝟙 _ ≫ (op Z ◁ g.op)
    simp

/-- The transfer move beside an identity. A morphism `m : P ⟶ M` on the right of the forward
chain before the transfer to the right of $Y \boxtimes Z^{\mathrm{op}}$ is related to its
opposite on the right of the reverse chain:
$((\mathrm{id}_Y \otimes m) \boxtimes \mathrm{id}) ; (\mathrm{id} \otimes \tau^\alpha(M)) ;
\rho \sim (\mathrm{id} \boxtimes (\mathrm{id}_Z \otimes m)^{\mathrm{op}}) ;
(\mathrm{id} \otimes \tau^{\alpha'}(P)) ; \rho$. The comparison `tensorObjIso` commutes with the
base morphisms, by `base_whiskerLeft_tensorObjIso_inv`, and (A3) applies beside the identity
of $Y \boxtimes Z^{\mathrm{op}}$. -/
theorem TwoChainMoveCongruence.whiskered (α α' : UID) {Y Z P M : C} (m : P ⟶ M) :
    TwoChainMoveCongruence C (base (Y ◁ m) (𝟙 (Z ⊗ M)) ≫ whiskeredTransfer α Y Z M)
      (base (𝟙 (Y ⊗ P)) (Z ◁ m) ≫ whiskeredTransfer α' Y Z P) := by
  have hl : base (Y ◁ m) (𝟙 (Z ⊗ M)) ≫ (tensorObjIso Y Z M M).inv =
      (tensorObjIso Y Z P M).inv ≫ (obj Y Z ◁ base m (𝟙 M)) := by
    rw [← base_whiskerLeft_tensorObjIso_inv, MonoidalCategory.whiskerLeft_id]
  have hr : base (𝟙 (Y ⊗ P)) (Z ◁ m) ≫ (tensorObjIso Y Z P P).inv =
      (tensorObjIso Y Z P M).inv ≫ (obj Y Z ◁ base (𝟙 P) m) := by
    rw [← base_whiskerLeft_tensorObjIso_inv, MonoidalCategory.whiskerLeft_id]
  simp only [whiskeredTransfer]
  rw [reassoc_of% hl, reassoc_of% hr, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
  exact (MonoidalCongruence.refl _).comp
    (((TwoChainMoveCongruence.sliding α α' m).whiskerLeft _).comp (MonoidalCongruence.refl _))

end Move

section Sound

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]

/-- The transfer move on $\mathcal{M}(\mathcal{C})$ is sound for the functor into lenses:
`ofVariant` by `VariantTransferMove.twoChain_glueCongruent_toLens`, and `rename` since the
lens of a transfer of `P` is `Lens.transferLens P`, whatever its slot. -/
theorem TwoChainMove.glueCongruent_toLens {X Y : MultidirectionalCategory C} {f g : X ⟶ Y}
    (h : TwoChainMove C f g) : GlueCongruent toLens f g := by
  cases h with
  | ofVariant h => exact VariantTransferMove.twoChain_glueCongruent_toLens h
  | rename α β P => exact (toLens_transfer α P).trans (toLens_transfer β P).symm

/-- The closure of the transfer move on $\mathcal{M}(\mathcal{C})$ is sound for the strong
monoidal functor into lenses. -/
theorem TwoChainMoveCongruence.glueCongruent_toLens {X Y : MultidirectionalCategory C}
    {f g : X ⟶ Y} (h : TwoChainMoveCongruence C f g) : GlueCongruent toLens f g :=
  MonoidalCongruence.glueCongruent TwoChainMove.glueCongruent_toLens h

variable [BraidedCategory C]

/-- The transfer move on $\mathcal{M}(\mathcal{C})$ is sound for $\Phi$. -/
theorem TwoChainMove.glueCongruent {X Y : MultidirectionalCategory C} {f g : X ⟶ Y}
    (h : TwoChainMove C f g) : GlueCongruent toOptic f g :=
  congrArg Lens.toOptic.map h.glueCongruent_toLens

/-- The closure of the transfer move on $\mathcal{M}(\mathcal{C})$ is sound for $\Phi$:
morphisms related by a finite sequence of moves in context have the same optic, and so the
same glue. $\Phi$ is `toLens` followed by `Lens.toOptic`, and `toLens` is strong monoidal. -/
theorem TwoChainMoveCongruence.glueCongruent {X Y : MultidirectionalCategory C} {f g : X ⟶ Y}
    (h : TwoChainMoveCongruence C f g) : GlueCongruent toOptic f g :=
  congrArg Lens.toOptic.map h.glueCongruent_toLens

end Sound

end MultidirectionalCategory

end LeanNCD
