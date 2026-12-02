/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
Cleaned up by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.MarkovCategory.Basic
import para.algebra.TapedSymmetric

/-!
# The Markov level of the heterogeneous taped category

This file gives the second level of the definition schema of
`para/algebra/TapedSymmetric.lean`. When every chain is a copy-discard category, the
heterogeneous taped category has a chainwise copy and a chainwise deletion on every object,
the base morphisms of the copy and the deletion of the chains.

* `MarkovTaped` is the free taped category modulo the naturality at transfers of the
  braiding and of the deletion. The relation for the deletion says that a transfer followed
  by the deletion is the deletion of the domain of the transfer. `MarkovTaped` is a
  copy-discard category when every chain is one (`copyDiscardCategory`), and a Markov
  category when every chain is one (`markovCategory`).
* `lift_respects_markovRelation` shows that the relation is sound. A functor given by the
  lift principle into a Markov category factors through `MarkovTaped` when its base
  functor preserves the braiding and the deletion, whatever the images of the transfers
  (`liftMarkov`). The glue factors through `MarkovTaped` under the same conditions on the
  product of the chains (`glueMarkov`). The relation therefore identifies only morphisms that
  every such semantics identifies.
* `CartesianTaped` is the third level, which also asks for the naturality of the copy at
  transfers. It is defined here and not studied, for the reasons given in its docstring.

## Complete expressions are Markov and their cuts are not

The authors ruled on 2026-11-26 that a drop maps to the unit without removing the morphisms
before it, so the grab-drop category is not Markov. `GB.isEmpty_markovCategory` and
`GB.not_discard_natural` of `para/algebra/GrabDropNotMarkov.lean` prove it: the drop
$\sigma^\alpha(P) : P \to \mathbf{1}$ is a morphism into the unit that differs from the
deletion, since a later grab reads the value it keeps. The cut of a taped expression lands in
a grab-drop category, so the cuts are not Markov either.

`MarkovTaped` is Markov for a different reason. It takes the transfer as one generator,
with its drop and its grab together, and imposes $\tau \mathbin{;} \varepsilon_B =
\varepsilon_A$, which is sound for the glue (`lift_respects_markovRelation`). A cut
separates the drop of a transfer from its grab, and the drop alone is not the deletion.
Natural deletion therefore holds for the complete expressions of the heterogeneous taped
category and fails for the cuts and for partial expressions, in which a drop has no grab
yet. With the multi-grab transfer of `para/data_structure/MultiGrab.lean`, the transfer
with no grab glues to the deletion of the dropped value (`glueMultiGrab_zero` of
`para/algebra/MultiGrabGlue.lean`). The transfer with no grab is a generator of the free
multi-grab category, and it equals the deletion only after the glue. The relation of `MarkovTaped` generalises to that
transfer as "the transfer with $n$ grabs, followed by the deletion of one grabbed value, is
the transfer with $n - 1$ grabs", which is sound for the glue by
`multiGrab_one_discard_glueCongruent` and `multiGrab_cons_discard_glueCongruent`.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory ComonObj

universe w v u v' u'

namespace FreeTapedCategory

variable {I : Type w} [DecidableEq I] {C : I → Type u}
variable [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]
variable {link : ∀ s t : I, C s → C t → Prop}

section CopyDiscard

variable [∀ i, CopyDiscardCategory (C i)]

/-- The chainwise deletion $\boxtimes_i \varepsilon_{X_i}$. -/
def chainDiscard (X : FreeTapedCategory C link) : X ⟶ 𝟙_ (FreeTapedCategory C link) :=
  baseHom (fun i => ε[X.chains i] : X.chains ⟶ 𝟙_ (∀ i, C i))

/-- The chainwise copy $\boxtimes_i \Delta_{X_i}$. -/
def chainCopy (X : FreeTapedCategory C link) : X ⟶ X ⊗ X :=
  baseHom (fun i => Δ[X.chains i] : X.chains ⟶ X.chains ⊗ X.chains)

variable (C link) in
/-- The deletion as a rearrangement, $\varepsilon_A : A \to \mathbf{1}$, from the identity
functor to the functor constant at the unit. -/
def deletionRearrangement : RearrangementFamily (FreeTapedCategory C link) :=
  ⟨𝟭 _, (Functor.const _).obj (𝟙_ _), chainDiscard⟩

variable (C link) in
/-- The copy as a rearrangement, $\Delta_A : A \to A \otimes A$, from the identity functor
to the functor $A \mapsto A \otimes A$. -/
def copyRearrangement : RearrangementFamily (FreeTapedCategory C link) :=
  ⟨𝟭 _, Functor.diag _ ⋙ tensor _, chainCopy⟩

variable (C link) in
/-- The rearrangements of the Markov level: the braidings and the deletion. -/
def markovRearrangement :
    (FreeTapedCategory C link ⊕ FreeTapedCategory C link) ⊕ PUnit.{1} →
      RearrangementFamily (FreeTapedCategory C link) :=
  Sum.elim (braidingRearrangement C link) (fun _ => deletionRearrangement C link)

variable (C link) in
/-- The rearrangements of the cartesian level: the braidings, the deletion and the copy. -/
def cartesianRearrangement :
    ((FreeTapedCategory C link ⊕ FreeTapedCategory C link) ⊕ PUnit.{1}) ⊕ PUnit.{1} →
      RearrangementFamily (FreeTapedCategory C link) :=
  Sum.elim (markovRearrangement C link) (fun _ => copyRearrangement C link)

variable (C link) in
/-- The Markov heterogeneous taped category: the free taped category modulo the naturality
at transfers of the chainwise braiding and of the chainwise deletion,
$\tau \mathbin{;} \varepsilon_B = \varepsilon_A$ for a transfer $\tau : A \to B$. The
relation treats the transfer as one generator, its drop and its grab together. It does not
make a drop alone a deletion: in the grab-drop category of a cut the drop is a morphism into
the unit that differs from the deletion (`GB.drop_ne_baseDiscard`). -/
abbrev MarkovTaped := TapedQuotient (markovRearrangement C link)

variable (C link) in
/-- The cartesian heterogeneous taped category. It also imposes
$\tau \mathbin{;} \Delta_B = \Delta_A \mathbin{;} (\tau \otimes \tau)$ for a transfer
$\tau : A \to B$. The level is defined and not studied, for two reasons. The right side of
the relation holds the transfer twice, and in the paper a transfer occupies one slot, so the
second copy of the transfer needs a second slot. In a Markov category the copy is natural
only for the deterministic morphisms, so the relation is sound only for a semantics that
sends every transfer to a deterministic morphism. -/
abbrev CartesianTaped := TapedQuotient (cartesianRearrangement C link)

theorem containsBraiding_markovRearrangement :
    ContainsBraiding (markovRearrangement C link) := fun j => ⟨Sum.inl j, rfl⟩

theorem containsBraiding_cartesianRearrangement :
    ContainsBraiding (cartesianRearrangement C link) := fun j => ⟨Sum.inl (Sum.inl j), rfl⟩

instance : SymmetricCategory (MarkovTaped C link) :=
  symmetricCategoryOf containsBraiding_markovRearrangement

instance : SymmetricCategory (CartesianTaped C link) :=
  symmetricCategoryOf containsBraiding_cartesianRearrangement

/-- The chainwise deletion in the Markov heterogeneous taped category. -/
abbrev discardQ (X : MarkovTaped C link) : X ⟶ 𝟙_ (MarkovTaped C link) :=
  baseQ (fun i => ε[X.as.chains i] : X.as.chains ⟶ 𝟙_ (∀ i, C i))

/-- The chainwise copy in the Markov heterogeneous taped category. -/
abbrev copyQ (X : MarkovTaped C link) : X ⟶ X ⊗ X :=
  baseQ (fun i => Δ[X.as.chains i] : X.as.chains ⟶ X.as.chains ⊗ X.as.chains)

theorem discardQ_tensor (X Y : MarkovTaped C link) :
    discardQ (X ⊗ Y) = (discardQ X ⊗ₘ discardQ Y) ≫ (λ_ _).hom := by
  rw [leftUnitor_hom_eq_baseQ, ← baseQ_tensorHom, ← baseQ_comp]
  exact congrArg baseQ
    (funext fun i => CopyDiscardCategory.discard_tensor (X.as.chains i) (Y.as.chains i))

theorem braiding_hom_eq_baseQ (X Y : MarkovTaped C link) :
    (β_ X Y).hom = baseQ (β_ X.as.chains Y.as.chains).hom := rfl

/-- Every object of the Markov heterogeneous taped category is a comonoid, with the
chainwise copy and deletion. -/
instance comonObj (X : MarkovTaped C link) : ComonObj X where
  counit := discardQ X
  comul := copyQ X
  counit_comul := by
    simp only [discardQ, copyQ, leftUnitor_inv_eq_baseQ, ← baseQ_whiskerRight, ← baseQ_comp]
    exact congrArg baseQ (funext fun i => ComonObj.counit_comul (X.as.chains i))
  comul_counit := by
    simp only [discardQ, copyQ, rightUnitor_inv_eq_baseQ, ← baseQ_whiskerLeft, ← baseQ_comp]
    exact congrArg baseQ (funext fun i => ComonObj.comul_counit (X.as.chains i))
  comul_assoc := by
    simp only [copyQ, associator_hom_eq_baseQ, ← baseQ_whiskerLeft, ← baseQ_whiskerRight,
      ← baseQ_comp]
    exact congrArg baseQ (funext fun i => ComonObj.comul_assoc (X.as.chains i))

instance isCommComonObj (X : MarkovTaped C link) : IsCommComonObj X where
  comul_comm := by
    change copyQ X ≫ (β_ X X).hom = copyQ X
    simp only [copyQ, braiding_hom_eq_baseQ, ← baseQ_comp]
    exact congrArg baseQ (funext fun i => IsCommComonObj.comul_comm (X.as.chains i))

/-- The Markov heterogeneous taped category is a copy-discard category when every chain is
one. -/
instance copyDiscardCategory : CopyDiscardCategory (MarkovTaped C link) where
  copy_tensor X Y := by
    change copyQ (X ⊗ Y) = (copyQ X ⊗ₘ copyQ Y) ≫ tensorμ X X Y Y
    simp only [copyQ, tensorμ, associator_hom_eq_baseQ, associator_inv_eq_baseQ,
      braiding_hom_eq_baseQ, ← baseQ_whiskerLeft, ← baseQ_whiskerRight, ← baseQ_tensorHom,
      ← baseQ_comp]
    exact congrArg baseQ
      (funext fun i => CopyDiscardCategory.copy_tensor (X.as.chains i) (Y.as.chains i))
  discard_tensor X Y := discardQ_tensor X Y
  copy_unit := by
    change copyQ _ = _
    simp only [copyQ, leftUnitor_inv_eq_baseQ]
    exact congrArg baseQ (funext fun i => CopyDiscardCategory.copy_unit (C := C i))
  discard_unit := by
    change discardQ _ = baseQ (𝟙 _)
    exact congrArg baseQ (funext fun i => CopyDiscardCategory.discard_unit (C := C i))

end CopyDiscard

section Markov

variable [∀ i, MarkovCategory (C i)]

/-- The deletion of the Markov heterogeneous taped category is natural in every morphism,
when every chain is a Markov category. Base morphisms satisfy it because the deletion of
each chain is natural, transfers by the relation, and the equation for a monoidal product
follows from the equations for its factors. The statement is about complete expressions,
in which every drop belongs to a transfer with its grab. It fails for the cuts, whose
grab-drop category is not Markov (`GB.not_discard_natural`). -/
theorem discard_natural {X Y : MarkovTaped C link} (f : X ⟶ Y) :
    f ≫ discardQ Y = discardQ X := by
  induction f using quotient_induction with
  | hbase f =>
      rw [← baseQ_comp]
      exact congrArg baseQ (funext fun i => MarkovCategory.discard_natural (f i))
  | htransfer α s t P Q h =>
      exact (MonoidalQuotient.mk_eq_mk_of_rel
        (NaturalAt.intro (Sum.inr PUnit.unit) _ (FreeDirectedTapedCategory.IsTransfer.intro
          (TapedTransfer.mk (link := link) α s t P Q h)))).trans
        (congrArg MonoidalQuotient.mk (Category.comp_id (chainDiscard _)))
  | hcomp f g hf hg => rw [Category.assoc, hg, hf]
  | htensor f g hf hg =>
      rw [discardQ_tensor, discardQ_tensor, ← Category.assoc, tensorHom_comp_tensorHom, hf, hg]

/-- The Markov heterogeneous taped category is a Markov category when every chain is one. -/
instance markovCategory : MarkovCategory (MarkovTaped C link) where
  discard_natural f := discard_natural f

end Markov

section Semantics

variable [∀ i, CopyDiscardCategory (C i)]
variable {D : Type u'} [Category.{v'} D] [MonoidalCategory D] [MarkovCategory D]

/-- The relation of the Markov heterogeneous taped category is sound. Let `G` be a strong
monoidal functor out of the product of the chains into a Markov category, and let `G`
preserve the braiding and send the chainwise deletion to the deletion of its target. For any
images `τ` of the transfers, the functor `lift G τ` of the lift principle sends both
sides of each instance of the relation to the same morphism. For the braiding the reason is
`lift_respects_braidingRelation`. For the deletion the reason is that the deletion of a
Markov category is natural for every morphism. -/
theorem lift_respects_markovRelation (G : (∀ i, C i) ⥤ D) [G.Monoidal]
    (hB : PreservesBraiding G)
    (hdel : ∀ X : ∀ i, C i, G.map (fun i => ε[X i] : X ⟶ 𝟙_ (∀ i, C i)) =
      ε[G.obj X] ≫ Functor.LaxMonoidal.ε G)
    (τ : ∀ (_ : UID) (s t : I) (P : C s) (Q : C t), link s t P Q →
      (G.obj (onChain s P) ⟶ G.obj (onChain t Q)))
    {X Y : FreeTapedCategory C link} (f g : X ⟶ Y)
    (h : NaturalAt IsTransfer (markovRearrangement C link) f g) :
    (lift G τ).map f = (lift G τ).map g := by
  obtain ⟨j, _, ht⟩ := h
  rcases j with j | _
  · exact lift_respects_braidingRelation G hB τ _ _ (NaturalAt.intro j _ ht)
  · obtain ⟨⟨α, s, t, P, Q, hl⟩⟩ := ht
    change (lift G τ).map (transfer α s t P Q hl ≫ chainDiscard _) =
      (lift G τ).map (chainDiscard _ ≫ 𝟙 _)
    rw [Category.comp_id, Functor.map_comp]
    change τ α s t P Q hl ≫ G.map _ = G.map _
    rw [hdel, hdel, MarkovCategory.discard_natural_assoc]

/-- The functor out of the Markov heterogeneous taped category given by the recursion
principle from a strong monoidal functor `G` that preserves the braiding and the deletion,
and any images `τ` of the transfers. -/
def liftMarkov (G : (∀ i, C i) ⥤ D) [G.Monoidal] (hB : PreservesBraiding G)
    (hdel : ∀ X : ∀ i, C i, G.map (fun i => ε[X i] : X ⟶ 𝟙_ (∀ i, C i)) =
      ε[G.obj X] ≫ Functor.LaxMonoidal.ε G)
    (τ : ∀ (_ : UID) (s t : I) (P : C s) (Q : C t), link s t P Q →
      (G.obj (onChain s P) ⟶ G.obj (onChain t Q))) :
    MarkovTaped C link ⥤ D :=
  MonoidalQuotient.lift (lift G τ) (lift_respects_markovRelation G hB hdel τ)

/-- The functor `liftMarkov G hB hdel τ` agrees with `lift G τ` on the free taped
category. -/
theorem liftMarkov_spec (G : (∀ i, C i) ⥤ D) [G.Monoidal] (hB : PreservesBraiding G)
    (hdel : ∀ X : ∀ i, C i, G.map (fun i => ε[X i] : X ⟶ 𝟙_ (∀ i, C i)) =
      ε[G.obj X] ≫ Functor.LaxMonoidal.ε G)
    (τ : ∀ (_ : UID) (s t : I) (P : C s) (Q : C t), link s t P Q →
      (G.obj (onChain s P) ⟶ G.obj (onChain t Q))) :
    Quotient.functor _ ⋙ liftMarkov G hB hdel τ = lift G τ :=
  MonoidalQuotient.lift_spec _ (lift_respects_markovRelation G hB hdel τ)

/-- The glue $\Gamma$ of `para/algebra/Glue.lean` factors through the Markov heterogeneous
taped category when the product of the chains, `chainProduct F i l`, preserves the braiding
and sends the chainwise deletion to the deletion of the target. The first hypothesis holds
for chain functors that preserve the braiding, by `chainProduct_preservesBraiding` of
`para/algebra/TapedRearrangement.lean`. -/
def glueMarkov (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal] (i : I) (l : List I)
    (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l)
    (share : ∀ s t P Q, link s t P Q → ((F s).obj P ≅ (F t).obj Q))
    (hB : PreservesBraiding (chainProduct F i l))
    (hdel : ∀ X : ∀ i, C i, (chainProduct F i l).map (fun i => ε[X i] : X ⟶ 𝟙_ (∀ i, C i)) =
      ε[(chainProduct F i l).obj X] ≫ Functor.LaxMonoidal.ε (chainProduct F i l)) :
    MarkovTaped C link ⥤ D :=
  MonoidalQuotient.lift (glue F i l hnd hall share)
    (lift_respects_markovRelation (chainProduct F i l) hB hdel _)

/-- The factorisation `glueMarkov` agrees with the glue on the free taped category. -/
theorem glueMarkov_spec (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal] (i : I) (l : List I)
    (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l)
    (share : ∀ s t P Q, link s t P Q → ((F s).obj P ≅ (F t).obj Q))
    (hB : PreservesBraiding (chainProduct F i l))
    (hdel : ∀ X : ∀ i, C i, (chainProduct F i l).map (fun i => ε[X i] : X ⟶ 𝟙_ (∀ i, C i)) =
      ε[(chainProduct F i l).obj X] ≫ Functor.LaxMonoidal.ε (chainProduct F i l)) :
    Quotient.functor _ ⋙ glueMarkov F i l hnd hall share hB hdel = glue F i l hnd hall share :=
  MonoidalQuotient.lift_spec _ (lift_respects_markovRelation (chainProduct F i l) hB hdel _)

end Semantics

end FreeTapedCategory

end LeanNCD
