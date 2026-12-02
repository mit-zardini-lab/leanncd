/-
Written by Claude Opus 5.5, effort default, 2026-11-26.
-/
import para.algebra.TransferMove
import para.data_structure.VariantTaped
import para.algebra.PhaseGlue

/-!
# The transfer move on chains of either variance

The transfer move of `para/algebra/TransferMove.lean` moves a morphism that both chains of a
transfer share from the chain `s`, before the drop, to the chain `t`, after the grab. The
user ruled on 2026-11-26 that on a reverse chain the moved morphism is read through the
variance of the functor, so a morphism moved from a forward chain to a reverse chain becomes
its opposite there. This file states the move for the multidirectional heterogeneous taped
category `VariantTaped V` of `para/data_structure/VariantTaped.lean`, whose chain functors
are covariant or contravariant.

The four shapes of the move come from `CovariantOrContravariant.readBack`, as the four types
of a transfer do in `VariantTaped.lean`. In the target the move relates
$g \mathbin{;} \mathrm{drop}(P') \mathbin{;} \mathrm{grab}(Q')$ to
$\mathrm{drop}(P) \mathbin{;} \mathrm{grab}(Q) \mathbin{;} g$. A morphism $P \to P'$ of the target
reads back on a chain of variance `d` as a morphism of type `readBack d (P, P')`, which is
$P \to P'$ on a covariant chain and $P' \to P$ on a contravariant chain. A composite read back
through a contravariant functor runs in the opposite order, so on the source chain the moved
morphism runs before the transfer when the chain is covariant and after it when the chain is
contravariant. On the target chain it runs after the transfer when the chain is covariant
and before it when the chain is contravariant. `VariantTransferMove.dropBefore`,
`VariantTransferMove.dropAfter`, `VariantTransferMove.grabBefore` and
`VariantTransferMove.grabAfter` place the moved morphism, and one of each pair is an
identity.

- `VariantTransferMove V` is the move. `VariantTransferMove.glueCongruent_covariant` proves it
  sound for the glue of the all-covariant category `VariantTransferMove.covariantData`,
  `VariantTransferMove.toHeterogeneousCovariant` followed by `glueHeterogeneous`. The data and
  the functor are abbreviations of `VariantTapedData.forward` and `VariantTaped.forgetOrder` of
  `para/algebra/PhaseGlue.lean`, and `VariantTransferMove.glueCongruent_glueForward` states the
  soundness for `VariantTaped.glueForward`.
- `VariantTransferMove.twoChain` is the instance on the two-chain category
  $\mathcal{M}(\mathcal{C})$ for a transfer from the forward chain to the reverse chain,
  relation (A3) of the paper:
  $(h \boxtimes \mathrm{id}) \mathbin{;} \tau(P') \sim
  (\mathrm{id} \boxtimes h^{\mathrm{op}}) \mathbin{;} \tau(P)$. The soundness of every instance
  of the move on the two-chain data for the functor $\Phi$ into optics is
  `VariantTransferMove.twoChain_glueCongruent` of `para/algebra/TransferMoveOptic.lean`.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory Opposite CovariantOrContravariant

universe w v u v' u'

namespace VariantTransferMove

section ReadBack

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The morphism of a chain of variance `d` that a morphism $P \to P'$ of the target reads
back to: $P \to P'$ on a covariant chain and $P' \to P$ on a contravariant chain. -/
abbrev ReadBackHom (d : CovariantOrContravariant) (P P' : C) : Type v :=
  (readBack d (P, P')).1 ⟶ (readBack d (P, P')).2

/-- The morphism of the category `Directed d C` that the functor of the chain receives. -/
def toDirected : ∀ (d : CovariantOrContravariant) {P P' : C}, ReadBackHom d P P' →
    (Directed.ofBase d P ⟶ Directed.ofBase d P')
  | covariant, _, _, g => g
  | contravariant, _, _, g => g.op

/-- The part of the moved morphism that runs on the source chain before the transfer: the
morphism itself on a covariant chain and the identity of the unit on a contravariant
chain. -/
def dropBefore : ∀ (d : CovariantOrContravariant) {P P' : C}, ReadBackHom d P P' →
    ((readBack d (P, 𝟙_ C)).1 ⟶ (readBack d (P', 𝟙_ C)).1)
  | covariant, _, _, g => g
  | contravariant, _, _, _ => 𝟙 _

/-- The part of the moved morphism that runs on the source chain after the transfer: the
identity of the unit on a covariant chain and the morphism itself on a contravariant
chain. -/
def dropAfter : ∀ (d : CovariantOrContravariant) {P P' : C}, ReadBackHom d P P' →
    ((readBack d (P', 𝟙_ C)).2 ⟶ (readBack d (P, 𝟙_ C)).2)
  | covariant, _, _, _ => 𝟙 _
  | contravariant, _, _, g => g

/-- The part of the moved morphism that runs on the target chain before the transfer: the
identity of the unit on a covariant chain and the morphism itself on a contravariant
chain. -/
def grabBefore : ∀ (d : CovariantOrContravariant) {Q Q' : C}, ReadBackHom d Q Q' →
    ((readBack d (𝟙_ C, Q')).1 ⟶ (readBack d (𝟙_ C, Q)).1)
  | covariant, _, _, _ => 𝟙 _
  | contravariant, _, _, g => g

/-- The part of the moved morphism that runs on the target chain after the transfer: the
morphism itself on a covariant chain and the identity of the unit on a contravariant
chain. -/
def grabAfter : ∀ (d : CovariantOrContravariant) {Q Q' : C}, ReadBackHom d Q Q' →
    ((readBack d (𝟙_ C, Q)).2 ⟶ (readBack d (𝟙_ C, Q')).2)
  | covariant, _, _, g => g
  | contravariant, _, _, _ => 𝟙 _

end ReadBack

section UpdateTwo

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]

/-- The family of morphisms that is `a` on the chain `s`, `b` on the chain `t`, and the
identity on every other chain, between two families that agree with `X` away from `s` and
`t`. When `s = t` the chain holds `b`. -/
def updateTwoHom (X : ∀ i, C i) (s t : I) {x x' : C s} {y y' : C t} (a : x ⟶ x')
    (b : y ⟶ y') :
    Function.update (Function.update X s x) t y ⟶
      Function.update (Function.update X s x') t y' := fun i =>
  if ht : i = t then by
    subst ht
    exact eqToHom (Function.update_self i y _) ≫ b ≫
      eqToHom (Function.update_self i y' _).symm
  else if hs : i = s then by
    subst hs
    exact eqToHom (by rw [Function.update_of_ne ht, Function.update_self]) ≫ a ≫
      eqToHom (by rw [Function.update_of_ne ht, Function.update_self])
  else eqToHom (by rw [Function.update_of_ne ht, Function.update_of_ne hs,
    Function.update_of_ne ht, Function.update_of_ne hs])

omit [∀ i, Category.{v} (C i)] in
private theorem update_two_eq {X : ∀ i, C i} {s t i : I} {x : C s} {y : C t} (ht : i ≠ t)
    (hs : i ≠ s) : Function.update (Function.update X s x) t y i = X i := by
  rw [Function.update_of_ne ht, Function.update_of_ne hs]

/-- `updateTwoHom` is `b` on the chain `t`. -/
theorem updateTwoHom_apply_target (X : ∀ i, C i) (s t : I) {x x' : C s} {y y' : C t}
    (a : x ⟶ x') (b : y ⟶ y') :
    updateTwoHom X s t a b t = eqToHom (Function.update_self t y _) ≫ b ≫
      eqToHom (Function.update_self t y' _).symm := by
  simp [updateTwoHom]

/-- `updateTwoHom` is `a` on the chain `s`, when `s ≠ t`. -/
theorem updateTwoHom_apply_source (X : ∀ i, C i) {s t : I} (hst : s ≠ t) {x x' : C s}
    {y y' : C t} (a : x ⟶ x') (b : y ⟶ y') :
    updateTwoHom X s t a b s =
      eqToHom (by rw [Function.update_of_ne hst, Function.update_self]) ≫ a ≫
        eqToHom (by rw [Function.update_of_ne hst, Function.update_self]) := by
  simp [updateTwoHom, hst]

/-- `updateTwoHom` is a cast on a chain other than `s` and `t`. -/
theorem updateTwoHom_apply_of_ne (X : ∀ i, C i) (s t : I) {x x' : C s} {y y' : C t}
    (a : x ⟶ x') (b : y ⟶ y') {i : I} (ht : i ≠ t) (hs : i ≠ s) :
    updateTwoHom X s t a b i =
      eqToHom ((update_two_eq ht hs).trans (update_two_eq ht hs).symm) := by
  simp [updateTwoHom, ht, hs]

/-- The family of identities is the identity. -/
theorem updateTwoHom_id (X : ∀ i, C i) (s t : I) (x : C s) (y : C t) :
    updateTwoHom X s t (𝟙 x) (𝟙 y) = 𝟙 _ := by
  funext i
  by_cases ht : i = t
  · subst ht
    simp [updateTwoHom_apply_target]
  · by_cases hs : i = s
    · subst hs
      simp [updateTwoHom_apply_source X ht]
    · rw [updateTwoHom_apply_of_ne X s t _ _ ht hs]
      simp

variable [∀ i, MonoidalCategory (C i)]

/-- The family with `x` on the chain `s` and the unit on the chain `t` is `onChain s x`. -/
theorem update_two_unit_target {s t : I} (hst : s ≠ t) (x : C s) :
    Function.update (Function.update (fun i => 𝟙_ (C i)) s x) t (𝟙_ (C t)) = onChain s x :=
  Function.update_eq_self_iff.mpr (Function.update_of_ne hst.symm x (fun i => 𝟙_ (C i))).symm

/-- The family with the unit on the chain `s` and `y` on the chain `t` is `onChain t y`. -/
theorem update_two_unit_source (s t : I) (y : C t) :
    Function.update (Function.update (fun i => 𝟙_ (C i)) s (𝟙_ (C s))) t y = onChain t y := by
  change Function.update (Function.update (fun i => 𝟙_ (C i)) s ((fun i => 𝟙_ (C i)) s)) t y =
    _
  rw [Function.update_eq_self]
  rfl

/-- On the unit family, `updateTwoHom` with the identity on the chain `t` is `onChainHom`
on the chain `s`, between casts. -/
theorem updateTwoHom_eq_onChainHom_source {s t : I} (hst : s ≠ t) {x x' : C s}
    (a : x ⟶ x') :
    updateTwoHom (fun i => 𝟙_ (C i)) s t a (𝟙 (𝟙_ (C t))) =
      eqToHom (update_two_unit_target hst x) ≫ onChainHom s a ≫
        eqToHom (update_two_unit_target hst x').symm := by
  funext i
  rw [Pi.comp_apply, Pi.comp_apply, Functor.eqToHom_proj, Functor.eqToHom_proj]
  by_cases ht : i = t
  · subst ht
    rw [updateTwoHom_apply_target, onChainHom_of_ne s a hst.symm]
    simp
  · by_cases hs : i = s
    · subst hs
      rw [updateTwoHom_apply_source _ hst, onChainHom_self]
      simp
    · rw [updateTwoHom_apply_of_ne _ s t _ _ ht hs, onChainHom_of_ne s a hs]
      simp

/-- On the unit family, `updateTwoHom` with the identity on the chain `s` is `onChainHom`
on the chain `t`, between casts. -/
theorem updateTwoHom_eq_onChainHom_target {s t : I} (hst : s ≠ t) {y y' : C t}
    (b : y ⟶ y') :
    updateTwoHom (fun i => 𝟙_ (C i)) s t (𝟙 (𝟙_ (C s))) b =
      eqToHom (update_two_unit_source s t y) ≫ onChainHom t b ≫
        eqToHom (update_two_unit_source s t y').symm := by
  funext i
  rw [Pi.comp_apply, Pi.comp_apply, Functor.eqToHom_proj, Functor.eqToHom_proj]
  by_cases ht : i = t
  · subst ht
    rw [updateTwoHom_apply_target, onChainHom_self]
    simp
  · by_cases hs : i = s
    · subst hs
      rw [updateTwoHom_apply_source _ hst, onChainHom_of_ne t b ht]
      simp
    · rw [updateTwoHom_apply_of_ne _ s t _ _ ht hs, onChainHom_of_ne t b ht]
      simp

end UpdateTwo

end VariantTransferMove

open VariantTransferMove

section Move

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {T : Type u'} [Category.{v'} T] [MonoidalCategory T]

/-- The transfer move of the multidirectional heterogeneous taped category. For a transfer
of the slot `α` from the chain `s` to the chain `t`, and a morphism of the target that both
chains share, `g_s` read back on `s` and `g_t` read back on `t` with equal images in the
target, the move relates the morphism run on `s` to the morphism run on `t`. On each chain
the moved morphism sits on the side of the transfer that the variance of the chain gives,
by `dropBefore`, `dropAfter`, `grabBefore` and `grabAfter`. The two sides have the domain
`V.transferSource s t P Q'` and the codomain `V.transferTarget s t P Q'`. -/
inductive VariantTransferMove (V : VariantTapedData I C T) : HomRel (VariantTaped V)
  | move (α : UID) (s t : I) {P P' : C s} {Q Q' : C t} (h : V.link s t P Q)
      (h' : V.link s t P' Q') (g_s : ReadBackHom (V.variance s) P P')
      (g_t : ReadBackHom (V.variance t) Q Q')
      (hg : (V.functor s).map (toDirected _ g_s) =
        eqToHom h.2.2 ≫ (V.functor t).map (toDirected _ g_t) ≫ eqToHom h'.2.2.symm) :
      VariantTransferMove V
        (FreeDirectedTapedCategory.baseHom (X := ⟨V.transferSource s t P Q'⟩)
            (Y := ⟨V.transferSource s t P' Q'⟩)
            (updateTwoHom (fun i => 𝟙_ (C i)) s t (dropBefore _ g_s) (𝟙 _)) ≫
          VariantTaped.transfer V α s t P' Q' h' ≫
          FreeDirectedTapedCategory.baseHom (X := ⟨V.transferTarget s t P' Q'⟩)
            (Y := ⟨V.transferTarget s t P Q'⟩)
            (updateTwoHom (fun i => 𝟙_ (C i)) s t (dropAfter _ g_s) (𝟙 _)))
        (FreeDirectedTapedCategory.baseHom (X := ⟨V.transferSource s t P Q'⟩)
            (Y := ⟨V.transferSource s t P Q⟩)
            (updateTwoHom (fun i => 𝟙_ (C i)) s t (𝟙 _) (grabBefore _ g_t)) ≫
          VariantTaped.transfer V α s t P Q h ≫
          FreeDirectedTapedCategory.baseHom (X := ⟨V.transferTarget s t P Q⟩)
            (Y := ⟨V.transferTarget s t P Q'⟩)
            (updateTwoHom (fun i => 𝟙_ (C i)) s t (𝟙 _) (grabAfter _ g_t)))

end Move

namespace VariantTransferMove

section Covariant

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {T : Type u'} [Category.{v'} T] [MonoidalCategory T]
  (order : Preorder I) (F : ∀ i, C i ⥤ T) [∀ i, (F i).Monoidal]

/-- The data of a multidirectional heterogeneous taped category whose chains are all
covariant, over the preorder `order`, with the chain `i` holding `C i` and the functor
`F i`. It is `VariantTapedData.forward` of `para/algebra/PhaseGlue.lean`. -/
abbrev covariantData : VariantTapedData I C T := VariantTapedData.forward order F

/-- In the all-covariant category a transfer drops its object on its source chain. -/
theorem covariantData_transferSource {s t : I} (hst : s ≠ t) (P : C s) (Q : C t) :
    (covariantData order F).transferSource s t P Q = onChain s P :=
  (VariantTapedData.transfer_covariant_covariant hst rfl rfl P Q).1

/-- In the all-covariant category a transfer grabs its object on its target chain. -/
theorem covariantData_transferTarget {s t : I} (hst : s ≠ t) (P : C s) (Q : C t) :
    (covariantData order F).transferTarget s t P Q = onChain t Q :=
  (VariantTapedData.transfer_covariant_covariant hst rfl rfl P Q).2

/-- The functor from the all-covariant category to the heterogeneous taped category that
forgets the preorder. It is `VariantTaped.forgetOrder` of `para/algebra/PhaseGlue.lean`. -/
abbrev toHeterogeneousCovariant : VariantTaped (covariantData order F) ⥤ HeterogeneousTaped F :=
  VariantTaped.forgetOrder order F

instance : (toHeterogeneousCovariant order F).Monoidal :=
  FreeDirectedTapedCategory.lift_monoidal _ _

omit [DecidableEq I] in
/-- The base morphism of a cast is a cast. -/
theorem baseHom_eqToHom {Tr : (∀ i, C i) → (∀ i, C i) → Type*} {A B : ∀ i, C i} (e : A = B) :
    FreeDirectedTapedCategory.baseHom (Transfer := Tr) (X := ⟨A⟩) (Y := ⟨B⟩) (eqToHom e) =
      eqToHom (congrArg FreeDirectedTapedCategory.mk e) := by
  subst e
  rfl

omit [DecidableEq I] in
/-- The base morphism of a family between casts is heterogeneously equal to the base
morphism of the family. -/
theorem baseHom_conj_heq {Tr : (∀ i, C i) → (∀ i, C i) → Type*} {A A' B' B : ∀ i, C i}
    (p : A = A') (x : A' ⟶ B') (q : B' = B) :
    FreeDirectedTapedCategory.baseHom (Transfer := Tr) (X := ⟨A⟩) (Y := ⟨B⟩)
        (eqToHom p ≫ x ≫ eqToHom q) ≍
      FreeDirectedTapedCategory.baseHom (Transfer := Tr) (X := ⟨A'⟩) (Y := ⟨B'⟩) x := by
  subst p q
  simp

omit [DecidableEq I] [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]
  [MonoidalCategory T] in
/-- A functor sends heterogeneously equal morphisms to heterogeneously equal morphisms. -/
theorem map_heq {E : Type*} [Category E] (G : E ⥤ T) {X Y X' Y' : E} (hX : X = X')
    (hY : Y = Y') {f : X ⟶ Y} {f' : X' ⟶ Y'} (hf : f ≍ f') : G.map f ≍ G.map f' := by
  subst hX hY
  cases eq_of_heq hf
  rfl

/-- `toHeterogeneousCovariant` sends a transfer to the transfer of the same slot, between
casts. -/
theorem toHeterogeneousCovariant_map_transfer (α : UID) (s t : I) (P : C s) (Q : C t)
    (h : (covariantData order F).link s t P Q) :
    (toHeterogeneousCovariant order F).map (VariantTaped.transfer _ α s t P Q h) =
      eqToHom (congrArg FreeTapedCategory.mk (covariantData_transferSource order F h.1 P Q)) ≫
        FreeTapedCategory.transfer (link := heterogeneousLink F) α s t P Q h.2.2 ≫
        eqToHom (congrArg FreeTapedCategory.mk
          (covariantData_transferTarget order F h.1 P Q).symm) := rfl

/-- `toHeterogeneousCovariant` sends the side of the move run on the source chain to the side
of the heterogeneous transfer move run on the source chain, up to casts. -/
theorem toHeterogeneousCovariant_moveSource (α : UID) (s t : I) {P P' : C s} {Q' : C t}
    (hst : s ≠ t) (h' : (covariantData order F).link s t P' Q')
    (g_s : ReadBackHom ((covariantData order F).variance s) P P') :
    (toHeterogeneousCovariant order F).map
        (FreeDirectedTapedCategory.baseHom (X := ⟨(covariantData order F).transferSource s t P Q'⟩)
            (Y := ⟨(covariantData order F).transferSource s t P' Q'⟩)
            (updateTwoHom (fun i => 𝟙_ (C i)) s t
              (dropBefore ((covariantData order F).variance s) g_s) (𝟙 _)) ≫
          VariantTaped.transfer (covariantData order F) α s t P' Q' h' ≫
          FreeDirectedTapedCategory.baseHom
            (X := ⟨(covariantData order F).transferTarget s t P' Q'⟩)
            (Y := ⟨(covariantData order F).transferTarget s t P Q'⟩)
            (updateTwoHom (fun i => 𝟙_ (C i)) s t
              (dropAfter ((covariantData order F).variance s) g_s) (𝟙 _))) ≍
      (FreeTapedCategory.onChainBase (link := heterogeneousLink F) s g_s ≫
        FreeTapedCategory.transfer (link := heterogeneousLink F) α s t P' Q' h'.2.2) := by
  have e₁ := updateTwoHom_eq_onChainHom_source (C := C) hst
    (dropBefore ((covariantData order F).variance s) g_s)
  have e₃ : updateTwoHom (fun i => 𝟙_ (C i)) s t
      (dropAfter ((covariantData order F).variance s) g_s)
      (𝟙 ((covariantData order F).grabType t Q').2) = 𝟙 _ := updateTwoHom_id _ _ _ _ _
  rw [Functor.map_comp, Functor.map_comp, toHeterogeneousCovariant_map_transfer]
  erw [e₁, e₃, CategoryTheory.Functor.map_id, Category.comp_id]
  refine heq_comp (congrArg FreeTapedCategory.mk (covariantData_transferSource order F hst P Q'))
    (congrArg FreeTapedCategory.mk (covariantData_transferSource order F hst P' Q'))
    (congrArg FreeTapedCategory.mk (covariantData_transferTarget order F hst P' Q'))
    (baseHom_conj_heq _ _ _) ((conj_eqToHom_iff_heq' _ _ _ _).1 rfl)

/-- `toHeterogeneousCovariant` sends the side of the move run on the target chain to the side
of the heterogeneous transfer move run on the target chain, up to casts. -/
theorem toHeterogeneousCovariant_moveTarget (α : UID) (s t : I) {P : C s} {Q Q' : C t}
    (hst : s ≠ t) (h : (covariantData order F).link s t P Q)
    (g_t : ReadBackHom ((covariantData order F).variance t) Q Q') :
    (toHeterogeneousCovariant order F).map
        (FreeDirectedTapedCategory.baseHom (X := ⟨(covariantData order F).transferSource s t P Q'⟩)
            (Y := ⟨(covariantData order F).transferSource s t P Q⟩)
            (updateTwoHom (fun i => 𝟙_ (C i)) s t (𝟙 _)
              (grabBefore ((covariantData order F).variance t) g_t)) ≫
          VariantTaped.transfer (covariantData order F) α s t P Q h ≫
          FreeDirectedTapedCategory.baseHom
            (X := ⟨(covariantData order F).transferTarget s t P Q⟩)
            (Y := ⟨(covariantData order F).transferTarget s t P Q'⟩)
            (updateTwoHom (fun i => 𝟙_ (C i)) s t (𝟙 _)
              (grabAfter ((covariantData order F).variance t) g_t))) ≍
      (FreeTapedCategory.transfer (link := heterogeneousLink F) α s t P Q h.2.2 ≫
        FreeTapedCategory.onChainBase (link := heterogeneousLink F) t g_t) := by
  have e₂ := updateTwoHom_eq_onChainHom_target (C := C) hst
    (grabAfter ((covariantData order F).variance t) g_t)
  have e₄ : updateTwoHom (fun i => 𝟙_ (C i)) s t (𝟙 ((covariantData order F).dropType s P).1)
      (grabBefore ((covariantData order F).variance t) g_t) = 𝟙 _ :=
    updateTwoHom_id _ _ _ _ _
  rw [Functor.map_comp, Functor.map_comp, toHeterogeneousCovariant_map_transfer]
  erw [e₂, e₄, CategoryTheory.Functor.map_id, Category.id_comp]
  refine heq_comp (congrArg FreeTapedCategory.mk (covariantData_transferSource order F hst P Q))
    (congrArg FreeTapedCategory.mk (covariantData_transferTarget order F hst P Q))
    (congrArg FreeTapedCategory.mk (covariantData_transferTarget order F hst P Q'))
    ((conj_eqToHom_iff_heq' _ _ _ _).1 rfl) (baseHom_conj_heq _ _ _)

/-- The transfer move of the all-covariant category is sound for its glue,
`toHeterogeneousCovariant` followed by `glueHeterogeneous`. The functor
`toHeterogeneousCovariant` sends each side of the move to the corresponding side of the
transfer move of the heterogeneous taped category, up to casts, and
`TransferMove.glueCongruent` applies there. -/
theorem glueCongruent_covariant [BraidedCategory T] (i : I) (l : List I)
    (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l)
    {X Y : VariantTaped (covariantData order F)} {f g : X ⟶ Y}
    (hfg : VariantTransferMove (covariantData order F) f g) :
    GlueCongruent (toHeterogeneousCovariant order F ⋙ glueHeterogeneous F i l hnd hall) f g := by
  cases hfg with
  | @move α s t P P' Q Q' h h' g_s g_t hg =>
    have hmove := FreeTapedCategory.TransferMoveCongruence.glueCongruent_heterogeneous F i l
      hnd hall (FreeTapedCategory.TapedCongruence.of
        (FreeTapedCategory.TransferMove.heterogeneous F α s t h.2.2 h'.2.2 g_s g_t hg))
    have hX : (⟨(covariantData order F).transferSource s t P Q'⟩ : HeterogeneousTaped F) =
        ⟨onChain s P⟩ :=
      congrArg _ (covariantData_transferSource order F h.1 P Q')
    have hY : (⟨(covariantData order F).transferTarget s t P Q'⟩ : HeterogeneousTaped F) =
        ⟨onChain t Q'⟩ :=
      congrArg _ (covariantData_transferTarget order F h.1 P Q')
    refine eq_of_heq ((map_heq (glueHeterogeneous F i l hnd hall) hX hY
      (toHeterogeneousCovariant_moveSource order F α s t h.1 h' g_s)).trans
        ((heq_of_eq hmove).trans (map_heq (glueHeterogeneous F i l hnd hall) hX hY
          (toHeterogeneousCovariant_moveTarget order F α s t h.1 h g_t)).symm))

/-- The transfer move of the all-covariant category is sound for its glue
`VariantTaped.glueForward` of `para/algebra/PhaseGlue.lean`. It is
`glueCongruent_covariant`, since `covariantData` is `VariantTapedData.forward` and
`toHeterogeneousCovariant` is `VariantTaped.forgetOrder`. -/
theorem glueCongruent_glueForward [BraidedCategory T] (i : I) (l : List I)
    (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l)
    {X Y : VariantTaped (VariantTapedData.forward order F)} {f g : X ⟶ Y}
    (hfg : VariantTransferMove (VariantTapedData.forward order F) f g) :
    GlueCongruent (VariantTaped.glueForward order F i l hnd hall) f g :=
  glueCongruent_covariant order F i l hnd hall hfg

end Covariant

section TwoChain

open MultidirectionalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- On the two-chain category, `updateTwoHom` from the forward chain to the reverse chain is
the base morphism $f \boxtimes g^{\mathrm{op}}$ of `MultidirectionalCategory.pairHom`. -/
theorem updateTwoHom_twoChain {X W Y Z : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    updateTwoHom (fun i => 𝟙_ ((MultidirectionalData.twoChain C).Chain i)) TwoChain.forward
        TwoChain.reverse (f : X ⟶ Y) (g.op : (op W : Cᵒᵖ) ⟶ op Z) =
      pairHom f g := by
  funext i
  cases i
  · erw [updateTwoHom_apply_source _ (by decide)]
    show eqToHom (rfl : X = X) ≫ f ≫ eqToHom (rfl : Y = Y) = f
    simp
  · erw [updateTwoHom_apply_target]
    show eqToHom (rfl : (op W : Cᵒᵖ) = op W) ≫ g.op ≫ eqToHom (rfl : (op Z : Cᵒᵖ) = op Z) =
      g.op
    simp

/-- The transfer move on the two-chain category $\mathcal{M}(\mathcal{C})$ for the transfer
$\tau$ from the forward chain to the reverse chain, relation (A3) of
the paper: $(h \boxtimes \mathrm{id}) \mathbin{;} \tau(P') \sim
(\mathrm{id} \boxtimes h^{\mathrm{op}}) \mathbin{;} \tau(P)$. A morphism $h$ moved from the
covariant forward chain to the contravariant reverse chain becomes $h^{\mathrm{op}}$ there.
Its soundness for the functor $\Phi$ into optics is
`VariantTransferMove.glueCongruent_twoChain_sliding_of` of
`para/algebra/TransferMoveOptic.lean`. -/
theorem twoChain (α : UID) {P P' : C} (h : P ⟶ P') :
    VariantTransferMove (VariantTapedData.twoChain C)
      (FreeDirectedTapedCategory.baseHom (X := ⟨pair P P'⟩) (Y := ⟨pair P' P'⟩)
          (pairHom h (𝟙 P')) ≫
        VariantTaped.twoChainTransfer α P')
      (FreeDirectedTapedCategory.baseHom (X := ⟨pair P P'⟩) (Y := ⟨pair P P⟩)
          (pairHom (𝟙 P) h) ≫
        VariantTaped.twoChainTransfer α P) := by
  have key := VariantTransferMove.move (V := VariantTapedData.twoChain C) α TwoChain.forward
    TwoChain.reverse (P := P) (P' := P') (Q := op P) (Q' := op P')
    ⟨by decide, trivial, rfl⟩ ⟨by decide, trivial, rfl⟩ h h.op
    (show h = eqToHom (rfl : P = P) ≫ h ≫ eqToHom (rfl : P' = P') by simp)
  have e₁ := updateTwoHom_twoChain (C := C) h (𝟙 P')
  have e₂ := updateTwoHom_twoChain (C := C) (𝟙 P) h
  rw [op_id] at e₁
  erw [e₁, e₂, updateTwoHom_id] at key
  have hid : ∀ A : ∀ i, (MultidirectionalData.twoChain C).Chain i,
      FreeDirectedTapedCategory.baseHom
        (Transfer := (VariantTapedData.twoChain C).Transfer) (X := ⟨A⟩) (Y := ⟨A⟩) (𝟙 A) =
        𝟙 _ := fun _ => rfl
  erw [hid, Category.comp_id, Category.comp_id] at key
  exact key

end TwoChain

end VariantTransferMove

end LeanNCD
