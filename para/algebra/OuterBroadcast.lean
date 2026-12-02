/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.registries.ObjectLift
import para.algebra.BroadcastTaped

/-!
# The outer broadcast of the standard levels

*Models are Morphisms* (the paper) writes the category of deep
learning models as $[\mathbf{BS}^{\mathrm{det}}; \mathcal{I}] \boxtimes
[\mathbf{BS} \boxtimes \mathbf{BS}^{\mathrm{det}}; \mathcal{I}]$. A broadcast written on the
user-facing diagram lifts the seeds and the main chain and leaves the parameters unchanged.
The paper says that "the grab is replicated" and that "the duplicated grabs become a copy
in the full, unified form". the diagram library's counterpart is `lift_tape_seed_over_axes` of
`para/registries/object_lift.py`, which follows the grab of a `Para.OuterTapeSlot` with a
repeat $\Delta_x$ along the lifted axes.

The transfer of `P` from the parameters to the main chain cannot be lifted as the transfer
of `P` to $[P; n]$, since a transfer carries one object. `outerBroadcast` sends it to the
copy $P \to [P; n]$ on the parameters chain, `copyLift`, followed by the transfer of
$[P; n]$. A transfer between the seeds and the main chain is lifted as the inner broadcast
lifts it. The copy is a morphism of $\mathbf{BS}^{\mathrm{det}}$, which is cartesian, so
the parameters chain is required to be cartesian.

A transfer into the parameters chain would be a drop onto an outer slot. Its lift would
have to merge $n$ values into one, which the diagram library does with a sum over the lifted axis. A
Markov category has no such sum, so `GrabbedStandardLevels` takes only the transfers that
do not end on the parameters chain.

`glue_outerBroadcast_grab` proves that the glue of the outer broadcast of a grab of the
main chain from the parameters is the copy $\iota(\Delta_n)$, between the isomorphisms
that remove the units of the other chains.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe w v u

section OnChainHom

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)]

/-- The family of morphisms that is `f` on the chain `s` and the identity of the unit on
every other chain, between the families `onChain s P` and `onChain s P'`. -/
def onChainHom (s : I) {P P' : C s} (f : P ⟶ P') : onChain s P ⟶ onChain s P' :=
  fun i => if h : i = s then by
      subst h
      exact eqToHom (onChain_self i P) ≫ f ≫ eqToHom (onChain_self i P').symm
    else eqToHom (by rw [onChain_of_ne P h, onChain_of_ne P' h])

/-- `onChainHom s f` is an identity away from the chain `s`. -/
theorem onChainHom_of_ne (s : I) {P P' : C s} (f : P ⟶ P') {i : I} (h : i ≠ s) :
    onChainHom s f i = eqToHom (by rw [onChain_of_ne P h, onChain_of_ne P' h]) := by
  simp [onChainHom, h]

/-- `onChainHom s f` is `f` on the chain `s`. -/
theorem onChainHom_self (s : I) {P P' : C s} (f : P ⟶ P') :
    onChainHom s f s = eqToHom (onChain_self s P) ≫ f ≫ eqToHom (onChain_self s P').symm := by
  simp [onChainHom]

variable {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]
  (F : ∀ i, C i ⥤ D) [∀ i, (F i).Monoidal]

omit [BraidedCategory D] in
/-- `F i` sends `onChainHom s f` at a chain `i ≠ s` to a morphism that commutes with the
unit isomorphism. -/
theorem unitPiece_onChainHom (i s : I) {P P' : C s} (f : P ⟶ P') (h : i ≠ s) :
    (F i).map (onChainHom s f i) ≫
        ((F i).mapIso (eqToIso (onChain_of_ne P' h)) ≪≫ (Functor.Monoidal.εIso (F i)).symm).hom =
      ((F i).mapIso (eqToIso (onChain_of_ne P h)) ≪≫ (Functor.Monoidal.εIso (F i)).symm).hom := by
  rw [onChainHom_of_ne s f h]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, ← Functor.map_comp_assoc,
    eqToHom_trans]

/-- `chainProductUnitIso` is natural in the object on a chain that is not listed. -/
theorem chainProductUnitIso_onChainHom : ∀ (i : I) (l : List I) (s : I) {P P' : C s}
    (f : P ⟶ P') (hs : s ∉ i :: l),
    (chainProduct F i l).map (onChainHom s f) ≫ (chainProductUnitIso F i l s P' hs).hom =
      (chainProductUnitIso F i l s P hs).hom
  | i, [], s, P, P', f, hs =>
      unitPiece_onChainHom F i s f (fun h => hs (h ▸ List.mem_singleton_self i))
  | i, j :: l, s, P, P', f, hs => by
      have h : i ≠ s := fun h => hs (h ▸ List.mem_cons_self)
      have ih := chainProductUnitIso_onChainHom j l s f (fun h => hs (List.mem_cons_of_mem i h))
      rw [chainProduct_map_cons]
      simp only [chainProductUnitIso]
      erw [tensorHom_comp_tensorHom_assoc, ih, unitPiece_onChainHom F i s f h]
      rfl

omit [MonoidalCategory D] [BraidedCategory D] [∀ i, (F i).Monoidal] in
/-- `F s` sends `onChainHom s f` at the chain `s` to `F s f`. -/
theorem selfPiece_onChainHom (s : I) {P P' : C s} (f : P ⟶ P') :
    (F s).map (onChainHom s f s) ≫ ((F s).mapIso (eqToIso (onChain_self s P'))).hom =
      ((F s).mapIso (eqToIso (onChain_self s P))).hom ≫ (F s).map f := by
  rw [onChainHom_self]
  simp

omit [BraidedCategory D] in
/-- A rearrangement of the naturality of the right unitor. -/
theorem rightUnitor_piece {A A' B B' X X' : D} (x : A ⟶ A') (e : A ⟶ X) (e' : A' ⟶ X')
    (g : X ⟶ X') (y : B ⟶ B') (u : B ⟶ 𝟙_ D) (u' : B' ⟶ 𝟙_ D) (hx : x ≫ e' = e ≫ g)
    (hy : y ≫ u' = u) :
    ((x ≫ e') ⊗ₘ (y ≫ u')) ≫ (ρ_ X').hom = ((e ⊗ₘ u) ≫ (ρ_ X).hom) ≫ g := by
  rw [hx, hy, ← Category.comp_id u, ← tensorHom_comp_tensorHom, Category.comp_id,
    Category.assoc, tensorHom_id, rightUnitor_naturality, Category.assoc]

omit [BraidedCategory D] in
/-- A rearrangement of the naturality of the left unitor. -/
theorem leftUnitor_piece {A A' B B' X X' : D} (x : A ⟶ A') (e : A ⟶ 𝟙_ D)
    (e' : A' ⟶ 𝟙_ D) (y : B ⟶ B') (c : B ⟶ X) (c' : B' ⟶ X') (g : X ⟶ X')
    (hx : x ≫ e' = e) (hy : y ≫ c' = c ≫ g) :
    ((x ≫ e') ⊗ₘ (y ≫ c')) ≫ (λ_ X').hom = ((e ⊗ₘ c) ≫ (λ_ X).hom) ≫ g := by
  rw [hx, hy, ← Category.comp_id e, ← tensorHom_comp_tensorHom, Category.comp_id,
    Category.assoc, id_tensorHom, leftUnitor_naturality, Category.assoc]

/-- `chainProductChainIso` is natural in the object on its chain: the glue of the base
morphism `onChainHom s f` is `F s f` between the isomorphisms that remove the units of the
other chains. -/
theorem chainProductChainIso_onChainHom : ∀ (i : I) (l : List I) (s : I) {P P' : C s}
    (f : P ⟶ P') (hs : s ∈ i :: l) (hnd : (i :: l).Nodup),
    (chainProduct F i l).map (onChainHom s f) ≫ (chainProductChainIso F i l s P' hs hnd).hom =
      (chainProductChainIso F i l s P hs hnd).hom ≫ (F s).map f
  | i, [], s, P, P', f, hs, hnd => by
      obtain rfl := List.mem_singleton.mp hs
      exact selfPiece_onChainHom F s f
  | i, j :: l, s, P, P', f, hs, hnd => by
      rw [chainProduct_map_cons]
      by_cases h : s = i
      · subst h
        simp only [chainProductChainIso, dite_true]
        erw [tensorHom_comp_tensorHom_assoc]
        exact rightUnitor_piece _ _ _ _ _ _ _ (selfPiece_onChainHom F s f)
          (chainProductUnitIso_onChainHom F j l s f _)
      · simp only [chainProductChainIso, h, dite_false]
        erw [tensorHom_comp_tensorHom_assoc]
        exact leftUnitor_piece _ _ _ _ _ _ _ (unitPiece_onChainHom F i s f (Ne.symm h))
          (chainProductChainIso_onChainHom j l s f _ _)

end OnChainHom

section Outer

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] [BraidedCategory M]
variable {Det : Type u} [Category.{v} Det] [CartesianMonoidalCategory Det] [BraidedCategory Det]
variable (ι : Det ⥤ M)

/-- The transfers of the standard levels whose target is not the parameters chain. A
transfer onto the parameters chain is a drop onto an outer slot, which the outer broadcast
cannot lift without a sum. -/
def parameterGrabLink : ∀ s t : Level, levelChains M Det s → levelChains M Det t → Prop :=
  fun s t P Q => heterogeneousLink (levelFunctor ι) s t P Q ∧ t ≠ .parameters

/-- The standard levels with the transfers of `parameterGrabLink`: the parameters are
grabbed and never dropped. -/
abbrev GrabbedStandardLevels := FreeTapedCategory (levelChains M Det) (parameterGrabLink ι)

/-- The inclusion into the standard levels. -/
def GrabbedStandardLevels.toStandardLevels : GrabbedStandardLevels ι ⥤ StandardLevels ι :=
  FreeTapedCategory.linkMap (fun _ _ _ _ h => h.1)

variable {ι} {n : Nat} (hι : InclusionLiftCommutes ι n)

omit [BraidedCategory M] [BraidedCategory Det] in
include hι in
/-- The lift of a transfer that starts on a lifted chain is permitted. -/
theorem parameterGrabLink_lift (s t : Level) (hs : s ≠ .parameters)
    (P : levelChains M Det s) (Q : levelChains M Det t) (h : parameterGrabLink ι s t P Q) :
    parameterGrabLink ι s t ((levelLift n s).obj P) ((levelLift n t).obj Q) := by
  refine ⟨?_, h.2⟩
  change (levelFunctor ι s).obj _ = (levelFunctor ι t).obj _
  rw [levelFunctor_levelLift hι s hs, levelFunctor_levelLift hι t h.2]
  exact congrArg _ h.1

omit [BraidedCategory M] [BraidedCategory Det] in
include hι in
/-- The transfer of the copy $[P; n]$ from the parameters chain is permitted. -/
theorem parameterGrabLink_copy (t : Level) (P : Det) (Q : levelChains M Det t)
    (h : parameterGrabLink ι .parameters t P Q) :
    parameterGrabLink ι .parameters t ((liftFunctor Det n).obj P) ((levelLift n t).obj Q) := by
  refine ⟨?_, h.2⟩
  change ι.obj _ = (levelFunctor ι t).obj _
  rw [hι P, levelFunctor_levelLift hι t h.2]
  exact congrArg _ h.1

/-- The outer broadcast on base morphisms: the base morphism of the family of
`levelLift n`, which is the identity on the parameters and the lift on the other chains. -/
abbrev outerBase (n : Nat) : (∀ l, levelChains M Det l) ⥤ GrabbedStandardLevels ι :=
  Functor.pi' (fun l => Pi.eval (levelChains M Det) l ⋙ levelLift n l) ⋙ FreeTapedCategory.base

/-- The outer broadcast of a transfer. A grab from the parameters chain becomes the copy
$P \to [P; n]$ on that chain followed by the transfer of $[P; n]$. A transfer that starts
on the seeds or the main chain becomes the transfer of the lifted objects, as in the inner
broadcast. A transfer onto the parameters chain is excluded by `parameterGrabLink`. -/
def outerTransfer (α : UID) : ∀ (s t : Level) (P : levelChains M Det s)
    (Q : levelChains M Det t), parameterGrabLink ι s t P Q →
    ((outerBase (ι := ι) n).obj (onChain s P) ⟶ (outerBase n).obj (onChain t Q))
  | s, .parameters, _, _, h => absurd rfl h.2
  | .parameters, t, P, Q, h =>
      FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (levelLift n) .parameters P).hom ≫
        FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (onChainHom (C := levelChains M Det) .parameters (copyLift (Det := Det) P n)) ≫
        FreeTapedCategory.transfer α .parameters t ((liftFunctor Det n).obj P)
          ((levelLift n t).obj Q) (parameterGrabLink_copy hι t P Q h) ≫
        FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (levelLift n) t Q).inv
  | .seeds, t, P, Q, h =>
      FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (levelLift n) .seeds P).hom ≫
        FreeTapedCategory.transfer α .seeds t ((levelLift n .seeds).obj P)
          ((levelLift n t).obj Q) (parameterGrabLink_lift hι .seeds t (by decide) P Q h) ≫
        FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (levelLift n) t Q).inv
  | .main, t, P, Q, h =>
      FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (levelLift n) .main P).hom ≫
        FreeTapedCategory.transfer α .main t ((levelLift n .main).obj P)
          ((levelLift n t).obj Q) (parameterGrabLink_lift hι .main t (by decide) P Q h) ≫
        FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (levelLift n) t Q).inv

/-- The outer broadcast of the standard levels over an axis of size `n`, the paper's
$[\mathbf{BS}^{\mathrm{det}}; \mathcal{I}] \boxtimes
[\mathbf{BS} \boxtimes \mathbf{BS}^{\mathrm{det}}; \mathcal{I}]$. It is a functor, and a
strong monoidal one, by `FreeTapedCategory.lift`. -/
def outerBroadcast : GrabbedStandardLevels ι ⥤ GrabbedStandardLevels ι :=
  FreeTapedCategory.lift (outerBase n) (fun α => outerTransfer hι α)

/-- The outer broadcast is strong monoidal. -/
instance : (outerBroadcast hι).Monoidal := FreeTapedCategory.lift_monoidal _ _

/-- The outer broadcast leaves the parameters chain unchanged and lifts the others. -/
theorem outerBroadcast_obj (X : GrabbedStandardLevels ι) :
    (outerBroadcast hι).obj X = ⟨fun l => (levelLift n l).obj (X.chains l)⟩ := rfl

/-- The outer broadcast of a base morphism is the base morphism of the identity on the
parameters chain and of the lifts on the other chains. -/
theorem outerBroadcast_map_base {X Y : ∀ l, levelChains M Det l} (f : X ⟶ Y) :
    (outerBroadcast hι).map
        (FreeTapedCategory.base.map f : (⟨X⟩ : GrabbedStandardLevels ι) ⟶ ⟨Y⟩) =
      FreeTapedCategory.base.map (X := fun l => (levelLift n l).obj (X l))
        (Y := fun l => (levelLift n l).obj (Y l)) (fun l => (levelLift n l).map (f l)) := rfl

/-- The outer broadcast of a transfer of a seed to the main chain is the transfer of the
lifted seed, which is the inner broadcast of `innerBroadcast_map_transfer`. Each index of
the axis gets its own seed. -/
theorem outerBroadcast_map_seed (α : UID) (P : levelChains M Det .seeds)
    (Q : levelChains M Det .main) (h : parameterGrabLink ι .seeds .main P Q) :
    (outerBroadcast hι).map (FreeTapedCategory.transfer α .seeds .main P Q h) =
      FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (levelLift n) .seeds P).hom ≫
        FreeTapedCategory.transfer α Level.seeds Level.main ((levelLift n Level.seeds).obj P)
          ((levelLift n Level.main).obj Q)
          (parameterGrabLink_lift hι Level.seeds Level.main (by decide) P Q h) ≫
        FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (levelLift n) .main Q).inv := rfl

/-- The outer broadcast of a grab of the main chain from the parameters is the copy on the
parameters chain followed by the transfer of the copies. -/
theorem outerBroadcast_map_grab (α : UID) (P : levelChains M Det .parameters)
    (Q : levelChains M Det .main) (h : parameterGrabLink ι .parameters .main P Q) :
    (outerBroadcast hι).map (FreeTapedCategory.transfer α .parameters .main P Q h) =
      FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (levelLift n) .parameters P).hom ≫
        FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (onChainHom (C := levelChains M Det) .parameters (copyLift (Det := Det) P n)) ≫
        FreeTapedCategory.transfer α Level.parameters Level.main ((liftFunctor Det n).obj P)
          ((levelLift n Level.main).obj Q) (parameterGrabLink_copy hι .main P Q h) ≫
        FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (levelLift n) .main Q).inv := rfl

variable (ι) in
/-- The glue of the grabbed standard levels, in the order parameters, seeds, main. -/
def glueGrabbed [ι.Monoidal] : GrabbedStandardLevels ι ⥤ M :=
  glue (levelFunctor ι) .parameters [.seeds, .main] Level.standardOrder_nodup
    Level.mem_standardOrder (fun _ _ _ _ h => eqToIso h.1)

/-- The duplicated grabs become a copy in the full, unified form: the glue of the outer
broadcast of a grab of `P` from the parameters by the main chain is the copy
$\iota(\Delta_n) : \iota(P) \to \iota([P; n])$, between the isomorphisms that remove the
units of the other chains and the identification $\iota([P; n]) = \iota([Q; n])$. -/
theorem glue_outerBroadcast_grab [ι.Monoidal] (α : UID) (P : levelChains M Det .parameters)
    (Q : levelChains M Det .main)
    (h : parameterGrabLink ι .parameters .main P Q) :
    (glueGrabbed ι).map ((outerBroadcast hι).map
        (FreeTapedCategory.transfer α .parameters .main P Q h)) =
      (chainProduct (levelFunctor ι) .parameters [.seeds, .main]).map
          (FreeTapedCategory.onChainMapIso (levelLift n) .parameters P).hom ≫
        (chainProductChainIso (levelFunctor ι) .parameters [.seeds, .main] .parameters P
          (Level.mem_standardOrder _) Level.standardOrder_nodup).hom ≫
        ι.map (copyLift (Det := Det) P n) ≫ eqToHom (parameterGrabLink_copy hι .main P Q h).1 ≫
        (chainProductChainIso (levelFunctor ι) .parameters [.seeds, .main] .main
          ((levelLift n .main).obj Q) (Level.mem_standardOrder _)
          Level.standardOrder_nodup).inv ≫
        (chainProduct (levelFunctor ι) .parameters [.seeds, .main]).map
          (FreeTapedCategory.onChainMapIso (levelLift n) .main Q).inv := by
  have key := chainProductChainIso_onChainHom (levelFunctor ι) .parameters
    [.seeds, .main] .parameters (copyLift (Det := Det) P n) (Level.mem_standardOrder _)
    Level.standardOrder_nodup
  calc _ = (chainProduct (levelFunctor ι) .parameters [.seeds, .main]).map
          (FreeTapedCategory.onChainMapIso (levelLift n) .parameters P).hom ≫
        (chainProduct (levelFunctor ι) .parameters [.seeds, .main]).map
          (onChainHom (C := levelChains M Det) .parameters (copyLift (Det := Det) P n)) ≫
        ((chainProductChainIso (levelFunctor ι) .parameters [.seeds, .main] .parameters
            ((liftFunctor Det n).obj P) (Level.mem_standardOrder _)
            Level.standardOrder_nodup).hom ≫
          eqToHom (parameterGrabLink_copy hι .main P Q h).1 ≫
          (chainProductChainIso (levelFunctor ι) .parameters [.seeds, .main] .main
            ((levelLift n .main).obj Q) (Level.mem_standardOrder _)
            Level.standardOrder_nodup).inv) ≫
        (chainProduct (levelFunctor ι) .parameters [.seeds, .main]).map
          (FreeTapedCategory.onChainMapIso (levelLift n) .main Q).inv := rfl
    _ = _ := by
      simp only [Category.assoc]
      erw [reassoc_of% key]
      rfl

end Outer

end LeanNCD
