/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import para.algebra.Glue
import para.algebra.OpticFunctor
import para.data_structure.VariantTaped

/-!
# Gluing across phases

The glue of *Models are Morphisms* turns a taped expression into one morphism of the target
category $\mathcal{T}$. the paper states that gluing is a functor
when every chain is forward, that it is not a functor when some chain is reverse, and that it
factors through optics for two chains. The authors ruled on 2026-11-25 that the glue runs the
phases, the equivalence classes of the preorder on the chains, in a linear extension of their
order, each phase in its own direction. This file states what the glue is across phases and
proves the cases that the existing constructions reach.

## The glue of a morphism is a comb

The glue of a morphism $F : X \to Y$ runs one phase after another. A covariant phase reads the
domain objects of its chains and writes their codomain objects. A contravariant phase reads
the codomain objects of its chains and writes their domain objects. A phase also passes the
objects that later phases load to the next phase, as a residual. The glue of $F$ is therefore
a sequence of morphisms $f_k : M_{k-1} \otimes A_k \to B_k \otimes M_k$, one per phase, with
the residuals $M_k$ taken up to sliding a morphism from the end of one phase to the start of
the next. Such a sequence with $n$ phases is an $n$-comb. An optic is a 2-comb.

- `CombFrom T M ps` is a representative that starts from the residual `M`, with the inputs and
  outputs `ps` of the phases. Its last residual is discarded by a morphism to the unit, which
  sliding makes equivalent to a last phase with no residual. `CombHom T M ps` is its class
  under `CombFrom.Slide`, and `CombHom.ev` is its realisation as one morphism of `T`.
- `CombHom.oneEquiv`: a 1-comb is a morphism of `T`.
- `CombHom.opticEquiv`: a 2-comb is an optic, and `CombHom.ev_eq_optic_ev` relates the two
  realisations.
- `CombFrom.comp` composes combs phase by phase, in order on a covariant phase and in the
  opposite order on a contravariant phase. `CombHom.comp` is the composite on classes.
  `CombRep.comp_ofHom` and `CombRep.comp_ofOpticRep` check it against the composition of `T`
  and of `Optic T`.

## What is proved

- One phase, every chain covariant: `VariantTaped.glueForward` and
  `VariantTaped.glueHeterogeneous` are strong monoidal functors into a braided target, and
  `VariantTaped.forwardComb` reads the glue as a 1-comb, whose map into combs preserves
  composition by `VariantTaped.oneEquiv_forwardComb_comp`.
- Two phases, forward before reverse, in the two-chain category over a cartesian category:
  `MultidirectionalCategory.phaseComb` is the 2-comb of the optic $\Phi(F)$, and
  `MultidirectionalCategory.phaseGlue` is its realisation.
  `MultidirectionalCategory.phaseGlue_eq_glue` identifies the realisation with the glue
  `ev ∘ Φ` of `para/algebra/OpticFunctor.lean`, and
  `MultidirectionalCategory.phaseComb_comp` follows from the functoriality of $\Phi$.
- `Optic.ev_comp_ne`: the realisation of optics does not preserve composition, with a
  counterexample over `Type`.
- `ThreePhase.time_forward_lt_reverse` and `ThreePhase.time_reverse_lt_update`: the schedule
  of `para/processing/Schedule.lean` runs the three phases of the three-phase category in
  the order in which a 3-comb runs them.

## What is stated and what is open

- `ThreePhaseGlueFactorsThroughCombs` states that the three-phase category, forward before
  reverse before update, maps into 3-combs, compatibly with base morphisms, transfers and
  composites. `para/algebra/CombCategory.lean` proves it over a cartesian symmetric
  monoidal category, together with a stronger form that also constrains products. The
  statement over a symmetric monoidal category that is not cartesian is open.
- The statement for $n$ phases, for a general `VariantTapedData`, is not stated formally.
- The glue of a category whose chains are all contravariant is not built.

The vault note the project notes across Phases.md` explains the construction and the
choices left to the authors.

the diagram library's counterpart is `para/algebra/tie_tapes.py`, which glues a `MultiCategory` by joining
the drop and the grab of each slot in a hypergraph. the diagram library has no combs.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory Opposite CovariantOrContravariant

universe w v u v' u'

section Forward

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {T : Type u'} [Category.{v'} T] [MonoidalCategory T]

/-- The data of a multidirectional heterogeneous taped category whose chains are all
covariant, with any preorder. -/
def VariantTapedData.forward (order : Preorder I) (F : ∀ i, C i ⥤ T) [∀ i, (F i).Monoidal] :
    VariantTapedData I C T where
  order := order
  variance _ := covariant
  functor := F
  functorMonoidal i := (inferInstance : (F i).Monoidal)
  phasesShareDirection := @phasesShareDirection_of_constant I order _ (fun _ _ => rfl)

variable [DecidableEq I] (order : Preorder I) (F : ∀ i, C i ⥤ T) [∀ i, (F i).Monoidal]

/-- In the all-covariant category, a transfer drops its source object on its source chain. -/
theorem VariantTapedData.forward_transferSource {s t : I} (hst : s ≠ t) (P : C s) (Q : C t) :
    (VariantTapedData.forward order F).transferSource s t P Q = onChain s P :=
  (VariantTapedData.transfer_covariant_covariant hst rfl rfl P Q).1

/-- In the all-covariant category, a transfer grabs its target object on its target chain. -/
theorem VariantTapedData.forward_transferTarget {s t : I} (hst : s ≠ t) (P : C s) (Q : C t) :
    (VariantTapedData.forward order F).transferTarget s t P Q = onChain t Q :=
  (VariantTapedData.transfer_covariant_covariant hst rfl rfl P Q).2

/-- The functor that forgets the preorder of an all-covariant multidirectional heterogeneous
taped category. It is the identity on base morphisms and sends each transfer to the transfer
of the heterogeneous taped category with the same slot. -/
def VariantTaped.forgetOrder :
    VariantTaped (VariantTapedData.forward order F) ⥤ HeterogeneousTaped F :=
  letI B : (∀ i, C i) ⥤ HeterogeneousTaped F := FreeTapedCategory.base
  letI : B.Monoidal := FreeTapedCategory.base_monoidal
  FreeDirectedTapedCategory.lift B fun {_ _} τ =>
    match τ with
    | .mk α s t P Q h =>
      eqToHom (congrArg FreeTapedCategory.mk
          (VariantTapedData.forward_transferSource order F h.1 P Q)) ≫
        FreeTapedCategory.transfer α s t P Q h.2.2 ≫
        eqToHom (congrArg FreeTapedCategory.mk
          (VariantTapedData.forward_transferTarget order F h.1 P Q).symm)

instance : (VariantTaped.forgetOrder order F).Monoidal :=
  FreeDirectedTapedCategory.lift_monoidal _ _

variable [BraidedCategory T]

/-- The glue of an all-covariant multidirectional heterogeneous taped category: forget the
preorder, then glue the heterogeneous taped category. -/
def VariantTaped.glueForward (i : I) (l : List I) (hnd : (i :: l).Nodup)
    (hall : ∀ s, s ∈ i :: l) : VariantTaped (VariantTapedData.forward order F) ⥤ T :=
  VariantTaped.forgetOrder order F ⋙ glueHeterogeneous F i l hnd hall

instance (i : I) (l : List I) (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l) :
    (VariantTaped.glueForward order F i l hnd hall).Monoidal :=
  inferInstanceAs (VariantTaped.forgetOrder order F ⋙ glueHeterogeneous F i l hnd hall).Monoidal

/-- The glue of an all-covariant category sends a base morphism to the chainwise product of
its components. -/
theorem VariantTaped.glueForward_map_base (i : I) (l : List I) (hnd : (i :: l).Nodup)
    (hall : ∀ s, s ∈ i :: l) {X Y : ∀ i, C i} (f : X ⟶ Y) :
    (VariantTaped.glueForward order F i l hnd hall).map
        (FreeDirectedTapedCategory.baseHom (X := ⟨X⟩) (Y := ⟨Y⟩) f) =
      (chainProduct F i l).map f := rfl

/-- The glue of the heterogeneous instance `VariantTapedData.heterogeneous F` of the ruling:
`VariantTaped.toHeterogeneous`, then `glueHeterogeneous`. It is a strong monoidal functor,
which is the claim of the appendix of the paper that gluing is a
functor when every chain is forward. -/
def VariantTaped.glueHeterogeneous (i : I) (l : List I) (hnd : (i :: l).Nodup)
    (hall : ∀ s, s ∈ i :: l) : VariantTaped (VariantTapedData.heterogeneous (I := I) F) ⥤ T :=
  VariantTaped.toHeterogeneous F ⋙ LeanNCD.glueHeterogeneous F i l hnd hall

instance (i : I) (l : List I) (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l) :
    (VariantTaped.glueHeterogeneous F i l hnd hall).Monoidal :=
  letI : (VariantTaped.toMultidirectional
      (VariantTapedData.heterogeneous_agrees (I := I) F)).Monoidal :=
    FreeDirectedTapedCategory.lift_monoidal _ _
  letI : (MultidirectionalTaped.toHeterogeneous (I := I) F).Monoidal :=
    letI B : (∀ i, (MultidirectionalData.heterogeneous (I := I) F).Chain i) ⥤
        HeterogeneousTaped F := FreeTapedCategory.base
    letI : B.Monoidal := FreeTapedCategory.base_monoidal
    FreeDirectedTapedCategory.lift_monoidal B _
  letI : (VariantTaped.toHeterogeneous (I := I) F).Monoidal :=
    inferInstanceAs (VariantTaped.toMultidirectional _ ⋙
      MultidirectionalTaped.toHeterogeneous F).Monoidal
  inferInstanceAs (VariantTaped.toHeterogeneous F ⋙ LeanNCD.glueHeterogeneous F i l hnd hall).Monoidal

end Forward

section Comb

variable (T : Type u') [Category.{v'} T] [MonoidalCategory T]

/-- The tail of a comb in `T` that starts from the residual `M`, with one entry `(A, B)` per
phase: the input `A` and the output `B` of the phase. The phase maps `M ⊗ A` to `B ⊗ N` and
passes the residual `N` on. After the last phase the residual is discarded by a morphism to
the unit. An $n$-comb is a `CombFrom T (𝟙_ T) ps` with `ps` of length $n$. -/
inductive CombFrom : T → List (T × T) → Type (max u' v')
  | cap {M : T} (e : M ⟶ 𝟙_ T) : CombFrom M []
  | step {M : T} (A B N : T) {ps : List (T × T)} (f : M ⊗ A ⟶ B ⊗ N) (rest : CombFrom N ps) :
      CombFrom M ((A, B) :: ps)

/-- A representative of a comb whose phases have the inputs and outputs `ps`. -/
abbrev CombRep (ps : List (T × T)) := CombFrom T (𝟙_ T) ps

namespace CombFrom

variable {T}

/-- The tail `c` read from the residual `M` through `h : M ⟶ M'`: `h` runs before the first
phase. -/
def precomp {M M' : T} (h : M ⟶ M') : ∀ {ps : List (T × T)}, CombFrom T M' ps → CombFrom T M ps
  | _, cap e => cap (h ≫ e)
  | _, step A B N f r => step A B N (h ▷ A ≫ f) r

/-- One slide of a comb, the relation of the coend that defines combs. A morphism
`h : N ⟶ N'` moves from the end of one phase to the start of the next, at any residual. -/
inductive Slide : ∀ {M : T} {ps : List (T × T)}, CombFrom T M ps → CombFrom T M ps → Prop
  | head {M A B N N' : T} {ps : List (T × T)} (h : N ⟶ N') (f : M ⊗ A ⟶ B ⊗ N)
      (r : CombFrom T N' ps) :
      Slide (step A B N' (f ≫ B ◁ h) r) (step A B N f (r.precomp h))
  | tail {M A B N : T} {ps : List (T × T)} (f : M ⊗ A ⟶ B ⊗ N) {r r' : CombFrom T N ps} :
      Slide r r' → Slide (step A B N f r) (step A B N f r')

/-- The product of the inputs of the phases, nested to the right and closed by the unit. -/
def inputs : List (T × T) → T
  | [] => 𝟙_ T
  | p :: ps => p.1 ⊗ inputs ps

/-- The product of the outputs of the phases, nested to the right and closed by the unit. -/
def outputs : List (T × T) → T
  | [] => 𝟙_ T
  | p :: ps => p.2 ⊗ outputs ps

/-- The realisation of a comb as one morphism of `T`: run the phases one after the other,
each on its own input, passing the residual from each phase to the next. -/
def ev : ∀ {M : T} {ps : List (T × T)}, CombFrom T M ps → (M ⊗ inputs ps ⟶ outputs ps)
  | _, _, cap e => (ρ_ _).hom ≫ e
  | _, _, step _ B _ f r => (α_ _ _ _).inv ≫ f ▷ _ ≫ (α_ _ _ _).hom ≫ B ◁ ev r

/-- Reading a comb tail through `h` runs `h` on the residual before its realisation. -/
theorem ev_precomp {M M' : T} (h : M ⟶ M') :
    ∀ {ps : List (T × T)} (c : CombFrom T M' ps), (c.precomp h).ev = h ▷ _ ≫ c.ev
  | _, cap e => by
      exact (rightUnitor_naturality_assoc h e).symm
  | _, step A B N f r => by
      dsimp only [precomp, ev, inputs]
      simp only [comp_whiskerRight, Category.assoc]
      rw [associator_inv_naturality_left_assoc]

/-- Two comb tails related by one slide have the same realisation. -/
theorem ev_slide {M : T} {ps : List (T × T)} {c c' : CombFrom T M ps} (hc : Slide c c') :
    c.ev = c'.ev := by
  induction hc with
  | head h f r =>
      dsimp only [ev, inputs, outputs]
      simp only [ev_precomp, comp_whiskerRight, Category.assoc, whiskerLeft_comp]
      rw [associator_naturality_middle_assoc]
  | tail f _ ih => simp only [ev, ih]

end CombFrom

/-- A comb: the class of a representative under the sliding relation. -/
def CombHom (M : T) (ps : List (T × T)) : Type (max u' v') :=
  Quot (CombFrom.Slide (T := T) (M := M) (ps := ps))

variable {T}

/-- The class of a representative. -/
def CombFrom.toHom {M : T} {ps : List (T × T)} (c : CombFrom T M ps) : CombHom T M ps :=
  Quot.mk _ c

/-- The realisation of a comb, well defined on classes. -/
def CombHom.ev {M : T} {ps : List (T × T)} (c : CombHom T M ps) :
    M ⊗ CombFrom.inputs ps ⟶ CombFrom.outputs ps :=
  Quot.lift CombFrom.ev (fun _ _ h => CombFrom.ev_slide h) c

/-- The realisation of the class of a representative is the realisation of the
representative. -/
theorem CombHom.ev_toHom {M : T} {ps : List (T × T)} (c : CombFrom T M ps) :
    c.toHom.ev = c.ev := rfl

section OnePhase

open CombFrom

/-- The 1-comb of a morphism `g : A ⟶ B`, with the unit as its residual. -/
def CombFrom.ofHom {A B : T} (g : A ⟶ B) : CombRep T [(A, B)] :=
  step A B (𝟙_ T) ((λ_ A).hom ≫ g ≫ (ρ_ B).inv) (cap (𝟙 _))

/-- The morphism of a 1-comb: the phase map with the residual discarded. -/
def CombFrom.toOneHom {A B : T} : CombRep T [(A, B)] → (A ⟶ B)
  | step _ _ _ f (cap e) => (λ_ A).inv ≫ f ≫ B ◁ e ≫ (ρ_ B).hom

@[simp]
theorem CombFrom.toOneHom_step {A B N : T} (f : 𝟙_ T ⊗ A ⟶ B ⊗ N) (e : N ⟶ 𝟙_ T) :
    (step A B N f (cap e)).toOneHom = (λ_ A).inv ≫ f ≫ B ◁ e ≫ (ρ_ B).hom := rfl

/-- Two 1-combs related by one slide have the same morphism. -/
theorem CombFrom.toOneHom_slide {A B : T} {c c' : CombRep T [(A, B)]} (hc : Slide c c') :
    c.toOneHom = c'.toOneHom := by
  cases hc with
  | head h f r =>
      cases r with
      | cap e => simp [toOneHom, precomp]
  | tail f h' => cases h'

/-- A 1-comb is a morphism of `T`. -/
def CombHom.oneEquiv (A B : T) : CombHom T (𝟙_ T) [(A, B)] ≃ (A ⟶ B) where
  toFun := Quot.lift CombFrom.toOneHom (fun _ _ h => CombFrom.toOneHom_slide h)
  invFun g := (CombFrom.ofHom g).toHom
  left_inv := by
    rintro ⟨c⟩
    rcases c with _ | ⟨_, _, N, f, r⟩
    rcases r with ⟨e⟩
    change (step A B (𝟙_ T) ((λ_ A).hom ≫ ((λ_ A).inv ≫ f ≫ B ◁ e ≫ (ρ_ B).hom) ≫ (ρ_ B).inv)
      (cap (𝟙 _))).toHom = (step A B N f (cap e)).toHom
    have : step A B N f (cap e) = step A B N f ((cap (𝟙 (𝟙_ T))).precomp e) := by
      simp [precomp]
    rw [this]
    refine Eq.trans ?_ (Quot.sound (Slide.head e f (cap (𝟙 _))))
    simp
    rfl
  right_inv g := by
    change (λ_ A).inv ≫ ((λ_ A).hom ≫ g ≫ (ρ_ B).inv) ≫ B ◁ 𝟙 _ ≫ (ρ_ B).hom = g
    simp

/-- The realisation of the 1-comb of `g` is `g`, up to unitors. -/
theorem CombFrom.ev_ofHom {A B : T} (g : A ⟶ B) :
    (CombFrom.ofHom g).ev = (λ_ _).hom ≫ (ρ_ A).hom ≫ g ≫ (ρ_ B).inv := by
  dsimp only [ofHom, ev, inputs, outputs]
  monoidal

end OnePhase

section TwoPhase

open CombFrom

variable [BraidedCategory T]

/-- The optic of a 2-comb. The first phase is the forward map and the second phase, followed
by the discarding of its residual, is the reverse map. -/
def CombFrom.toOpticRep {X Y Z W : T} :
    CombRep T [(X, Y), (Z, W)] → Optic.Rep (C := T) ⟨X, W⟩ ⟨Y, Z⟩
  | step _ _ N f (step _ _ _ g (cap e)) => ⟨N, (λ_ X).inv ≫ f, g ≫ W ◁ e ≫ (ρ_ W).hom⟩

omit [BraidedCategory T] in
@[simp]
theorem CombFrom.toOpticRep_step {X Y Z W N N' : T} (f : 𝟙_ T ⊗ X ⟶ Y ⊗ N)
    (g : N ⊗ Z ⟶ W ⊗ N') (e : N' ⟶ 𝟙_ T) :
    (step X Y N f (step Z W N' g (cap e))).toOpticRep =
      ⟨N, (λ_ X).inv ≫ f, g ≫ W ◁ e ≫ (ρ_ W).hom⟩ := rfl

/-- The 2-comb of an optic `⟨l | r⟩_M`: the first phase is `l`, the second phase is `r`, and
the second residual is the unit. -/
def CombFrom.ofOpticRep {X Y Z W : T} (R : Optic.Rep (C := T) ⟨X, W⟩ ⟨Y, Z⟩) :
    CombRep T [(X, Y), (Z, W)] :=
  step X Y R.residual ((λ_ X).hom ≫ R.fwdMap)
    (step Z W (𝟙_ T) (R.revMap ≫ (ρ_ W).inv) (cap (𝟙 _)))

omit [BraidedCategory T] in
/-- Two 2-combs related by one slide have the same optic. -/
theorem CombFrom.toOpticRep_slide {X Y Z W : T} {c c' : CombRep T [(X, Y), (Z, W)]}
    (hc : Slide c c') : c.toOpticRep.toHom = c'.toOpticRep.toHom := by
  cases hc with
  | head h f r =>
      rcases r with _ | ⟨_, _, N', g, ⟨e⟩⟩
      refine Optic.Rep.toHom_eq_of_slide h _ _ _ _ ?_ ?_
      · simp
      · simp
  | tail f h' =>
      cases h' with
      | head h g r =>
          rcases r with ⟨e⟩
          simp [toOpticRep, precomp]
      | tail g h'' => cases h''

omit [BraidedCategory T] in
/-- Two optic representatives related by one slide have the same 2-comb class. -/
theorem CombFrom.ofOpticRep_slide {X Y Z W : T} {R R' : Optic.Rep (C := T) ⟨X, W⟩ ⟨Y, Z⟩}
    (hR : Optic.Slide R R') : (ofOpticRep R).toHom = (ofOpticRep R').toHom := by
  obtain ⟨h, l, r'⟩ := hR
  have e1 : ofOpticRep (⟨_, l ≫ Y ◁ h, r'⟩ : Optic.Rep (C := T) ⟨X, W⟩ ⟨Y, Z⟩) =
      step X Y _ (((λ_ X).hom ≫ l) ≫ Y ◁ h) (step Z W (𝟙_ T) (r' ≫ (ρ_ W).inv) (cap (𝟙 _))) := by
    simp [ofOpticRep]
  have e2 : ofOpticRep (⟨_, l, h ▷ Z ≫ r'⟩ : Optic.Rep (C := T) ⟨X, W⟩ ⟨Y, Z⟩) =
      step X Y _ ((λ_ X).hom ≫ l)
        ((step Z W (𝟙_ T) (r' ≫ (ρ_ W).inv) (cap (𝟙 _))).precomp h) := by
    simp [ofOpticRep, precomp]
  rw [e1, e2]
  exact Quot.sound (Slide.head h _ _)

/-- A 2-comb is an optic. The equivalence sends the class of a 2-comb to the optic whose
forward map is its first phase and whose reverse map is its second phase. -/
def CombHom.opticEquiv (X Y Z W : T) :
    CombHom T (𝟙_ T) [(X, Y), (Z, W)] ≃ ((⟨X, W⟩ : Optic T) ⟶ ⟨Y, Z⟩) where
  toFun := Quot.lift (fun c => c.toOpticRep.toHom) (fun _ _ h => CombFrom.toOpticRep_slide h)
  invFun := Quot.lift (fun R => (ofOpticRep R).toHom) (fun _ _ h => CombFrom.ofOpticRep_slide h)
  left_inv := by
    rintro ⟨c⟩
    rcases c with _ | ⟨_, _, N, f, _ | ⟨_, _, N', g, ⟨e⟩⟩⟩
    change (ofOpticRep (step X Y N f (step Z W N' g (cap e))).toOpticRep).toHom =
      (step X Y N f (step Z W N' g (cap e))).toHom
    calc (ofOpticRep (step X Y N f (step Z W N' g (cap e))).toOpticRep).toHom
        = (step X Y N f (step Z W (𝟙_ T) (g ≫ W ◁ e) (cap (𝟙 _)))).toHom := by
          simp [ofOpticRep]
      _ = (step X Y N f (step Z W N' g ((cap (𝟙 (𝟙_ T))).precomp e))).toHom :=
          Quot.sound (Slide.tail f (Slide.head e g (cap (𝟙 _))))
      _ = (step X Y N f (step Z W N' g (cap e))).toHom := by simp [precomp]
  right_inv := by
    rintro ⟨M, l, r⟩
    change (ofOpticRep ⟨M, l, r⟩).toOpticRep.toHom = Optic.Rep.toHom ⟨M, l, r⟩
    simp [ofOpticRep, toOpticRep]

omit [BraidedCategory T] in
/-- The realisation of a 2-comb is the evaluation of its optic, up to the unitors that close
the products of inputs and outputs. -/
theorem CombFrom.ev_eq_optic_ev {X Y Z W : T} (c : CombRep T [(X, Y), (Z, W)]) :
    c.ev = (λ_ _).hom ≫ X ◁ (ρ_ Z).hom ≫ c.toOpticRep.ev ≫ Y ◁ (ρ_ W).inv := by
  rcases c with _ | ⟨_, _, N, f, _ | ⟨_, _, N', g, ⟨e⟩⟩⟩
  rw [toOpticRep_step]
  dsimp only [ev, Optic.Rep.ev, inputs, outputs]
  monoidal

/-- The realisation of a 2-comb is the evaluation of its optic, up to unitors, on classes. -/
theorem CombHom.ev_eq_optic_ev {X Y Z W : T} (c : CombHom T (𝟙_ T) [(X, Y), (Z, W)]) :
    c.ev = (λ_ _).hom ≫ X ◁ (ρ_ Z).hom ≫ Optic.ev (CombHom.opticEquiv X Y Z W c) ≫
      Y ◁ (ρ_ W).inv := by
  induction c using Quot.inductionOn with
  | h c => exact CombFrom.ev_eq_optic_ev c

end TwoPhase

section Composition

open CombFrom

variable [BraidedCategory T]

/-- The input and the output of a phase of variance `d` whose comb runs from the object `p.1`
to the object `p.2`. A covariant phase reads `p.1` and writes `p.2`, and a contravariant phase
reads `p.2` and writes `p.1`, as `CovariantOrContravariant.readBack` states. -/
abbrev orient : CovariantOrContravariant → T × T → T × T
  | covariant, p => p
  | contravariant, p => (p.2, p.1)

/-- The phases of two composable combs, `X ⟶ Y` and `Y ⟶ Z`. Each entry is the variance of a
phase and the objects of `X`, `Y` and `Z` on it. -/
abbrev PhaseObjects (T : Type u') := List (CovariantOrContravariant × T × T × T)

/-- The inputs and outputs of the phases of a comb `X ⟶ Y`. A covariant phase reads its
object of `X` and writes its object of `Y`. A contravariant phase reads its object of `Y`
and writes its object of `X`. -/
abbrev PhaseObjects.first (qs : PhaseObjects T) : List (T × T) :=
  qs.map fun q => orient q.1 (q.2.1, q.2.2.1)

/-- The inputs and outputs of the phases of a comb `Y ⟶ Z`. -/
abbrev PhaseObjects.second (qs : PhaseObjects T) : List (T × T) :=
  qs.map fun q => orient q.1 (q.2.2.1, q.2.2.2)

/-- The inputs and outputs of the phases of a comb `X ⟶ Z`. -/
abbrev PhaseObjects.outer (qs : PhaseObjects T) : List (T × T) :=
  qs.map fun q => orient q.1 (q.2.1, q.2.2.2)

/-- The composite of two comb tails, phase by phase. A covariant phase runs the phase of the
first comb and then the phase of the second. A contravariant phase runs the phase of the
second comb and then the phase of the first, as the reverse maps of a composite optic do.
The residual of the composite is the product of the two residuals. A covariant phase uses
the braiding twice, to bring the residual of the first comb to its input and to put the
new residuals in order. A contravariant phase needs no braiding. -/
def CombFrom.comp : ∀ (qs : PhaseObjects T) {M N : T}, CombFrom T M qs.first →
    CombFrom T N qs.second → CombFrom T (M ⊗ N) qs.outer
  | [], _, _, cap e, cap e' => cap ((e ⊗ₘ e') ≫ (λ_ _).hom)
  | (covariant, X, _, Z) :: qs, M, N, step _ _ N₁ f r, step _ _ N₂ g r' =>
      step X Z (N₁ ⊗ N₂)
        ((β_ M N).hom ▷ X ≫ (α_ _ _ _).hom ≫ N ◁ f ≫ (α_ _ _ _).inv ≫ g ▷ N₁ ≫
          (α_ _ _ _).hom ≫ Z ◁ (β_ N₂ N₁).hom)
        (CombFrom.comp qs r r')
  | (contravariant, X, _, Z) :: qs, M, _, step _ _ _ f r, step _ _ N₂ g r' =>
      step Z X _
        ((α_ _ _ _).hom ≫ M ◁ g ≫ (α_ _ _ _).inv ≫ f ▷ N₂ ≫ (α_ _ _ _).hom)
        (CombFrom.comp qs r r')

/-- The composite of two combs that both start from the unit residual. -/
def CombRep.comp (qs : PhaseObjects T) (F : CombRep T qs.first) (G : CombRep T qs.second) :
    CombRep T qs.outer :=
  (CombFrom.comp qs F G).precomp (λ_ (𝟙_ T)).inv

/-- The braiding of the unit with itself is the identity. -/
theorem braiding_unit_unit : (β_ (𝟙_ T) (𝟙_ T)).hom = 𝟙 _ := by
  have h := braiding_leftUnitor (𝟙_ T)
  rw [unitors_equal] at h
  exact (cancel_mono _).1 (h.trans (Category.id_comp _).symm)

/-- The composite of comb tails on a covariant phase. -/
theorem CombFrom.comp_covariant {X Y Z M N N₁ N₂ : T} (qs : PhaseObjects T)
    (f : M ⊗ X ⟶ Y ⊗ N₁) (r : CombFrom T N₁ qs.first) (g : N ⊗ Y ⟶ Z ⊗ N₂)
    (r' : CombFrom T N₂ qs.second) :
    CombFrom.comp ((covariant, X, Y, Z) :: qs) (step X Y N₁ f r) (step Y Z N₂ g r') =
      step X Z (N₁ ⊗ N₂)
        ((β_ M N).hom ▷ X ≫ (α_ _ _ _).hom ≫ N ◁ f ≫ (α_ _ _ _).inv ≫ g ▷ N₁ ≫
          (α_ _ _ _).hom ≫ Z ◁ (β_ N₂ N₁).hom) (CombFrom.comp qs r r') := rfl

/-- The composite of comb tails on a contravariant phase. -/
theorem CombFrom.comp_contravariant {X Y Z M N N₁ N₂ : T} (qs : PhaseObjects T)
    (f : M ⊗ Y ⟶ X ⊗ N₁) (r : CombFrom T N₁ qs.first) (g : N ⊗ Z ⟶ Y ⊗ N₂)
    (r' : CombFrom T N₂ qs.second) :
    CombFrom.comp ((contravariant, X, Y, Z) :: qs) (step Y X N₁ f r) (step Z Y N₂ g r') =
      step Z X (N₁ ⊗ N₂)
        ((α_ _ _ _).hom ≫ M ◁ g ≫ (α_ _ _ _).inv ≫ f ▷ N₂ ≫ (α_ _ _ _).hom)
        (CombFrom.comp qs r r') := rfl

omit [BraidedCategory T] in
@[simp]
theorem CombFrom.precomp_step {M M' A B N : T} {ps : List (T × T)} (h : M ⟶ M')
    (f : M' ⊗ A ⟶ B ⊗ N) (r : CombFrom T N ps) :
    (step A B N f r).precomp h = step A B N (h ▷ A ≫ f) r := rfl

omit [BraidedCategory T] in
/-- Two comb tails with the same class give the same class after the same first phase. -/
theorem CombFrom.step_toHom_congr {M A B N : T} {ps : List (T × T)} (f : M ⊗ A ⟶ B ⊗ N)
    {r r' : CombFrom T N ps} (h : r.toHom = r'.toHom) :
    (step A B N f r).toHom = (step A B N f r').toHom := by
  have := Quot.eqvGen_exact h
  clear h
  induction this with
  | rel _ _ hs => exact Quot.sound (Slide.tail f hs)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [BraidedCategory T] in
/-- Two comb tails with the same class give the same class when read through the same
morphism. -/
theorem CombFrom.precomp_toHom_congr {M M' : T} (h : M ⟶ M') {ps : List (T × T)}
    {c c' : CombFrom T M' ps} (hc : c.toHom = c'.toHom) :
    (c.precomp h).toHom = (c'.precomp h).toHom := by
  have := Quot.eqvGen_exact hc
  clear hc
  induction this with
  | rel _ _ hs =>
      cases hs with
      | head h' f r =>
          have e : (step _ _ _ (f ≫ _ ◁ h') r).precomp h =
              step _ _ _ ((h ▷ _ ≫ f) ≫ _ ◁ h') r := by
            simp [precomp]
          rw [e]
          exact Quot.sound (Slide.head h' _ r)
      | tail f hs' => exact Quot.sound (Slide.tail _ hs')
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Reading the first comb tail through `h` reads the composite through $h \triangleright N$. -/
theorem CombFrom.comp_precomp_left : ∀ (qs : PhaseObjects T) {M M' N : T} (h : M ⟶ M')
    (F : CombFrom T M' qs.first) (G : CombFrom T N qs.second),
    CombFrom.comp qs (F.precomp h) G = (CombFrom.comp qs F G).precomp (h ▷ N)
  | [], _, _, _, h, cap e, cap e' => by
      simp only [comp, precomp]
      congr 1
      simp [tensorHom_def]
  | (covariant, X, _, Z) :: qs, M, M', N, h, step _ _ N₁ f r, step _ _ N₂ g r' => by
      dsimp only at *
      rw [precomp_step, comp_covariant, comp_covariant, precomp_step]
      congr 1
      rw [← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left,
        comp_whiskerRight_assoc]
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [associator_naturality_middle_assoc]
  | (contravariant, X, _, Z) :: qs, M, M', N, h, step _ _ N₁ f r, step _ _ N₂ g r' => by
      dsimp only at *
      rw [precomp_step, comp_contravariant, comp_contravariant, precomp_step]
      congr 1
      simp only [comp_whiskerRight, Category.assoc]
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left_assoc]

/-- Reading the second comb tail through `h` reads the composite through $M \triangleleft h$. -/
theorem CombFrom.comp_precomp_right : ∀ (qs : PhaseObjects T) {M N N' : T} (h : N ⟶ N')
    (F : CombFrom T M qs.first) (G : CombFrom T N' qs.second),
    CombFrom.comp qs F (G.precomp h) = (CombFrom.comp qs F G).precomp (M ◁ h)
  | [], _, _, _, h, cap e, cap e' => by
      simp only [comp, precomp]
      congr 1
      simp [tensorHom_def']
  | (covariant, X, _, Z) :: qs, M, N, N', h, step _ _ N₁ f r, step _ _ N₂ g r' => by
      dsimp only at *
      rw [precomp_step, comp_covariant, comp_covariant, precomp_step]
      congr 1
      rw [← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_right,
        comp_whiskerRight_assoc]
      simp only [comp_whiskerRight, Category.assoc]
      rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
        associator_inv_naturality_left_assoc]
  | (contravariant, X, _, Z) :: qs, M, N, N', h, step _ _ N₁ f r, step _ _ N₂ g r' => by
      dsimp only at *
      rw [precomp_step, comp_contravariant, comp_contravariant, precomp_step]
      congr 1
      simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      rw [associator_naturality_middle_assoc]

/-- A slide of the first comb tail gives a composite with the same class. -/
theorem CombFrom.comp_slide_left : ∀ (qs : PhaseObjects T) {M N : T}
    {F F' : CombFrom T M qs.first} (G : CombFrom T N qs.second), Slide F F' →
    (CombFrom.comp qs F G).toHom = (CombFrom.comp qs F' G).toHom
  | [], _, _, _, _, _, hs => by cases hs
  | (covariant, X, Y, Z) :: qs, M, N, _, _, step _ _ N₂ g r', hs => by
      cases hs with
      | head h f r =>
          dsimp only at *
          rw [comp_covariant, comp_covariant, comp_precomp_left]
          refine Eq.trans ?_ (Quot.sound (Slide.head (h ▷ N₂) _ _))
          congr 2
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
            associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp,
            BraidedCategory.braiding_naturality_right, MonoidalCategory.whiskerLeft_comp]
      | tail f hs' =>
          dsimp only at *
          rw [comp_covariant, comp_covariant]
          exact step_toHom_congr _ (comp_slide_left qs r' hs')
  | (contravariant, X, Y, Z) :: qs, M, N, _, _, step _ _ N₂ g r', hs => by
      cases hs with
      | head h f r =>
          dsimp only at *
          rw [comp_contravariant, comp_contravariant, comp_precomp_left]
          refine Eq.trans ?_ (Quot.sound (Slide.head (h ▷ N₂) _ _))
          congr 2
          simp only [comp_whiskerRight, Category.assoc]
          rw [associator_naturality_middle]
      | tail f hs' =>
          dsimp only at *
          rw [comp_contravariant, comp_contravariant]
          exact step_toHom_congr _ (comp_slide_left qs r' hs')

/-- A slide of the second comb tail gives a composite with the same class. -/
theorem CombFrom.comp_slide_right : ∀ (qs : PhaseObjects T) {M N : T}
    (F : CombFrom T M qs.first) {G G' : CombFrom T N qs.second}, Slide G G' →
    (CombFrom.comp qs F G).toHom = (CombFrom.comp qs F G').toHom
  | [], _, _, _, _, _, hs => by cases hs
  | (covariant, X, Y, Z) :: qs, M, N, step _ _ N₁ f r, _, _, hs => by
      cases hs with
      | head h g r' =>
          dsimp only at *
          rw [comp_covariant, comp_covariant, comp_precomp_right]
          refine Eq.trans ?_ (Quot.sound (Slide.head (N₁ ◁ h) _ _))
          congr 2
          simp only [comp_whiskerRight, Category.assoc]
          rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
            BraidedCategory.braiding_naturality_left, MonoidalCategory.whiskerLeft_comp]
      | tail g hs' =>
          dsimp only at *
          rw [comp_covariant, comp_covariant]
          exact step_toHom_congr _ (comp_slide_right qs r hs')
  | (contravariant, X, Y, Z) :: qs, M, N, step _ _ N₁ f r, _, _, hs => by
      cases hs with
      | head h g r' =>
          dsimp only at *
          rw [comp_contravariant, comp_contravariant, comp_precomp_right]
          refine Eq.trans ?_ (Quot.sound (Slide.head (N₁ ◁ h) _ _))
          congr 2
          simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
          rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
            associator_naturality_right]
      | tail g hs' =>
          dsimp only at *
          rw [comp_contravariant, comp_contravariant]
          exact step_toHom_congr _ (comp_slide_right qs r hs')

/-- The composite of combs, well defined on classes. -/
def CombHom.comp (qs : PhaseObjects T) :
    CombHom T (𝟙_ T) qs.first → CombHom T (𝟙_ T) qs.second → CombHom T (𝟙_ T) qs.outer :=
  Quot.lift₂ (fun F G => (CombRep.comp qs F G).toHom)
    (fun F _ _ hG => precomp_toHom_congr _ (comp_slide_right qs F hG))
    (fun _ _ G hF => precomp_toHom_congr _ (comp_slide_left qs G hF))

/-- The composite of the classes of two representatives is the class of their composite. -/
theorem CombHom.comp_toHom (qs : PhaseObjects T) (F : CombRep T qs.first)
    (G : CombRep T qs.second) :
    CombHom.comp qs F.toHom G.toHom = (CombRep.comp qs F G).toHom := rfl

/-- For two phases, forward then reverse, the composite of combs is the composite of optics
`Optic.Rep.comp`. This checks `CombFrom.comp` against the composition of
`para/data_structure/Optic.lean`. -/
theorem CombRep.comp_ofOpticRep {X W Y Z U V : T} (R : Optic.Rep (C := T) ⟨X, W⟩ ⟨Y, Z⟩)
    (S : Optic.Rep (C := T) ⟨Y, Z⟩ ⟨U, V⟩) :
    (CombRep.comp [(covariant, X, Y, U), (contravariant, W, Z, V)] (ofOpticRep R)
      (ofOpticRep S)).toOpticRep = R.comp S := by
  obtain ⟨M, l, r⟩ := R
  obtain ⟨N, l', r'⟩ := S
  change (step X U (M ⊗ N) _ (step V W _ _ (cap _))).toOpticRep = _
  rw [toOpticRep_step]
  simp only [Optic.Rep.comp, Optic.Rep.mk.injEq, heq_eq_eq, true_and]
  refine ⟨?_, ?_⟩
  · rw [braiding_unit_unit]
    monoidal
  · simp only [tensorHom_id, MonoidalCategory.whiskerRight_id, Category.id_comp]
    monoidal

/-- For one covariant phase, the composite of combs is the composite of morphisms of `T`.
This checks `CombFrom.comp` against the composition of `T`. -/
theorem CombRep.comp_ofHom {X Y Z : T} (g : X ⟶ Y) (g' : Y ⟶ Z) :
    (CombRep.comp [(covariant, X, Y, Z)] (ofHom g) (ofHom g')).toOneHom = g ≫ g' := by
  change (step X Z (𝟙_ T ⊗ 𝟙_ T) _ (cap _)).toOneHom = _
  rw [toOneHom_step, braiding_unit_unit]
  simp only [tensorHom_id, MonoidalCategory.whiskerRight_id, Category.id_comp]
  monoidal

end Composition

end Comb

section TwoChainGlue

open MultidirectionalCategory CartesianMonoidalCategory

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- The phase glue of the two-chain category $\mathcal{M}(\mathcal{C})$ as a comb: the
2-comb of the optic $\Phi(F)$. The forward chain is the first phase, and its input is the
domain object of the forward chain. The reverse chain is the second phase, and its input is
the codomain object of the reverse chain. -/
def MultidirectionalCategory.phaseComb {A B : MultidirectionalCategory C} (F : A ⟶ B) :
    CombHom C (𝟙_ C) [(fwdObj A.chains, fwdObj B.chains), (revObj B.chains, revObj A.chains)] :=
  (CombHom.opticEquiv _ _ _ _).symm (toOptic.map F)

/-- The phase glue of the two-chain category: the realisation of `phaseComb F`. It runs the
forward phase, then the reverse phase. -/
def MultidirectionalCategory.phaseGlue {A B : MultidirectionalCategory C} (F : A ⟶ B) :
    𝟙_ C ⊗ (fwdObj A.chains ⊗ (revObj B.chains ⊗ 𝟙_ C)) ⟶
      fwdObj B.chains ⊗ (revObj A.chains ⊗ 𝟙_ C) :=
  (phaseComb F).ev

/-- The phase glue of the two-chain category is the glue
`MultidirectionalCategory.glue F = ev (Φ F)` of `para/algebra/OpticFunctor.lean`, up to the
unitors that close the products of the inputs and the outputs of the phases. The equation
holds essentially by definition, since `phaseComb F` is the comb of the optic $\Phi(F)$, so it
identifies the two definitions of the glue. The statement that gluing factors through optics,
with the glue read off any representative of $\Phi(F)$, is `glue_eq_ev_of_toOptic_eq` of
`para/algebra/OpticFunctor.lean`. -/
theorem MultidirectionalCategory.phaseGlue_eq_glue {A B : MultidirectionalCategory C}
    (F : A ⟶ B) :
    phaseGlue F = (λ_ _).hom ≫ fwdObj A.chains ◁ (ρ_ _).hom ≫ glue F ≫
      fwdObj B.chains ◁ (ρ_ _).inv := by
  rw [phaseGlue, CombHom.ev_eq_optic_ev, phaseComb]
  erw [Equiv.apply_symm_apply]
  rfl

/-- The optic of the comb of a composite is the composite of the optics of the two combs. The
map into 2-combs is the functor $\Phi$ read through `CombHom.opticEquiv`, so the statement is
immediate from the functoriality of $\Phi$. The same fact in terms of the composite of combs
`CombHom.comp` is `MultidirectionalCategory.phaseComb_comp_comb` of
`para/algebra/CombCategory.lean`, which uses `CombHom.opticEquiv_comp` of that file. -/
theorem MultidirectionalCategory.phaseComb_comp {A B D : MultidirectionalCategory C}
    (F : A ⟶ B) (G : B ⟶ D) :
    CombHom.opticEquiv _ _ _ _ (phaseComb (F ≫ G)) =
      CombHom.opticEquiv _ _ _ _ (phaseComb F) ≫ CombHom.opticEquiv _ _ _ _ (phaseComb G) := by
  simp only [phaseComb]
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact toOptic.map_comp F G

/-- The phase glue of a base morphism $f \boxtimes g^{\mathrm{op}}$ runs `f` beside `g`, up to
unitors. -/
theorem MultidirectionalCategory.phaseGlue_base {X W Y Z : C} (f : X ⟶ Y) (g : Z ⟶ W) :
    phaseGlue (base f g) = (λ_ _).hom ≫ X ◁ (ρ_ Z).hom ≫
      ((f ≫ (ρ_ Y).inv) ▷ Z ≫ (α_ Y (𝟙_ C) Z).hom ≫ Y ◁ ((λ_ Z).hom ≫ g)) ≫
        Y ◁ (ρ_ W).inv := by
  rw [phaseGlue_eq_glue, glue_base]
  rfl

/-- The phase glue of a transfer joins its save and its load into one wire, up to unitors. -/
theorem MultidirectionalCategory.phaseGlue_transfer (α : UID) (P : C) :
    phaseGlue (transfer α P) = (λ_ _).hom ≫ P ◁ (ρ_ (𝟙_ C)).hom ≫
      ((λ_ P).inv ▷ 𝟙_ C ≫ (α_ _ _ _).hom ≫ 𝟙_ C ◁ (ρ_ P).hom) ≫ 𝟙_ C ◁ (ρ_ P).inv := by
  rw [phaseGlue_eq_glue, glue_transfer]
  rfl

end TwoChainGlue

section NotAFunctor

/-- The base optic `f ⊠ g^op` over `Type`, for the counterexample. -/
abbrev natBase (f g : ℕ → ℕ) : (⟨ℕ, ℕ⟩ : Optic (Type)) ⟶ ⟨ℕ, ℕ⟩ :=
  Optic.base (C := Type) (TypeCat.ofHom f) (TypeCat.ofHom g)

/-- The realisation of optics does not preserve composition. For optics
`F : X ⊠ W^op ⟶ Y ⊠ Z^op` and `G : Y ⊠ Z^op ⟶ U ⊠ V^op`, the realisations have the types
`ev F : X ⊗ Z ⟶ Y ⊗ W` and `ev G : Y ⊗ V ⟶ U ⊗ Z`. They compose only when `Y ⊗ W = Y ⊗ V`,
so the statement that the glue is a functor into `T` is ill-typed in general. Where the types
agree, the statement is false. Over `Type`, with every object `ℕ`, the optic
`F = id ⊠ succ^op` and the optic `G = id ⊠ double^op` give
`ev (F ≫ G) (0, 0) = (0, 1)`, since the composite runs the reverse part of `G` first.
`ev F ≫ ev G` sends `(0, 0)` to `(0, 2)`, since it runs the reverse part of `F` first. -/
theorem Optic.ev_comp_ne :
    Optic.ev (natBase id (· + 1) ≫ natBase id (2 * ·)) ≠
      Optic.ev (natBase id (· + 1)) ≫ Optic.ev (natBase id (2 * ·)) := by
  intro h
  have h0 := congrArg (fun k => k ((0, 0) : ℕ × ℕ)) h
  rw [Optic.base_comp] at h0
  change ((0 : ℕ), 1) = ((0 : ℕ), 2) at h0
  simp at h0

end NotAFunctor

section ThreePhaseCombs

open CombFrom FreeDirectedTapedCategory

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The three-phase category, forward before reverse before update. -/
abbrev ThreePhaseTaped := VariantTaped (VariantTapedData.threePhase C)

variable {C}

/-- The object of the forward chain, as an object of `C`. -/
abbrev ThreePhase.fwd (X : ThreePhaseTaped C) : C := X.chains .forward

/-- The object of the reverse chain, read in `C`. -/
abbrev ThreePhase.rev (X : ThreePhaseTaped C) : C := unop (X.chains .reverse : Cᵒᵖ)

/-- The object of the update chain, as an object of `C`. -/
abbrev ThreePhase.upd (X : ThreePhaseTaped C) : C := X.chains .update

/-- The inputs and outputs of the three phases of a morphism `X ⟶ Y`: the forward phase reads
`X` and writes `Y`, the reverse phase reads `Y` and writes `X`, and the update phase reads
`X` and writes `Y`. -/
def ThreePhase.signature (X Y : ThreePhaseTaped C) : List (C × C) :=
  [(fwd X, fwd Y), (rev Y, rev X), (upd X, upd Y)]

/-- The phases of two composable morphisms `X ⟶ Y ⟶ Z` of the three-phase category. -/
def ThreePhase.objects (X Y Z : ThreePhaseTaped C) : PhaseObjects C :=
  [(covariant, fwd X, fwd Y, fwd Z), (contravariant, rev X, rev Y, rev Z),
    (covariant, upd X, upd Y, upd Z)]

/-- The 3-comb of a base morphism: each phase applies the component of its chain, and every
residual is the unit. -/
def ThreePhase.baseComb {X Y : ThreePhaseTaped C} (f : X.chains ⟶ Y.chains) :
    CombRep C (signature X Y) :=
  step (fwd X) (fwd Y) (𝟙_ C) ((λ_ _).hom ≫ (f .forward : fwd X ⟶ fwd Y) ≫ (ρ_ _).inv)
    (step (rev Y) (rev X) (𝟙_ C)
      ((λ_ _).hom ≫ (f .reverse : (X.chains .reverse : Cᵒᵖ) ⟶ Y.chains .reverse).unop ≫
        (ρ_ _).inv)
      (step (upd X) (upd Y) (𝟙_ C) ((λ_ _).hom ≫ (f .update : upd X ⟶ upd Y) ≫ (ρ_ _).inv)
        (cap (𝟙 _))))

/-- The 3-comb of a transfer. The dropped object enters as the input of the phase of its
source chain, is carried as the residual through the phases between, and leaves as the
output of the phase of its target chain. A transfer from the forward chain to the reverse
chain carries the activation from the forward pass to the reverse pass. A transfer from the
reverse chain to the update chain carries the gradient. A transfer from the forward chain to
the update chain carries the parameters across the reverse pass. -/
def ThreePhase.transferComb :
    ∀ (s t : ThreePhase) (P : Directed (ThreePhase.variance s) C)
      (Q : Directed (ThreePhase.variance t) C), (VariantTapedData.threePhase C).link s t P Q →
      CombRep C (signature ⟨(VariantTapedData.threePhase C).transferSource s t P Q⟩
        ⟨(VariantTapedData.threePhase C).transferTarget s t P Q⟩)
  | .forward, .reverse, P, Q, h =>
      show CombRep C [(P, 𝟙_ C), (𝟙_ C, unop (Q : Cᵒᵖ)), (𝟙_ C, 𝟙_ C)] from
      step _ _ P (𝟙 _) (step _ _ (𝟙_ C) (eqToHom h.2.2 ▷ _) (step _ _ (𝟙_ C) (𝟙 _) (cap (𝟙 _))))
  | .reverse, .update, P, Q, h =>
      show CombRep C [(𝟙_ C, 𝟙_ C), (unop (P : Cᵒᵖ), 𝟙_ C), (𝟙_ C, Q)] from
      step _ _ (𝟙_ C) (𝟙 _) (step _ _ (unop (P : Cᵒᵖ)) (𝟙 _)
        (step _ _ (𝟙_ C) (eqToHom h.2.2 ▷ _) (cap (𝟙 _))))
  | .forward, .update, P, Q, h =>
      show CombRep C [(P, 𝟙_ C), (𝟙_ C, 𝟙_ C), (𝟙_ C, Q)] from
      step _ _ P (𝟙 _) (step _ _ P ((ρ_ _).hom ≫ (λ_ _).inv)
        (step _ _ (𝟙_ C) (eqToHom h.2.2 ▷ _) (cap (𝟙 _))))
  | .forward, .forward, _, _, h => absurd rfl h.1
  | .reverse, .reverse, _, _, h => absurd rfl h.1
  | .update, .update, _, _, h => absurd rfl h.1
  | .reverse, .forward, _, _, h => False.elim ((by decide : ¬ (1 : ℕ) ≤ 0) h.2.1)
  | .update, .forward, _, _, h => False.elim ((by decide : ¬ (2 : ℕ) ≤ 0) h.2.1)
  | .update, .reverse, _, _, h => False.elim ((by decide : ¬ (2 : ℕ) ≤ 1) h.2.1)

variable (C) [SymmetricCategory C]

/-- The statement that gluing the three-phase category factors through 3-combs. There is a
map `Ψ` from the morphisms of the three-phase category to 3-combs over `C` that sends a base
morphism to `ThreePhase.baseComb`, a transfer to `ThreePhase.transferComb`, and a composite
to the composite of combs `CombHom.comp`. The phase glue of a morphism `F` is then the
realisation `(Ψ F).ev`: it runs the forward phase, then the reverse phase, then the update
phase, each in its own direction.

The statement constrains `Ψ` only on base morphisms, bare transfers and composites. It does
not determine `Ψ` on a product of morphisms, and so not on a transfer whiskered by an
object, since combs are given no monoidal product here. `threePhaseGlueFactorsThroughCombs`
of `para/algebra/CombCategory.lean` proves the statement for a cartesian symmetric monoidal
category `C`. The statement for a symmetric monoidal category that is not cartesian is open.
The recommended form is `ThreePhaseGlueFactorsThroughCombsMonoidal` of the same file, which
adds a clause for products, so that `Ψ` is unique by `ThreePhase.comb_unique`, and which is
proved there for a cartesian `C`. -/
def ThreePhaseGlueFactorsThroughCombs : Prop :=
  ∃ Ψ : ∀ {X Y : ThreePhaseTaped C}, (X ⟶ Y) → CombHom C (𝟙_ C) (ThreePhase.signature X Y),
    (∀ {X Y : ThreePhaseTaped C} (f : X.chains ⟶ Y.chains),
      Ψ (baseHom (X := X) (Y := Y) f) = (ThreePhase.baseComb f).toHom) ∧
    (∀ (α : UID) (s t : ThreePhase) (P : Directed (ThreePhase.variance s) C)
        (Q : Directed (ThreePhase.variance t) C) (h : (VariantTapedData.threePhase C).link s t P Q),
      Ψ (VariantTaped.transfer _ α s t P Q h) = (ThreePhase.transferComb s t P Q h).toHom) ∧
    (∀ {X Y Z : ThreePhaseTaped C} (F : X ⟶ Y) (G : Y ⟶ Z),
      Ψ (F ≫ G) = CombHom.comp (ThreePhase.objects X Y Z) (Ψ F) (Ψ G))

end ThreePhaseCombs

section OnePhaseGlue

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {T : Type u'} [Category.{v'} T] [MonoidalCategory T]
  [BraidedCategory T] (order : Preorder I) (F : ∀ i, C i ⥤ T) [∀ i, (F i).Monoidal]
  (i : I) (l : List I) (hnd : (i :: l).Nodup) (hall : ∀ s, s ∈ i :: l)

/-- The phase glue of an all-covariant multidirectional heterogeneous taped category, with
all chains run as one phase: the 1-comb of the glue. -/
def VariantTaped.forwardComb {X Y : VariantTaped (VariantTapedData.forward order F)}
    (G : X ⟶ Y) : CombRep T [((VariantTaped.glueForward order F i l hnd hall).obj X,
      (VariantTaped.glueForward order F i l hnd hall).obj Y)] :=
  CombFrom.ofHom ((VariantTaped.glueForward order F i l hnd hall).map G)

/-- With one phase, the comb of a morphism is its glue. -/
theorem VariantTaped.oneEquiv_forwardComb {X Y : VariantTaped (VariantTapedData.forward order F)}
    (G : X ⟶ Y) :
    CombHom.oneEquiv _ _ (VariantTaped.forwardComb order F i l hnd hall G).toHom =
      (VariantTaped.glueForward order F i l hnd hall).map G :=
  (CombHom.oneEquiv _ _).right_inv _

/-- With one phase, the map into combs preserves composition, because the glue is a functor. -/
theorem VariantTaped.oneEquiv_forwardComb_comp
    {X Y Z : VariantTaped (VariantTapedData.forward order F)} (G : X ⟶ Y) (G' : Y ⟶ Z) :
    CombHom.oneEquiv _ _ (VariantTaped.forwardComb order F i l hnd hall (G ≫ G')).toHom =
      CombHom.oneEquiv _ _ (VariantTaped.forwardComb order F i l hnd hall G).toHom ≫
        CombHom.oneEquiv _ _ (VariantTaped.forwardComb order F i l hnd hall G').toHom := by
  simp only [VariantTaped.oneEquiv_forwardComb, Functor.map_comp]

/-- With one phase, the realisation of the comb of a morphism is its glue, up to unitors. -/
theorem VariantTaped.ev_forwardComb {X Y : VariantTaped (VariantTapedData.forward order F)}
    (G : X ⟶ Y) :
    (VariantTaped.forwardComb order F i l hnd hall G).ev =
      (λ_ _).hom ≫ (ρ_ _).hom ≫ (VariantTaped.glueForward order F i l hnd hall).map G ≫
        (ρ_ _).inv :=
  CombFrom.ev_ofHom _

end OnePhaseGlue

section PhaseSchedule

/-- The schedule `time` of `para/processing/Schedule.lean` orders the steps first by phase.
In the three-phase category the forward phase comes before the reverse phase, and the
reverse phase before the update phase, which is the order in which a 3-comb runs its
phases. -/
theorem ThreePhase.phase_forward_lt_reverse :
    phase ThreePhase.forward < phase ThreePhase.reverse :=
  phase_lt (by decide) (by decide)

/-- In the three-phase category the reverse phase comes before the update phase. -/
theorem ThreePhase.phase_reverse_lt_update :
    phase ThreePhase.reverse < phase ThreePhase.update :=
  phase_lt (by decide) (by decide)

/-- Every step of the forward phase runs before every step of the reverse phase in the
schedule of `schedulable_of_allowed`, whatever their positions within the phase. -/
theorem ThreePhase.time_forward_lt_reverse (ts : List (StepTransfer ThreePhase)) (k k' : ℕ) :
    time ThreePhase.variance ts (.forward, k) < time ThreePhase.variance ts (.reverse, k') :=
  by simp [time, Prod.Lex.toLex_lt_toLex, ThreePhase.phase_forward_lt_reverse]

/-- Every step of the reverse phase runs before every step of the update phase. -/
theorem ThreePhase.time_reverse_lt_update (ts : List (StepTransfer ThreePhase)) (k k' : ℕ) :
    time ThreePhase.variance ts (.reverse, k) < time ThreePhase.variance ts (.update, k') :=
  by simp [time, Prod.Lex.toLex_lt_toLex, ThreePhase.phase_reverse_lt_update]

end PhaseSchedule

end LeanNCD
