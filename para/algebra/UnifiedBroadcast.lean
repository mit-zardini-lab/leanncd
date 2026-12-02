/-
Written by Claude Opus 5.5, effort default, 2026-11-29.
-/
import Mathlib.CategoryTheory.CopyDiscardCategory.Deterministic
import Mathlib.CategoryTheory.CopyDiscardCategory.Cartesian
import Mathlib.CategoryTheory.MarkovCategory.Basic
import para.algebra.OuterBroadcast
import para.algebra.EndogenousLinear

/-!
# The unified broadcast and the determinism theorem

The authors asked on 2026-11-29 whether the inner and the outer broadcast of
the paper could be replaced by one broadcast, which lifts every
chain, the parameters included. A weight is a state $w : 1 \to \Theta$, and its lift
$[w; n] : 1 \to [\Theta; n]$ holds $n$ copies of it. The lift of a state equals the state
followed by the $n$-fold copy exactly when the state is deterministic, which is the
naturality of the copy at the deterministic morphisms. The authors ruled the same day that the
inner and the outer broadcast stay definitions, and that this determinism theorem justifies
them: a deterministic chain glues to the same morphism inside or outside a broadcast, and a
random chain does not. The full broadcast of this file, which lifts every chain, is the
device that states the theorem.

* `copyN X n : X ⟶ [X; n]` is the `n`-fold copy of a copy-discard category.
  `copyN_natural` proves that it is natural at a deterministic morphism, and
  `copyN_unit` that the copy of the unit is the unit isomorphism of the lift.
  `copyN_eq_copyLift` identifies it with `copyLift` of a cartesian category.
* `liftState_eq_copy` proves that the lift of a deterministic state is the state followed by
  the copy, for every `n`. `liftState_two_iff` proves, in a Markov category, that the lift
  over two indices equals the state followed by the copy exactly when the state is
  deterministic, so a random state, such as a seed, does not collapse.
* `fullBroadcast` is the broadcast of the standard levels that lifts every chain, the inner
  broadcast of `para/algebra/BroadcastTaped.lean` applied to all three chains.
  `outerToFull` compares the outer broadcast with it on each family of chains, by the copy
  on the parameters chain. `isIso_outerToFull` proves that it is an isomorphism on a family
  whose parameters chain holds the unit. `outerToFull_natural_weight_grab` and
  `glue_outer_eq_full_weight_grab` conclude that a weight followed by its grab broadcasts
  to the same morphism either way, before and after the glue.
* `R_copy` proves that the reverse derivative of the copy is the sum of the two cotangents,
  the `fibreSum` of `para/algebra/EndogenousLinear.lean`, and `R_copyLift` that the reverse
  derivative of the `n`-fold copy is the sum `sumN` of the `n` cotangents.

The comparison `outerToFull` is proved natural at every generator of the grabbed standard
levels: the base morphisms (`outerToFull_natural_base`), the transfers from the parameters
(`outerToFull_natural_grab`), and the transfers between the seeds and the main chain
(`outerToFull_natural_inner`). Naturality at a product of expressions is not proved, so the
comparison is not given as a natural transformation of functors. That step would need the
copy of a product to be the product of the copies, interleaved by the structure isomorphism
of the lift. No concrete Markov category with a random state is defined in the library, so
the failure of the collapse for a seed is stated as the direction of `liftState_two_iff`
from the equation to determinism.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory ComonObj

universe v u

section CopyN

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [CopyDiscardCategory C]

/-- The `n`-fold copy $\Delta_n : X \to [X; n]$ of a copy-discard category. The copy into no
index is the deletion, and the copy into `n + 1` indices copies once and then copies the
first factor into `n`. It is the copy that the duplicated grabs of
the paper become, and the diagram library's `repeat_along` of
`para/registries/object_lift.py`. -/
def copyN (X : C) : ∀ n, X ⟶ (liftFunctor C n).obj X
  | 0 => ε[X]
  | n + 1 => Δ[X] ≫ copyN X n ▷ X

/-- The `n`-fold copy is natural at a deterministic morphism:
$f \mathbin{;} \Delta_n = \Delta_n \mathbin{;} [f; n]$. This is the naturality of the copy
at the deterministic morphisms, which plays the role the authors called Yoneda naturality. -/
theorem copyN_natural {X Y : C} (f : X ⟶ Y) [Deterministic f] :
    ∀ n, f ≫ copyN Y n = copyN X n ≫ lift n f
  | 0 => by
      change f ≫ ε[Y] = ε[X] ≫ 𝟙 _
      simp
  | n + 1 => by
      change f ≫ Δ[Y] ≫ copyN Y n ▷ Y = (Δ[X] ≫ copyN X n ▷ X) ≫ (lift n f ⊗ₘ f)
      rw [IsComonHom.hom_comul_assoc, Category.assoc, ← tensorHom_id, ← tensorHom_id,
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, copyN_natural f n]
      simp

/-- The copy of the unit into `n` indices is the unit isomorphism of the lift,
$1 \cong [1; n]$. -/
theorem copyN_unit : ∀ n, copyN (𝟙_ C) n = (liftUnitIso n).hom
  | 0 => by
      change ε[𝟙_ C] = 𝟙 _
      exact CopyDiscardCategory.discard_unit
  | n + 1 => by
      change Δ[𝟙_ C] ≫ copyN (𝟙_ C) n ▷ 𝟙_ C = _
      rw [CopyDiscardCategory.copy_unit, copyN_unit n]
      simp [liftUnitIso]

/-- The lift of a deterministic state is the state followed by the copy:
$[w; n] = w \mathbin{;} \Delta_n$ up to the unit isomorphism $1 \cong [1; n]$. A weight
$w : 1 \to \Theta$ broadcast over `n` indices is one weight copied `n` times. -/
theorem liftState_eq_copy {Θ : C} (w : 𝟙_ C ⟶ Θ) [Deterministic w] (n : Nat) :
    (liftUnitIso n).hom ≫ lift n w = w ≫ copyN Θ n := by
  rw [copyN_natural w n, copyN_unit]

end CopyN

section Cartesian

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

attribute [local instance] CartesianCopyDiscard.ofCartesianMonoidalCategory

/-- In a cartesian category the `n`-fold copy is `copyLift` of
`para/registries/ObjectLift.lean`, the copy that the outer broadcast places after the grab of
a parameter. -/
theorem copyN_eq_copyLift (X : C) : ∀ n, copyN X n = copyLift X n
  | 0 => CartesianMonoidalCategory.toUnit_unique _ _
  | n + 1 => by
      change Δ[X] ≫ copyN X n ▷ X = CartesianMonoidalCategory.lift (copyLift X n) (𝟙 X)
      rw [copyN_eq_copyLift X n]
      ext <;> simp

end Cartesian

section States

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [MarkovCategory C]

/-- In a Markov category a state $w : 1 \to \Theta$ is deterministic exactly when its lift
over two indices, $w \otimes w$ after $1 \cong 1 \otimes 1$, equals $w$ followed by the copy.
This is Fritz's characterisation of a deterministic morphism, read on states. A state that
samples, such as a seed, has two independent samples on the left and one sample copied on
the right, so the lift does not collapse to a copy. -/
theorem liftState_two_iff {Θ : C} (w : 𝟙_ C ⟶ Θ) :
    (λ_ (𝟙_ C)).inv ≫ (w ⊗ₘ w) = w ≫ Δ[Θ] ↔ Deterministic w := by
  constructor
  · intro h
    exact ⟨by rw [MarkovCategory.discard_natural], by rw [← h, CopyDiscardCategory.copy_unit]⟩
  · intro h
    rw [IsComonHom.hom_comul, CopyDiscardCategory.copy_unit]

/-- A state whose lift over two indices is not one copied sample is not deterministic, the
direction of `liftState_two_iff` that shows that randomness blocks the collapse. -/
theorem not_deterministic_of_lift_ne {Θ : C} (w : 𝟙_ C ⟶ Θ)
    (h : (λ_ (𝟙_ C)).inv ≫ (w ⊗ₘ w) ≠ w ≫ Δ[Θ]) : ¬ Deterministic w :=
  fun hw => h ((liftState_two_iff w).2 hw)

end States

section OnChainComponents

variable {I : Type*} [DecidableEq I] {C C' : I → Type*} [∀ i, Category (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, Category (C' i)] [∀ i, MonoidalCategory (C' i)]
  (G : ∀ i, C i ⥤ C' i) [∀ i, (G i).Monoidal]

/-- On the chain `s`, `onChainMapIso` is the image of the identification
$P_{[s = s]} = P$. -/
theorem onChainMapIso_hom_self (s : I) (P : C s) :
    (FreeTapedCategory.onChainMapIso G s P).hom s =
      (G s).map (eqToHom (onChain_self s P)) ≫ eqToHom (onChain_self s ((G s).obj P)).symm := by
  simp [FreeTapedCategory.onChainMapIso]

/-- On a chain `k` other than `s`, `onChainMapIso` removes the image of the unit through the
unit isomorphism of `G k`. -/
theorem onChainMapIso_hom_ne (s k : I) (P : C s) (h : k ≠ s) :
    (FreeTapedCategory.onChainMapIso G s P).hom k =
      (G k).map (eqToHom (onChain_of_ne P h)) ≫ Functor.OplaxMonoidal.η (G k) ≫
        eqToHom (onChain_of_ne ((G s).obj P) h).symm := by
  simp [FreeTapedCategory.onChainMapIso, h]

end OnChainComponents

section Full

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] [BraidedCategory M]
variable {Det : Type u} [Category.{v} Det] [CartesianMonoidalCategory Det] [BraidedCategory Det]
variable {ι : Det ⥤ M}

/-- The braiding of the chain of each standard level, which the lift of every chain needs
for its monoidal structure. -/
@[instance_reducible]
def levelBraided : ∀ l, BraidedCategory (levelChains M Det l)
  | .parameters => inferInstanceAs (BraidedCategory Det)
  | .seeds => inferInstanceAs (BraidedCategory M)
  | .main => inferInstanceAs (BraidedCategory Det)

attribute [local instance] levelBraided

variable {n : Nat} (hι : InclusionLiftCommutes ι n)

omit [BraidedCategory M] [BraidedCategory Det] in
include hι in
/-- The functor of each level commutes with the lift of that level, the parameters
included, when `ι` commutes with the lift. -/
theorem levelFunctor_liftFunctor : ∀ (l : Level) (P : levelChains M Det l),
    (levelFunctor ι l).obj ((liftFunctor (levelChains M Det l) n).obj P) =
      (liftFunctor M n).obj ((levelFunctor ι l).obj P)
  | .parameters, P => hι P
  | .seeds, _ => rfl
  | .main, P => hι P

omit [BraidedCategory M] [BraidedCategory Det] in
include hι in
/-- The lift of a transfer of the grabbed standard levels, with every chain lifted, is a
transfer of the grabbed standard levels. -/
theorem parameterGrabLink_liftAll (s t : Level) (P : levelChains M Det s)
    (Q : levelChains M Det t) (h : parameterGrabLink ι s t P Q) :
    parameterGrabLink ι s t ((liftFunctor (levelChains M Det s) n).obj P)
      ((liftFunctor (levelChains M Det t) n).obj Q) := by
  refine ⟨?_, h.2⟩
  change (levelFunctor ι s).obj _ = (levelFunctor ι t).obj _
  rw [levelFunctor_liftFunctor hι s, levelFunctor_liftFunctor hι t]
  exact congrArg _ h.1

/-- The full broadcast of the standard levels over an axis of size `n`, which lifts every
chain, the parameters included. It is the single broadcast the authors proposed on
2026-11-29. It is the inner broadcast of
`para/algebra/BroadcastTaped.lean` applied to all three chains: a weight
$w : 1 \to \Theta$ on the parameters chain becomes $[w; n] : [1; n] \to [\Theta; n]$, and the
grab of $\Theta$ becomes the transfer of $[\Theta; n]$ from the lifted parameters chain. -/
def fullBroadcast : GrabbedStandardLevels ι ⥤ GrabbedStandardLevels ι :=
  innerBroadcast n (parameterGrabLink_liftAll hι)

/-- The full broadcast lifts the object of every chain. -/
theorem fullBroadcast_obj (X : GrabbedStandardLevels ι) :
    (fullBroadcast hι).obj X =
      ⟨fun l => (liftFunctor (levelChains M Det l) n).obj (X.chains l)⟩ := rfl

/-- The full broadcast of a base morphism is the base morphism of the lifts on every
chain. -/
theorem fullBroadcast_map_base {X Y : ∀ l, levelChains M Det l} (f : X ⟶ Y) :
    (fullBroadcast hι).map
        (FreeTapedCategory.base.map f : (⟨X⟩ : GrabbedStandardLevels ι) ⟶ ⟨Y⟩) =
      FreeTapedCategory.base.map (X := fun l => (liftFunctor (levelChains M Det l) n).obj (X l))
        (Y := fun l => (liftFunctor (levelChains M Det l) n).obj (Y l))
        (fun l => lift n (f l)) := rfl

/-- The full broadcast of a transfer is the transfer of the lifted objects, so the grab
of a parameter becomes the transfer of $[P; n]$ from the lifted parameters chain. -/
theorem fullBroadcast_map_transfer (α : UID) (s t : Level) (P : levelChains M Det s)
    (Q : levelChains M Det t) (h : parameterGrabLink ι s t P Q) :
    (fullBroadcast hι).map (FreeTapedCategory.transfer α s t P Q h) =
      FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (fun l => liftFunctor (levelChains M Det l) n) s
            P).hom ≫
        FreeTapedCategory.transfer α s t ((liftFunctor (levelChains M Det s) n).obj P)
          ((liftFunctor (levelChains M Det t) n).obj Q) (parameterGrabLink_liftAll hι s t P Q h) ≫
        FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩)
          (FreeTapedCategory.onChainMapIso (fun l => liftFunctor (levelChains M Det l) n) t
            Q).inv := rfl

/-- The comparison of the outer and the full broadcast on a family of chains: the copy
$\Delta_n : P \to [P; n]$ on the parameters chain, and the identity on the seeds and the main
chain. -/
def outerToFullFamily (X : ∀ l, levelChains M Det l) :
    (fun l => (levelLift n l).obj (X l)) ⟶
      (fun l => (liftFunctor (levelChains M Det l) n).obj (X l)) := fun l =>
  match l with
  | .parameters => copyLift (Det := Det) (X .parameters) n
  | .seeds => 𝟙 _
  | .main => 𝟙 _

/-- The comparison of the outer and the full broadcast on an object of the grabbed
standard levels, the base morphism of `outerToFullFamily`. -/
def outerToFull (X : ∀ l, levelChains M Det l) :
    (outerBroadcast hι).obj (⟨X⟩ : GrabbedStandardLevels ι) ⟶ (fullBroadcast hι).obj ⟨X⟩ :=
  FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩) (outerToFullFamily X)

/-- The comparison is natural at every base morphism. On the parameters chain the equation
is $f \mathbin{;} \Delta_n = \Delta_n \mathbin{;} [f; n]$, the naturality of the copy
`copyLift_natural`, which holds because every morphism of the cartesian chain
$\mathbf{BS}^{\mathrm{det}}$ is deterministic. -/
theorem outerToFull_natural_base {X Y : ∀ l, levelChains M Det l} (f : X ⟶ Y) :
    (outerBroadcast hι).map
        (FreeTapedCategory.base.map f : (⟨X⟩ : GrabbedStandardLevels ι) ⟶ ⟨Y⟩) ≫
      outerToFull hι Y =
    outerToFull hι X ≫ (fullBroadcast hι).map
        (FreeTapedCategory.base.map f : (⟨X⟩ : GrabbedStandardLevels ι) ⟶ ⟨Y⟩) := by
  change FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩) (fun l => (levelLift n l).map (f l)) ≫
      FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩) (outerToFullFamily Y) =
    FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩) (outerToFullFamily X) ≫
      FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩) (fun l => lift n (f l))
  rw [← FreeDirectedTapedCategory.baseHom_comp, ← FreeDirectedTapedCategory.baseHom_comp]
  congr 1
  funext l
  cases l
  · exact copyLift_natural (Det := Det) (f Level.parameters) n
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

omit [BraidedCategory Det] in
/-- Two morphisms into the lift of the unit of a cartesian category are equal, since the
lift of the unit is terminal. -/
theorem unit_lift_hom_ext {Y Z : Det} (hY : Y = 𝟙_ Det) :
    ∀ {n : Nat} (f g : Z ⟶ (liftFunctor Det n).obj Y), f = g := by
  subst hY
  intro n
  induction n with
  | zero => intro f g; exact CartesianMonoidalCategory.toUnit_unique f g
  | succ n ih =>
      intro f g
      exact CartesianMonoidalCategory.hom_ext _ _ (ih _ _)
        (CartesianMonoidalCategory.toUnit_unique _ _)

omit [BraidedCategory Det] in
/-- The copy commutes with the identifications of objects that `onChainMapIso` and
`onChainHom` insert on the parameters chain. -/
theorem copyLift_eqToHom_square {A B T : Det} (e₁ : A = B) (e₂ : B = A) (e₃ : A = B)
    (e₄ e₅ : (liftFunctor Det n).obj B = T) :
    (eqToHom e₁ ≫ eqToHom e₂) ≫ eqToHom e₃ ≫ copyLift B n ≫ eqToHom e₄ =
      copyLift A n ≫ (liftFunctor Det n).map (eqToHom e₁) ≫ eqToHom e₅ := by
  subst e₁ e₄
  simp

omit [BraidedCategory M] [BraidedCategory Det] in
/-- Two composites of base morphisms around one morphism `t` of the grabbed standard levels
are equal when the base morphisms before `t` and after `t` compose to the same families. -/
theorem baseHom_transfer_square {X X' Y Y' Z Z' W : GrabbedStandardLevels ι}
    (a : X.chains ⟶ Y.chains) (b : Y.chains ⟶ Z.chains) (t : Z ⟶ Z')
    (c : Z'.chains ⟶ W.chains) (d : W.chains ⟶ Y'.chains) (e : X.chains ⟶ X'.chains)
    (f : X'.chains ⟶ Z.chains) (g : Z'.chains ⟶ Y'.chains) (hab : a ≫ b = e ≫ f)
    (hcd : c ≫ d = g) :
    (FreeTapedCategory.baseHom a ≫ FreeTapedCategory.baseHom b ≫ t ≫
        FreeTapedCategory.baseHom c) ≫ FreeTapedCategory.baseHom d =
      FreeTapedCategory.baseHom e ≫ FreeTapedCategory.baseHom f ≫ t ≫
        FreeTapedCategory.baseHom g := by
  have h1 : FreeTapedCategory.baseHom a ≫ FreeTapedCategory.baseHom b =
      FreeTapedCategory.baseHom e ≫ FreeTapedCategory.baseHom f := by
    rw [← FreeDirectedTapedCategory.baseHom_comp, hab, FreeDirectedTapedCategory.baseHom_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h1, ← hcd, FreeDirectedTapedCategory.baseHom_comp]

/-- The comparison is natural at a grab from the parameters chain, by the main chain or the
seeds. The outer broadcast copies `P` on the parameters chain and transfers $[P; n]$. The full
broadcast transfers $[P; n]$ from the lifted parameters chain, whose copy the comparison
supplies. -/
theorem outerToFull_natural_grab (α : UID) (t : Level) (P : levelChains M Det .parameters)
    (Q : levelChains M Det t) (h : parameterGrabLink ι .parameters t P Q) :
    (outerBroadcast hι).map (FreeTapedCategory.transfer α Level.parameters t P Q h) ≫
      outerToFull hι (onChain t Q) =
    outerToFull hι (onChain Level.parameters P) ≫
      (fullBroadcast hι).map (FreeTapedCategory.transfer α Level.parameters t P Q h) := by
  have ht : t ≠ .parameters := h.2
  rw [fullBroadcast_map_transfer]
  cases t
  · exact absurd rfl ht
  all_goals refine baseHom_transfer_square _ _ _ _ _ _ _ _ ?_ ?_
  all_goals try
    funext l
    cases l
    · refine unit_lift_hom_ext (Det := Det) ?_ _ _
      rfl
    · exact Category.comp_id _
    · exact Category.comp_id _
  all_goals
    funext l
    cases l
    · change (FreeTapedCategory.onChainMapIso (levelLift n) Level.parameters P).hom
            Level.parameters ≫ onChainHom Level.parameters (copyLift (Det := Det) P n)
              Level.parameters =
          copyLift (Det := Det) (onChain Level.parameters P Level.parameters) n ≫
            (FreeTapedCategory.onChainMapIso (fun l => liftFunctor (levelChains M Det l) n)
              Level.parameters P).hom Level.parameters
      rw [onChainMapIso_hom_self, onChainMapIso_hom_self]
      erw [onChainHom_self]
      change (eqToHom (onChain_self Level.parameters P) ≫ eqToHom _) ≫
          eqToHom _ ≫ copyLift (Det := Det) P n ≫ eqToHom _ =
        copyLift (Det := Det) (onChain Level.parameters P Level.parameters) n ≫
          (liftFunctor Det n).map (eqToHom (onChain_self Level.parameters P)) ≫
            eqToHom _
      exact copyLift_eqToHom_square (Det := Det) _ _ _ _ _
    · change (FreeTapedCategory.onChainMapIso (levelLift n) Level.parameters P).hom
            Level.seeds ≫ onChainHom Level.parameters (copyLift (Det := Det) P n) Level.seeds =
          𝟙 _ ≫ (FreeTapedCategory.onChainMapIso (fun l => liftFunctor (levelChains M Det l) n)
              Level.parameters P).hom Level.seeds
      rw [onChainMapIso_hom_ne _ _ _ _ (by decide), onChainMapIso_hom_ne _ _ _ _ (by decide)]
      erw [onChainHom_of_ne _ _ (by decide : Level.seeds ≠ Level.parameters)]
      dsimp only [levelLift]
      simp only [Category.id_comp, Category.assoc]
      erw [eqToHom_trans]
      rfl
    · change (FreeTapedCategory.onChainMapIso (levelLift n) Level.parameters P).hom
            Level.main ≫ onChainHom Level.parameters (copyLift (Det := Det) P n) Level.main =
          𝟙 _ ≫ (FreeTapedCategory.onChainMapIso (fun l => liftFunctor (levelChains M Det l) n)
              Level.parameters P).hom Level.main
      rw [onChainMapIso_hom_ne _ _ _ _ (by decide), onChainMapIso_hom_ne _ _ _ _ (by decide)]
      erw [onChainHom_of_ne _ _ (by decide : Level.main ≠ Level.parameters)]
      dsimp only [levelLift]
      simp only [Category.id_comp, Category.assoc]
      erw [eqToHom_trans]
      rfl

omit [BraidedCategory M] [BraidedCategory Det] in
/-- Two base morphisms whose families compose to the identity compose to the identity. -/
theorem baseHom_comp_eq_id {X Y : GrabbedStandardLevels ι} (a : X.chains ⟶ Y.chains)
    (b : Y.chains ⟶ X.chains) (h : a ≫ b = 𝟙 _) :
    FreeTapedCategory.baseHom a ≫ FreeTapedCategory.baseHom b = 𝟙 X := by
  rw [← FreeDirectedTapedCategory.baseHom_comp, h, FreeDirectedTapedCategory.id_eq_baseHom]

omit [BraidedCategory M] [BraidedCategory Det] in
/-- The square of `baseHom_transfer_square` with no base morphism between the first base
morphism and `t`. -/
theorem baseHom_transfer_square' {X X' Z Z' W Y' : GrabbedStandardLevels ι}
    (a : X.chains ⟶ Z.chains) (t : Z ⟶ Z') (c : Z'.chains ⟶ W.chains)
    (d : W.chains ⟶ Y'.chains) (e : X.chains ⟶ X'.chains) (f : X'.chains ⟶ Z.chains)
    (g : Z'.chains ⟶ Y'.chains) (hab : a = e ≫ f) (hcd : c ≫ d = g) :
    (FreeTapedCategory.baseHom a ≫ t ≫ FreeTapedCategory.baseHom c) ≫
        FreeTapedCategory.baseHom d =
      FreeTapedCategory.baseHom e ≫ FreeTapedCategory.baseHom f ≫ t ≫
        FreeTapedCategory.baseHom g := by
  rw [hab, ← hcd, FreeDirectedTapedCategory.baseHom_comp, FreeDirectedTapedCategory.baseHom_comp]
  simp only [Category.assoc]

omit [BraidedCategory Det] in
/-- Two morphisms into an object equal to the unit of a cartesian category are equal. -/
theorem unit_hom_ext {Y Z : Det} (hY : Y = 𝟙_ Det) (f g : Z ⟶ Y) : f = g := by
  subst hY
  exact CartesianMonoidalCategory.toUnit_unique f g

/-- The comparison is natural at a transfer between the seeds and the main chain. Both
broadcasts lift such a transfer as the inner broadcast does, and the comparison is the
identity of the unit on the parameters chain, up to the unit isomorphism of the lift. -/
theorem outerToFull_natural_inner (α : UID) (s t : Level) (hs : s ≠ .parameters)
    (P : levelChains M Det s) (Q : levelChains M Det t) (h : parameterGrabLink ι s t P Q) :
    (outerBroadcast hι).map (FreeTapedCategory.transfer α s t P Q h) ≫
      outerToFull hι (onChain t Q) =
    outerToFull hι (onChain s P) ≫
      (fullBroadcast hι).map (FreeTapedCategory.transfer α s t P Q h) := by
  have ht : t ≠ .parameters := h.2
  rw [fullBroadcast_map_transfer]
  cases s <;> cases t <;> try (first | exact absurd rfl hs | exact absurd rfl ht)
  all_goals
    refine baseHom_transfer_square' _ _ _ _ _ _ _ ?_ ?_
    · funext l
      cases l
      · refine unit_hom_ext (Det := Det) ?_ _ _
        rfl
      · exact (Category.id_comp _).symm
      · exact (Category.id_comp _).symm
    · funext l
      cases l
      · refine unit_lift_hom_ext (Det := Det) ?_ _ _
        rfl
      · exact Category.comp_id _
      · exact Category.comp_id _

/-- The inverse of `outerToFullFamily` on a family whose parameters chain holds the unit:
the deletion $[1; n] \to 1$ on the parameters chain and the identity elsewhere. -/
def fullToOuterFamily (X : ∀ l, levelChains M Det l) (hX : X .parameters = 𝟙_ Det) :
    (fun l => (liftFunctor (levelChains M Det l) n).obj (X l)) ⟶
      (fun l => (levelLift n l).obj (X l)) := fun l =>
  match l with
  | .parameters => CartesianMonoidalCategory.toUnit (C := Det)
      ((liftFunctor Det n).obj (X .parameters)) ≫ eqToHom hX.symm
  | .seeds => 𝟙 _
  | .main => 𝟙 _

/-- The comparison is an isomorphism on a family whose parameters chain holds the unit, such
as the domain and the codomain of a weight followed by its grab. On such a family the copy
$1 \to [1; n]$ is the unit isomorphism of the lift. -/
theorem isIso_outerToFull (X : ∀ l, levelChains M Det l) (hX : X .parameters = 𝟙_ Det) :
    IsIso (outerToFull hι X) := by
  refine ⟨FreeTapedCategory.baseHom (X := ⟨_⟩) (Y := ⟨_⟩) (fullToOuterFamily X hX),
    baseHom_comp_eq_id _ _ ?_, baseHom_comp_eq_id _ _ ?_⟩
  · funext l
    cases l
    · exact unit_hom_ext (Det := Det) hX _ _
    · exact Category.comp_id _
    · exact Category.comp_id _
  · funext l
    cases l
    · exact unit_lift_hom_ext (Det := Det) hX _ _
    · exact Category.comp_id _
    · exact Category.comp_id _

/-- A weight followed by its grab broadcasts to the same morphism under the outer and the
full broadcast, up to the comparison. The expression is
$w : 1 \to P$ on the parameters chain followed by the grab of `P` by the main chain. The
outer broadcast leaves `w` alone and copies `P`. The full broadcast lifts `w` to
$[w; n]$ and transfers $[P; n]$. The two agree because $w \mathbin{;} \Delta_n = [w; n]$,
which holds since every morphism of $\mathbf{BS}^{\mathrm{det}}$ is deterministic. -/
theorem outerToFull_natural_weight_grab (α : UID) (P : levelChains M Det .parameters)
    (Q : levelChains M Det .main) (h : parameterGrabLink ι .parameters .main P Q)
    (w : 𝟙_ (levelChains M Det .parameters) ⟶ P) :
    (outerBroadcast hι).map
        ((FreeTapedCategory.base.map (onChainHom (C := levelChains M Det) Level.parameters w) :
            (⟨onChain Level.parameters (𝟙_ _)⟩ : GrabbedStandardLevels ι) ⟶ ⟨_⟩) ≫
          FreeTapedCategory.transfer α Level.parameters Level.main P Q h) ≫
      outerToFull hι (onChain Level.main Q) =
    outerToFull hι (onChain Level.parameters (𝟙_ _)) ≫
      (fullBroadcast hι).map
        ((FreeTapedCategory.base.map (onChainHom (C := levelChains M Det) Level.parameters w) :
            (⟨onChain Level.parameters (𝟙_ _)⟩ : GrabbedStandardLevels ι) ⟶ ⟨_⟩) ≫
          FreeTapedCategory.transfer α Level.parameters Level.main P Q h) := by
  erw [Functor.map_comp, Functor.map_comp, Category.assoc, outerToFull_natural_grab,
    ← Category.assoc, outerToFull_natural_base, Category.assoc]
  rfl

/-- The glue of a weight followed by its grab is the same under the outer and the full
broadcast, between the glues of the comparisons, which are isomorphisms by
`isIso_outerToFull`. With every chain lifted, the weight is lifted to $[w; n]$, and the glue
identifies it with one weight copied `n` times, the copy of `glue_outerBroadcast_grab`. -/
theorem glue_outer_eq_full_weight_grab [ι.Monoidal] (α : UID)
    (P : levelChains M Det .parameters) (Q : levelChains M Det .main)
    (h : parameterGrabLink ι .parameters .main P Q)
    (w : 𝟙_ (levelChains M Det .parameters) ⟶ P) :
    (glueGrabbed ι).map ((outerBroadcast hι).map
        ((FreeTapedCategory.base.map (onChainHom (C := levelChains M Det) Level.parameters w) :
            (⟨onChain Level.parameters (𝟙_ _)⟩ : GrabbedStandardLevels ι) ⟶ ⟨_⟩) ≫
          FreeTapedCategory.transfer α Level.parameters Level.main P Q h)) ≫
      (glueGrabbed ι).map (outerToFull hι (onChain Level.main Q)) =
    (glueGrabbed ι).map (outerToFull hι (onChain Level.parameters (𝟙_ _))) ≫
      (glueGrabbed ι).map ((fullBroadcast hι).map
        ((FreeTapedCategory.base.map (onChainHom (C := levelChains M Det) Level.parameters w) :
            (⟨onChain Level.parameters (𝟙_ _)⟩ : GrabbedStandardLevels ι) ⟶ ⟨_⟩) ≫
          FreeTapedCategory.transfer α Level.parameters Level.main P Q h)) := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (outerToFull_natural_weight_grab hι α P Q h w)

end Full

section Backprop

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [ReverseDerivativeCategory C]

open CartesianMonoidalCategory ReverseDerivative

/-- The reverse derivative of the copy $\Delta = \langle 1, 1 \rangle$ is the sum of the
two cotangents, $R[\Delta](x, (a, b)) = a + b$, by RD.4 and RD.3. It is `fibreSum` of
`para/algebra/EndogenousLinear.lean`, the merge of the reverse chain. Under backpropagation
the copy of a weight across a broadcast becomes the accumulation of its gradients. -/
theorem R_copy (X : C) :
    R (CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X)) =
      snd X (X ⊗ X) ≫ fst X X + snd X (X ⊗ X) ≫ snd X X := by
  rw [ReverseDerivativeCategory.R_lift, R_id]
  simp

/-- The reverse derivative of the copy is `fibreSum X X`. -/
theorem R_copy_eq_fibreSum (X : C) :
    R (CartesianMonoidalCategory.lift (𝟙 X) (𝟙 X)) = fibreSum X X := by
  rw [R_copy, fibreSum, LeftAdditive.comp_add]

/-- The sum $[X; n] \to X$ of the `n` factors of the lift. The sum of no factor is zero, and
the sum of `n + 1` factors adds the last factor to the sum of the first `n`. It is the
merge of the reverse chain over an axis of size `n`, the reduction over the lifted axis that
the diagram library performs when a gradient flows back into an outer slot. -/
def sumN (X : C) : ∀ n, (liftFunctor C n).obj X ⟶ X
  | 0 => 0
  | n + 1 => fst _ X ≫ sumN X n + snd _ X

/-- The reverse derivative of the `n`-fold copy is the sum of the `n` cotangents,
$R[\Delta_n](x, (a_1, \dots, a_n)) = a_1 + \dots + a_n$. The gradient of a weight that
the full broadcast copies to `n` indices is the sum of the `n` gradients at the indices.
`para/algebra/OuterBroadcast.lean` excludes the transfers into the parameters chain because
a Markov category has no sum. The sum lives on the reverse chain, as this theorem shows. -/
theorem R_copyLift (X : C) : ∀ n, R (copyLift X n) = snd X _ ≫ sumN X n
  | 0 => by
      change R (toUnit X) = snd X _ ≫ 0
      rw [ReverseDerivativeCategory.R_toUnit, LeftAdditive.comp_zero]
  | n + 1 => by
      change R (CartesianMonoidalCategory.lift (copyLift X n) (𝟙 X)) =
        snd X _ ≫ (fst _ X ≫ sumN X n + snd _ X)
      rw [ReverseDerivativeCategory.R_lift, R_id, R_copyLift X n, LeftAdditive.comp_add]
      simp

end Backprop

end LeanNCD
