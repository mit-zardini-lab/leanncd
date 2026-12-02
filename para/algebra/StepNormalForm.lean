/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import para.processing.Schedule

/-!
# The step normal form of taped expressions

`Schedule.lean` reads an expression as a sequence of steps, each a base morphism or one
transfer. This module proves that every morphism of the free constructions has such a
reading, so that the scheduling results apply to the categories themselves.

A whiskered transfer, `Whiskered`, is one transfer with objects placed beside it by
whiskering. A step, `Step`, is a base morphism or one whiskered transfer, and `Steps` is a
sequence of steps. `FreeDirectedTapedCategory.exists_steps` proves that every morphism of
`FreeDirectedTapedCategory C Transfer` is the composite of a sequence of steps. A product
$f \otimes g$ is read as $(f \triangleright X') ; (Y \triangleleft g)$, and whiskering a
step gives a step. `Whiskered.normalize` shows that every whiskered transfer is
$A \triangleleft \tau \triangleright B$ between two base isomorphisms.
`FreeTapedCategory.exists_steps` states the same normal form for the taped category, which
is the case of `FreeDirectedTapedCategory` whose transfers have the type
`onChain s P ⟶ onChain t Q`.

`MultidirectionalTaped.stepTransfers` reads the transfers of a sequence of steps, each at
its position in the sequence, as a list of `StepTransfer`. These transfers go down the
preorder, one to a step, since the condition `link` of a transfer holds $s \neq t$ and
$s \preceq t$. `MultidirectionalTaped.exists_schedulable_steps` concludes that, under the
side condition `Ordered` of the paper, every morphism of the multidirectional heterogeneous
taped category is a composite of steps whose transfers have a schedule.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory

universe z w v u

namespace FreeDirectedTapedCategory

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]
variable {Transfer : (∀ i, C i) → (∀ i, C i) → Type z}

/-- A whiskered transfer: one transfer with identities placed beside it by whiskering. -/
inductive Whiskered : FreeDirectedTapedCategory C Transfer →
    FreeDirectedTapedCategory C Transfer → Type (max w u z)
  | transfer {P Q : ∀ i, C i} (τ : Transfer P Q) : Whiskered ⟨P⟩ ⟨Q⟩
  | whiskerLeft (Z : FreeDirectedTapedCategory C Transfer) {X Y} (w : Whiskered X Y) :
      Whiskered (Z ⊗ X) (Z ⊗ Y)
  | whiskerRight {X Y} (w : Whiskered X Y) (Z : FreeDirectedTapedCategory C Transfer) :
      Whiskered (X ⊗ Z) (Y ⊗ Z)

namespace Whiskered

/-- The morphism of a whiskered transfer. -/
def hom : ∀ {X Y : FreeDirectedTapedCategory C Transfer}, Whiskered X Y → (X ⟶ Y)
  | _, _, .transfer τ => FreeDirectedTapedCategory.transfer τ
  | _, _, .whiskerLeft Z w => Z ◁ w.hom
  | _, _, .whiskerRight w Z => w.hom ▷ Z

/-- The transfer held by a whiskered transfer. -/
def held : ∀ {X Y : FreeDirectedTapedCategory C Transfer}, Whiskered X Y →
    Σ P Q : ∀ i, C i, Transfer P Q
  | _, _, .transfer τ => ⟨_, _, τ⟩
  | _, _, .whiskerLeft _ w => w.held
  | _, _, .whiskerRight w _ => w.held

end Whiskered

/-- A step of an expression: a base morphism, or one whiskered transfer. -/
inductive Step : FreeDirectedTapedCategory C Transfer →
    FreeDirectedTapedCategory C Transfer → Type (max w u v z)
  | base {X Y : FreeDirectedTapedCategory C Transfer} (f : X.chains ⟶ Y.chains) : Step X Y
  | transfer {X Y : FreeDirectedTapedCategory C Transfer} (w : Whiskered X Y) : Step X Y

namespace Step

/-- The morphism of a step. -/
def hom {X Y : FreeDirectedTapedCategory C Transfer} : Step X Y → (X ⟶ Y)
  | .base f => baseHom f
  | .transfer w => w.hom

/-- A step whiskered on the right by an object. -/
def whiskerRight {X Y : FreeDirectedTapedCategory C Transfer} :
    Step X Y → (Z : FreeDirectedTapedCategory C Transfer) → Step (X ⊗ Z) (Y ⊗ Z)
  | .base f, Z => .base (f ▷ Z.chains)
  | .transfer w, Z => .transfer (w.whiskerRight Z)

/-- A step whiskered on the left by an object. -/
def whiskerLeft (Z : FreeDirectedTapedCategory C Transfer)
    {X Y : FreeDirectedTapedCategory C Transfer} : Step X Y → Step (Z ⊗ X) (Z ⊗ Y)
  | .base f => .base (Z.chains ◁ f)
  | .transfer w => .transfer (w.whiskerLeft Z)

theorem hom_whiskerRight {X Y : FreeDirectedTapedCategory C Transfer} (s : Step X Y)
    (Z : FreeDirectedTapedCategory C Transfer) : (s.whiskerRight Z).hom = s.hom ▷ Z := by
  cases s with
  | base f => exact baseHom_whiskerRight f Z
  | transfer w => rfl

theorem hom_whiskerLeft (Z : FreeDirectedTapedCategory C Transfer)
    {X Y : FreeDirectedTapedCategory C Transfer} (s : Step X Y) :
    (s.whiskerLeft Z).hom = Z ◁ s.hom := by
  cases s with
  | base f => exact baseHom_whiskerLeft Z f
  | transfer w => rfl

end Step

/-- A sequence of steps from `X` to `Y`. -/
inductive Steps : FreeDirectedTapedCategory C Transfer →
    FreeDirectedTapedCategory C Transfer → Type (max w u v z)
  | nil (X : FreeDirectedTapedCategory C Transfer) : Steps X X
  | cons {X Y Z : FreeDirectedTapedCategory C Transfer} (s : Step X Y) (ss : Steps Y Z) :
      Steps X Z

namespace Steps

/-- The composite of a sequence of steps. -/
def hom : ∀ {X Y : FreeDirectedTapedCategory C Transfer}, Steps X Y → (X ⟶ Y)
  | X, _, .nil _ => 𝟙 X
  | _, _, .cons s ss => s.hom ≫ ss.hom

/-- The sequence of one step. -/
def single {X Y : FreeDirectedTapedCategory C Transfer} (s : Step X Y) : Steps X Y :=
  .cons s (.nil Y)

/-- The concatenation of two sequences of steps. -/
def append : ∀ {X Y Z : FreeDirectedTapedCategory C Transfer}, Steps X Y → Steps Y Z →
    Steps X Z
  | _, _, _, .nil _, tt => tt
  | _, _, _, .cons s ss, tt => .cons s (ss.append tt)

/-- A sequence of steps whiskered on the right by an object. -/
def whiskerRight : ∀ {X Y : FreeDirectedTapedCategory C Transfer}, Steps X Y →
    (Z : FreeDirectedTapedCategory C Transfer) → Steps (X ⊗ Z) (Y ⊗ Z)
  | _, _, .nil X, Z => .nil (X ⊗ Z)
  | _, _, .cons s ss, Z => .cons (s.whiskerRight Z) (ss.whiskerRight Z)

/-- A sequence of steps whiskered on the left by an object. -/
def whiskerLeft (Z : FreeDirectedTapedCategory C Transfer) :
    ∀ {X Y : FreeDirectedTapedCategory C Transfer}, Steps X Y → Steps (Z ⊗ X) (Z ⊗ Y)
  | _, _, .nil X => .nil (Z ⊗ X)
  | _, _, .cons s ss => .cons (s.whiskerLeft Z) (ss.whiskerLeft Z)

theorem hom_single {X Y : FreeDirectedTapedCategory C Transfer} (s : Step X Y) :
    (single s).hom = s.hom :=
  Category.comp_id _

theorem hom_append {X Y Z : FreeDirectedTapedCategory C Transfer} (ss : Steps X Y)
    (tt : Steps Y Z) : (ss.append tt).hom = ss.hom ≫ tt.hom := by
  induction ss with
  | nil => exact (Category.id_comp _).symm
  | cons s ss ih => simp only [append, hom, ih, Category.assoc]

theorem hom_whiskerRight {X Y : FreeDirectedTapedCategory C Transfer} (ss : Steps X Y)
    (Z : FreeDirectedTapedCategory C Transfer) : (ss.whiskerRight Z).hom = ss.hom ▷ Z := by
  induction ss with
  | nil X => exact (id_whiskerRight X Z).symm
  | cons s ss ih => simp only [whiskerRight, hom, ih, Step.hom_whiskerRight, comp_whiskerRight]

theorem hom_whiskerLeft (Z : FreeDirectedTapedCategory C Transfer)
    {X Y : FreeDirectedTapedCategory C Transfer} (ss : Steps X Y) :
    (ss.whiskerLeft Z).hom = Z ◁ ss.hom := by
  induction ss with
  | nil X => exact (MonoidalCategory.whiskerLeft_id Z X).symm
  | cons s ss ih => simp only [whiskerLeft, hom, ih, Step.hom_whiskerLeft, whiskerLeft_comp]

/-- The sequence of steps of the product of two sequences, the first sequence beside the
domain of the second, then the second beside the codomain of the first. -/
def tensor {X Y X' Y' : FreeDirectedTapedCategory C Transfer} (ss : Steps X Y)
    (tt : Steps X' Y') : Steps (X ⊗ X') (Y ⊗ Y') :=
  (ss.whiskerRight X').append (tt.whiskerLeft Y)

theorem hom_tensor {X Y X' Y' : FreeDirectedTapedCategory C Transfer} (ss : Steps X Y)
    (tt : Steps X' Y') : (ss.tensor tt).hom = ss.hom ⊗ₘ tt.hom := by
  rw [tensor, hom_append, hom_whiskerRight, hom_whiskerLeft, tensorHom_def]

/-- The sequence of steps of an expression. -/
def ofExpression : ∀ {X Y : FreeDirectedTapedCategory C Transfer}, Expression X Y → Steps X Y
  | _, _, .base f => single (.base f)
  | _, _, .transfer τ => single (.transfer (.transfer τ))
  | _, _, .comp f g => (ofExpression f).append (ofExpression g)
  | _, _, .tensor f g => (ofExpression f).tensor (ofExpression g)

theorem hom_ofExpression {X Y : FreeDirectedTapedCategory C Transfer} (f : Expression X Y) :
    (ofExpression f).hom = homOf f := by
  induction f with
  | base f => exact hom_single _
  | transfer τ => exact hom_single _
  | comp f g ihf ihg => rw [ofExpression, hom_append, ihf, ihg]; rfl
  | tensor f g ihf ihg => rw [ofExpression, hom_tensor, ihf, ihg]; rfl

end Steps

/-- The normal form: every morphism of the free construction is a composite of steps, each
a base morphism or one whiskered transfer. -/
theorem exists_steps {X Y : FreeDirectedTapedCategory C Transfer} (f : X ⟶ Y) :
    ∃ ss : Steps X Y, ss.hom = f :=
  Quotient.inductionOn f fun e => ⟨Steps.ofExpression e, Steps.hom_ofExpression e⟩

section Coherence

variable {M : Type*} [Category M] [MonoidalCategory M]

/-- A morphism equals its whiskering by the unit on both sides, between unitors. -/
theorem eq_unitors_whisker {P Q : M} (f : P ⟶ Q) :
    f = ((λ_ P).inv ≫ (ρ_ _).inv) ≫ ((𝟙_ M ◁ f) ▷ 𝟙_ M) ≫ ((ρ_ _).hom ≫ (λ_ Q).hom) := by
  monoidal

/-- Whiskering $A \triangleleft f \triangleright B$ on the left by `Z` is
$(Z \otimes A) \triangleleft f \triangleright B$ between associators. -/
theorem whiskerLeft_whiskered {P Q : M} (A B Z : M) (f : P ⟶ Q) :
    Z ◁ ((A ◁ f) ▷ B) = ((α_ Z (A ⊗ P) B).inv ≫ (α_ Z A P).inv ▷ B) ≫
      (((Z ⊗ A) ◁ f) ▷ B) ≫ ((α_ Z A Q).hom ▷ B ≫ (α_ Z (A ⊗ Q) B).hom) := by
  monoidal

/-- Whiskering $A \triangleleft f \triangleright B$ on the right by `Z` is
$A \triangleleft f \triangleright (B \otimes Z)$ between associators. -/
theorem whiskerRight_whiskered {P Q : M} (A B Z : M) (f : P ⟶ Q) :
    ((A ◁ f) ▷ B) ▷ Z =
      (α_ (A ⊗ P) B Z).hom ≫ ((A ◁ f) ▷ (B ⊗ Z)) ≫ (α_ (A ⊗ Q) B Z).inv := by
  monoidal

end Coherence

/-- Every whiskered transfer is the transfer it holds whiskered by one object on each side,
`A ◁ τ ▷ B`, between two base isomorphisms. -/
theorem Whiskered.normalize {X Y : FreeDirectedTapedCategory C Transfer}
    (w : Whiskered X Y) :
    ∃ (A B P Q : ∀ i, C i) (τ : Transfer P Q) (e₁ : X.chains ≅ (A ⊗ P) ⊗ B)
      (e₂ : (A ⊗ Q) ⊗ B ≅ Y.chains),
      w.held = ⟨P, Q, τ⟩ ∧
      w.hom = baseHom (Y := (⟨A⟩ ⊗ ⟨P⟩) ⊗ ⟨B⟩) e₁.hom ≫
        ((⟨A⟩ : FreeDirectedTapedCategory C Transfer) ◁
          FreeDirectedTapedCategory.transfer τ) ▷ ⟨B⟩ ≫
        baseHom (X := (⟨A⟩ ⊗ ⟨Q⟩) ⊗ ⟨B⟩) e₂.hom := by
  induction w with
  | @transfer P Q τ =>
    refine ⟨𝟙_ _, 𝟙_ _, P, Q, τ, (λ_ P).symm ≪≫ (ρ_ _).symm, (ρ_ _) ≪≫ (λ_ Q), rfl, ?_⟩
    simp only [Iso.trans_hom, Iso.symm_hom, baseHom_comp]
    exact eq_unitors_whisker (FreeDirectedTapedCategory.transfer τ)
  | whiskerLeft Z w ih =>
    obtain ⟨A, B, P, Q, τ, e₁, e₂, hheld, hhom⟩ := ih
    refine ⟨Z.chains ⊗ A, B, P, Q, τ,
      whiskerLeftIso Z.chains e₁ ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (α_ _ _ _).symm B,
      whiskerRightIso (α_ _ _ _) B ≪≫ (α_ _ _ _) ≪≫ whiskerLeftIso Z.chains e₂, hheld, ?_⟩
    simp only [Whiskered.hom, hhom, MonoidalCategory.whiskerLeft_comp,
      whiskerLeft_whiskered, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, baseHom_comp, Category.assoc]
    rw [← baseHom_whiskerLeft, ← baseHom_whiskerLeft]
    refine congrArg _ (congrArg _ (congrArg₂ _ ?_ (congrArg _ (congrArg₂ _ ?_ rfl))))
    all_goals exact (baseHom_whiskerRight _ _).symm
  | whiskerRight w Z ih =>
    obtain ⟨A, B, P, Q, τ, e₁, e₂, hheld, hhom⟩ := ih
    refine ⟨A, B ⊗ Z.chains, P, Q, τ, whiskerRightIso e₁ Z.chains ≪≫ (α_ _ _ _),
      (α_ _ _ _).symm ≪≫ whiskerRightIso e₂ Z.chains, hheld, ?_⟩
    simp only [Whiskered.hom, hhom, MonoidalCategory.comp_whiskerRight,
      whiskerRight_whiskered, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      baseHom_comp, Category.assoc]
    rw [← baseHom_whiskerRight, ← baseHom_whiskerRight]
    rfl

end FreeDirectedTapedCategory

namespace FreeTapedCategory

export FreeDirectedTapedCategory (Whiskered Step Steps)

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {link : ∀ s t : I, C s → C t → Prop}

/-- The normal form of the taped category of the paper (the paper,
Definition "Taped Category"): every morphism is a composite of steps, each a base morphism
or one whiskered transfer. It is `FreeDirectedTapedCategory.exists_steps` for the transfers
`TapedTransfer link`. -/
theorem exists_steps {X Y : FreeTapedCategory C link} (f : X ⟶ Y) :
    ∃ ss : Steps X Y, ss.hom = f :=
  FreeDirectedTapedCategory.exists_steps f

end FreeTapedCategory

namespace MultidirectionalTaped

open FreeDirectedTapedCategory

universe v' u'

variable {I : Type w} [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
variable (S : MultidirectionalData I C D)

/-- The transfer of `Schedule.lean` read off a transfer of the multidirectional
heterogeneous taped category placed at the step `k`: it drops on the chain `s` and grabs
on the chain `t`. -/
def stepTransfer (k : ℕ) : ∀ {X Y : ∀ i, S.Chain i}, S.Transfer X Y → StepTransfer I
  | _, _, .mk _ s t _ _ h => ⟨k, s, t, h.1⟩

theorem stepTransfer_step (k : ℕ) {X Y : ∀ i, S.Chain i} (τ : S.Transfer X Y) :
    (stepTransfer S k τ).step = k := by
  cases τ; rfl

theorem stepTransfer_precedes (k : ℕ) {X Y : ∀ i, S.Chain i} (τ : S.Transfer X Y) :
    S.Precedes (stepTransfer S k τ).source (stepTransfer S k τ).target := by
  cases τ with
  | mk _ _ _ _ _ h => exact h.2.1

/-- The transfers of a sequence of steps whose first step is the step `k`, each placed at
its position in the sequence. A base step holds no transfer. -/
def stepTransfers : ∀ {X Y : MultidirectionalTaped S}, ℕ → Steps X Y → List (StepTransfer I)
  | _, _, _, .nil _ => []
  | _, _, k, .cons (.base _) ss => stepTransfers (k + 1) ss
  | _, _, k, .cons (.transfer w) ss => stepTransfer S k w.held.2.2 :: stepTransfers (k + 1) ss

theorem le_step_of_mem_stepTransfers {X Y : MultidirectionalTaped S} (k : ℕ)
    (ss : Steps X Y) : ∀ x ∈ stepTransfers S k ss, k ≤ x.step := by
  induction ss generalizing k with
  | nil => simp [stepTransfers]
  | cons s ss ih =>
    cases s with
    | base f => exact fun x hx => Nat.le_of_succ_le (ih (k + 1) x hx)
    | transfer w =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (stepTransfer_step S k _).ge
      · exact Nat.le_of_succ_le (ih (k + 1) x hx)

theorem stepsUnique_stepTransfers {X Y : MultidirectionalTaped S} (k : ℕ) (ss : Steps X Y) :
    StepsUnique (stepTransfers S k ss) := by
  induction ss generalizing k with
  | nil => simp [StepsUnique, stepTransfers]
  | cons s ss ih =>
    cases s with
    | base f => exact ih (k + 1)
    | transfer w =>
      have hk := stepTransfer_step S k w.held.2.2
      have hlt := le_step_of_mem_stepTransfers S (k + 1) ss
      intro a ha b hb e
      rcases List.mem_cons.1 ha with rfl | ha <;> rcases List.mem_cons.1 hb with rfl | hb
      · rfl
      · have := hlt b hb; omega
      · have := hlt a ha; omega
      · exact ih (k + 1) a ha b hb e

/-- The transfers of every sequence of steps go down the preorder, one to a step. -/
theorem allowed_stepTransfers {X Y : MultidirectionalTaped S} (k : ℕ) (ss : Steps X Y) :
    @Allowed I S.order (stepTransfers S k ss) := by
  refine ⟨stepsUnique_stepTransfers S k ss, ?_⟩
  induction ss generalizing k with
  | nil => simp [stepTransfers]
  | cons s ss ih =>
    cases s with
    | base f => exact ih (k + 1)
    | transfer w =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact stepTransfer_precedes S k _
      · exact ih (k + 1) x hx

/-- The scheduling results apply to the multidirectional heterogeneous taped category.
When the preorder satisfies the side condition `Ordered` of the paper, every morphism is a
composite of steps, each a base morphism or one whiskered transfer, and the transfers of
those steps, placed at their positions, have a schedule in the sense of `Schedule.lean`. -/
theorem exists_schedulable_steps (hS : S.Ordered) {X Y : MultidirectionalTaped S}
    (f : X ⟶ Y) :
    ∃ ss : Steps X Y, ss.hom = f ∧ @Allowed I S.order (stepTransfers S 0 ss) ∧
      Schedulable S.direction (stepTransfers S 0 ss) := by
  obtain ⟨ss, hss⟩ := exists_steps f
  exact ⟨ss, hss, allowed_stepTransfers S 0 ss,
    @schedulable_of_allowed I S.order S.direction
      ((S.ordered_iff_phasesShareDirection).1 hS) _ (allowed_stepTransfers S 0 ss)⟩

/-- Every sequence of steps of a morphism has a schedule, whichever sequence is taken. -/
theorem schedulable_stepTransfers (hS : S.Ordered) {X Y : MultidirectionalTaped S}
    (k : ℕ) (ss : Steps X Y) : Schedulable S.direction (stepTransfers S k ss) :=
  @schedulable_of_allowed I S.order S.direction ((S.ordered_iff_phasesShareDirection).1 hS)
    _ (allowed_stepTransfers S k ss)

end MultidirectionalTaped

end LeanNCD
