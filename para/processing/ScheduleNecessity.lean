/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Algebra.Group.Nat.Defs
import para.algebra.StepNormalForm

/-!
# The necessity of the scheduling rule, stated for morphisms

`para/processing/Schedule.lean` proves its necessity results on lists of step transfers.
A list is not an invariant of a morphism. The interchange law slides two transfers on
independent wires past each other, so one morphism has sequences of steps whose transfers
come in different orders. A list without a schedule may therefore belong to a morphism that
has another sequence of steps with a schedule.

This module proves the necessity of the rule for the morphisms of one family of
multidirectional heterogeneous taped categories. In `discreteData I d` every chain and the
target category hold `Wires = Discrete (Multiplicative ℕ)`, the discrete monoidal category
of the natural numbers under addition, written multiplicatively. Every functor is the
identity, and the preorder on `I` and the directions `d` are arbitrary. The two theorems on
morphisms are proved for this data only. The module does not state that every
multidirectional heterogeneous taped category with two equivalent chains of opposite
directions has a morphism without a schedule.

`exists_hom_forall_steps_not_schedulable` proves that when a covariant chain `f` and a
contravariant chain `r` are equivalent in the preorder, the composite `loop` of a transfer
from `r` to `f` and a transfer from `f` to `r` of the same object has no sequence of steps
with a schedule. `forall_hom_schedulable_iff` concludes that every morphism of
`discreteData I d` has a sequence of steps with a schedule exactly when the phases share
their directions. The implication from the rule to a schedule holds for every
multidirectional heterogeneous taped category, by
`MultidirectionalTaped.exists_schedulable_steps` of `para/algebra/StepNormalForm.lean`.

The proof uses two invariants of morphisms. The first is a weight,
`FreeDirectedTapedCategory.weight`, which sums a value over the transfers of an expression.
Every relation of the free construction preserves it. The weight shows that every sequence
of steps of `loop` has one transfer from `r` to `f` and one transfer from `f` to `r`, and
that it drops a nonzero object from `f`. The second invariant is the size of the object on
the chain `f`, which a base morphism keeps, a drop from `f` lowers, and a grab onto `f`
raises. The domain of `loop` holds nothing on `f`, so the drop from `f` must come after a
grab onto `f`. The transfers then come in the order whose requirements form a cycle.
-/

namespace LeanNCD

open CategoryTheory MonoidalCategory CovariantOrContravariant Relation

universe z w v u

section Crossing

variable {I : Type w}

/-- A transfer from the contravariant chain `r` to the covariant chain `f`, followed at a
later step by a transfer from `f` to `r`, leaves the requirements of `Before` with the
cycle $(f, j) \to (r, j) \to (r, i) \to (f, i) \to (f, j)$, where `i` is the step of the
first transfer and `j` the step of the second. -/
theorem not_schedulable_of_crossing {d : I → CovariantOrContravariant}
    {ts : List (StepTransfer I)} {f r : I} (hf : d f = covariant) (hr : d r = contravariant)
    {x y : StepTransfer I} (hx : x ∈ ts) (hy : y ∈ ts) (hxs : x.source = f)
    (hxt : x.target = r) (hys : y.source = r) (hyt : y.target = f) (hlt : y.step < x.step) :
    ¬ Schedulable d ts := by
  intro h
  have e1 : Before d ts (f, x.step) (r, x.step) := hxs ▸ hxt ▸ Before.transfer x hx
  have e2 : Before d ts (r, x.step) (r, y.step) :=
    Before.chain r _ _ (by simp [ChainBefore, hr, hlt])
  have e3 : Before d ts (r, y.step) (f, y.step) := hys ▸ hyt ▸ Before.transfer y hy
  have e4 : Before d ts (f, y.step) (f, x.step) :=
    Before.chain f _ _ (by simp [ChainBefore, hf, hlt])
  exact h.acyclic (f, x.step)
    (TransGen.head e1 (TransGen.head e2 (TransGen.head e3 (TransGen.single e4))))

end Crossing

namespace FreeDirectedTapedCategory

variable {I : Type w} {C : I → Type u} [∀ i, Category.{v} (C i)] [∀ i, MonoidalCategory (C i)]
variable {Transfer : (∀ i, C i) → (∀ i, C i) → Type z}
variable {M : Type*} [AddCommMonoid M] (wt : ∀ {X Y : ∀ i, C i}, Transfer X Y → M)

/-- The weight of an expression: the sum of the weights `wt` of its transfers. A base
morphism weighs nothing. -/
def weightExpression : ∀ {X Y : FreeDirectedTapedCategory C Transfer}, Expression X Y → M
  | _, _, .base _ => 0
  | _, _, .transfer τ => wt τ
  | _, _, .comp f g => weightExpression f + weightExpression g
  | _, _, .tensor f g => weightExpression f + weightExpression g

/-- Related expressions have the same weight. -/
theorem weightExpression_sound {X Y : FreeDirectedTapedCategory C Transfer}
    {f g : Expression X Y} (hfg : HomEquiv f g) :
    weightExpression wt f = weightExpression wt g := by
  induction hfg with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp _ _ ih₁ ih₂ => simp only [weightExpression, ih₁, ih₂]
  | tensor _ _ ih₁ ih₂ => simp only [weightExpression, ih₁, ih₂]
  | assoc => simp only [weightExpression, add_assoc]
  | tensor_comp f₁ g₁ f₂ g₂ =>
    simp only [weightExpression]
    rw [add_assoc, add_assoc, ← add_assoc (weightExpression wt g₁),
      add_comm (weightExpression wt g₁) (weightExpression wt f₂), add_assoc]
  | id_comp => simp [weightExpression]
  | comp_id => simp [weightExpression]
  | base_comp => simp [weightExpression]
  | base_tensor => simp [weightExpression]
  | associator_naturality => simp only [weightExpression, add_zero, zero_add, add_assoc]
  | leftUnitor_naturality => simp [weightExpression]
  | rightUnitor_naturality => simp [weightExpression]

/-- The weight of a morphism, well defined because every relation of the free construction
keeps the transfers of an expression. -/
def weight {X Y : FreeDirectedTapedCategory C Transfer} : (X ⟶ Y) → M :=
  Quotient.lift (weightExpression wt) (fun _ _ h => weightExpression_sound wt h)

/-- The weight of a composite is the sum of the weights. -/
theorem weight_comp {X Y Z : FreeDirectedTapedCategory C Transfer} (f : X ⟶ Y) (g : Y ⟶ Z) :
    weight wt (f ≫ g) = weight wt f + weight wt g := by
  induction f using Quotient.inductionOn
  induction g using Quotient.inductionOn
  rfl

/-- A base morphism weighs nothing. -/
theorem weight_baseHom {X Y : FreeDirectedTapedCategory C Transfer}
    (f : X.chains ⟶ Y.chains) : weight wt (baseHom f) = 0 := rfl

/-- An identity weighs nothing. -/
theorem weight_id (X : FreeDirectedTapedCategory C Transfer) : weight wt (𝟙 X) = 0 := rfl

/-- The morphism `eqToHom e` weighs nothing. -/
theorem weight_eqToHom {X Y : FreeDirectedTapedCategory C Transfer} (e : X = Y) :
    weight wt (eqToHom e) = 0 := by
  subst e
  exact weight_id wt X

/-- A transfer `τ` weighs `wt τ`. -/
theorem weight_transfer {X Y : ∀ i, C i} (τ : Transfer X Y) :
    weight (Transfer := Transfer) wt (FreeDirectedTapedCategory.transfer τ) = wt τ := rfl

/-- The weight of a product is the sum of the weights. -/
theorem weight_tensorHom {X Y X' Y' : FreeDirectedTapedCategory C Transfer} (f : X ⟶ Y)
    (g : X' ⟶ Y') : weight wt (f ⊗ₘ g) = weight wt f + weight wt g := by
  induction f using Quotient.inductionOn
  induction g using Quotient.inductionOn
  rfl

/-- Whiskering on the left keeps the weight. -/
theorem weight_whiskerLeft (Z : FreeDirectedTapedCategory C Transfer)
    {X Y : FreeDirectedTapedCategory C Transfer} (f : X ⟶ Y) :
    weight wt (Z ◁ f) = weight wt f := by
  induction f using Quotient.inductionOn
  change weightExpression wt (Expression.base _) + _ = _
  exact zero_add _

/-- Whiskering on the right keeps the weight. -/
theorem weight_whiskerRight {X Y : FreeDirectedTapedCategory C Transfer} (f : X ⟶ Y)
    (Z : FreeDirectedTapedCategory C Transfer) : weight wt (f ▷ Z) = weight wt f := by
  induction f using Quotient.inductionOn
  change _ + weightExpression wt (Expression.base _) = _
  exact add_zero _

/-- A whiskered transfer weighs what the transfer it holds weighs. -/
theorem Whiskered.weight_hom {X Y : FreeDirectedTapedCategory C Transfer}
    (w : Whiskered X Y) : weight wt w.hom = wt w.held.2.2 := by
  induction w with
  | transfer τ => rfl
  | whiskerLeft Z w ih => exact (weight_whiskerLeft wt Z w.hom).trans ih
  | whiskerRight w Z ih => exact (weight_whiskerRight wt w.hom Z).trans ih

/-- The weight of a step: nothing for a base morphism, and the weight of its transfer for
a whiskered transfer. -/
def Step.weight {X Y : FreeDirectedTapedCategory C Transfer} : Step X Y → M
  | .base _ => 0
  | .transfer w => wt w.held.2.2

/-- The weight of the morphism of a step is the weight of the step. -/
theorem Step.weight_hom {X Y : FreeDirectedTapedCategory C Transfer} (s : Step X Y) :
    FreeDirectedTapedCategory.weight wt s.hom = s.weight wt := by
  cases s with
  | base f => rfl
  | transfer w => exact Whiskered.weight_hom wt w

/-- The weight of a sequence of steps with a first step is the weight of that step plus the
weight of the rest. -/
theorem Steps.weight_cons {X Y Z : FreeDirectedTapedCategory C Transfer} (s : Step X Y)
    (ss : Steps Y Z) : weight wt (Steps.cons s ss).hom = s.weight wt + weight wt ss.hom := by
  rw [Steps.hom, weight_comp, Step.weight_hom]

end FreeDirectedTapedCategory

/-- The objects of the chains of `discreteData`: the natural numbers under addition, as a
discrete monoidal category. The object `n` is `n` copies of one wire, and the only
morphisms are identities. -/
abbrev Wires : Type := Discrete (Multiplicative ℕ)

/-- A multidirectional heterogeneous taped category (the paper,
the appendix "The Multidirectional Heterogeneous Taped Category") with the preorder `≤` on
`I` and the directions `d`. Every chain holds `Wires`, the target category is `Wires`, and
every functor is the identity. A transfer then links two objects of the same size. -/
def discreteData (I : Type w) [Preorder I] (d : I → CovariantOrContravariant) :
    MultidirectionalData I (fun _ => Wires) Wires where
  order := inferInstance
  functor _ := 𝟭 Wires
  functorMonoidal _ := inferInstance
  direction := d

namespace DiscreteChains

open FreeDirectedTapedCategory MultidirectionalTaped

/-- The number of wires of an object of a chain of either direction. -/
def size {e : CovariantOrContravariant} (P : Directed e Wires) : ℕ :=
  Multiplicative.toAdd (Directed.toBase P).as

/-- The number of wires of a product is the sum of the numbers of wires. -/
theorem size_tensor {e : CovariantOrContravariant} (P Q : Directed e Wires) :
    size (P ⊗ Q) = size P + size Q := by
  simp only [size, Directed.toBase_tensorObj, Discrete.monoidal_tensorObj_as, toAdd_mul]

/-- The unit has no wires. -/
theorem size_unit (e : CovariantOrContravariant) : size (𝟙_ (Directed e Wires)) = 0 := by
  simp only [size, Directed.toBase_tensorUnit, Discrete.monoidal_tensorUnit_as, toAdd_one]

/-- The number of wires of an object of `Wires` placed on a chain of either direction. -/
theorem size_ofBase (e : CovariantOrContravariant) (n : Wires) :
    size (Directed.ofBase e n) = Multiplicative.toAdd n.as := by
  simp only [size, Directed.toBase_ofBase]

/-- A morphism of a chain keeps the number of wires, since `Wires` has only identities. -/
theorem size_eq_of_hom : ∀ {e : CovariantOrContravariant} {P Q : Directed e Wires},
    (P ⟶ Q) → size P = size Q
  | covariant, P, Q, h => by
    have h' : (P : Wires) ⟶ Q := h
    exact congrArg Multiplicative.toAdd (Discrete.eq_of_hom h')
  | contravariant, P, Q, h => by
    have h' : (Opposite.unop Q : Wires) ⟶ Opposite.unop P := h.unop
    exact (congrArg Multiplicative.toAdd (Discrete.eq_of_hom h')).symm

variable {I : Type w} [Preorder I] [DecidableEq I] {d : I → CovariantOrContravariant}

/-- The wires a transfer drops from the chain `f`: the size of its object when its source is
`f`, and nothing otherwise. -/
def dropFrom (f : I) : ∀ {X Y : ∀ i, (discreteData I d).Chain i},
    (discreteData I d).Transfer X Y → ℕ
  | _, _, .mk _ s _ P _ _ => if s = f then size P else 0

/-- The wires a transfer grabs onto the chain `f`. -/
def grabOnto (f : I) : ∀ {X Y : ∀ i, (discreteData I d).Chain i},
    (discreteData I d).Transfer X Y → ℕ
  | _, _, .mk _ _ t _ Q _ => if t = f then size Q else 0

/-- The source and the target of a transfer, as a one-element multiset. -/
def pairOf : ∀ {X Y : ∀ i, (discreteData I d).Chain i},
    (discreteData I d).Transfer X Y → Multiset (I × I)
  | _, _, .mk _ s t _ _ _ => {(s, t)}

/-- The source and the target of a transfer are those of its step transfer at any step. -/
theorem pairOf_eq (k : ℕ) {X Y : ∀ i, (discreteData I d).Chain i}
    (τ : (discreteData I d).Transfer X Y) :
    pairOf τ = {((stepTransfer _ k τ).source, (stepTransfer _ k τ).target)} := by
  cases τ; rfl

/-- A transfer whose target is `f` drops nothing from `f`. -/
theorem dropFrom_eq_zero_of_target {f : I} (k : ℕ) {X Y : ∀ i, (discreteData I d).Chain i}
    (τ : (discreteData I d).Transfer X Y) (h : (stepTransfer _ k τ).target = f) :
    dropFrom f τ = 0 := by
  cases τ with
  | mk α s t P Q hl =>
    have hst : s ≠ f := fun e => hl.1 (e.trans h.symm)
    simp [dropFrom, hst]

/-- A transfer whose target is not `f` grabs nothing onto `f`. -/
theorem grabOnto_eq_zero_of_target {f : I} (k : ℕ) {X Y : ∀ i, (discreteData I d).Chain i}
    (τ : (discreteData I d).Transfer X Y) (h : (stepTransfer _ k τ).target ≠ f) :
    grabOnto f τ = 0 := by
  cases τ with
  | mk α s t P Q hl =>
    have ht : t ≠ f := h
    simp [grabOnto, ht]

/-- A transfer that drops wires from `f` has the source `f`. -/
theorem source_of_dropFrom_pos {f : I} (k : ℕ) {X Y : ∀ i, (discreteData I d).Chain i}
    (τ : (discreteData I d).Transfer X Y) (h : 0 < dropFrom f τ) :
    (stepTransfer _ k τ).source = f := by
  cases τ with
  | mk α s t P Q hl =>
    by_contra hs
    have hs' : s ≠ f := hs
    simp [dropFrom, hs'] at h

/-- A transfer changes the number of wires on a covariant chain `f` by what it grabs onto
`f` less what it drops from `f`. -/
theorem size_transfer {f : I} (hf : d f = covariant) {X Y : ∀ i, (discreteData I d).Chain i}
    (τ : (discreteData I d).Transfer X Y) :
    size (X f) + grabOnto f τ = size (Y f) + dropFrom f τ := by
  cases τ with
  | mk α s t P Q hl =>
    simp only [MultidirectionalData.transferSource, MultidirectionalData.transferTarget,
      dropFrom, grabOnto]
    by_cases hs : s = f
    · subst hs
      have ht : t ≠ s := fun e => hl.1 e.symm
      simp only [Function.update_of_ne ht.symm, Function.update_self, ht, ↓reduceIte,
        (discreteData I d).domainPart_of_covariant hf,
        (discreteData I d).codomainPart_of_covariant hf, size_unit]
      omega
    · by_cases ht : t = f
      · subst ht
        simp only [Function.update_self, hs, ↓reduceIte,
          (discreteData I d).domainPart_of_covariant hf,
          (discreteData I d).codomainPart_of_covariant hf, size_unit]
        omega
      · simp only [Function.update_of_ne (Ne.symm ht), Function.update_of_ne (Ne.symm hs),
          hs, ht, ↓reduceIte]

/-- A whiskered transfer changes the number of wires on a covariant chain `f` as the
transfer it holds does. -/
theorem size_whiskered {f : I} (hf : d f = covariant)
    {X Y : MultidirectionalTaped (discreteData I d)} (w : Whiskered X Y) :
    size (X.chains f) + grabOnto f w.held.2.2 = size (Y.chains f) + dropFrom f w.held.2.2 := by
  induction w with
  | transfer τ => exact size_transfer hf τ
  | whiskerLeft Z w ih =>
    change size (Z.chains f ⊗ _) + _ = size (Z.chains f ⊗ _) + _
    simp only [size_tensor, Whiskered.held] at ih ⊢
    omega
  | whiskerRight w Z ih =>
    change size (_ ⊗ Z.chains f) + _ = size (_ ⊗ Z.chains f) + _
    simp only [size_tensor, Whiskered.held] at ih ⊢
    omega

/-- The source and the target of the transfers of a sequence of steps, counted with
multiplicity, are an invariant of its composite. -/
theorem weight_pairOf {X Y : MultidirectionalTaped (discreteData I d)} (ss : Steps X Y)
    (k : ℕ) : weight (fun τ => pairOf τ) ss.hom =
      (((stepTransfers _ k ss).map fun x => (x.source, x.target) : List (I × I)) :
        Multiset (I × I)) := by
  induction ss generalizing k with
  | nil X => rfl
  | cons s ss ih =>
    rw [Steps.weight_cons]
    cases s with
    | base g => rw [ih (k + 1)]; exact zero_add _
    | transfer w =>
      rw [ih (k + 1)]
      change pairOf w.held.2.2 + _ = ((_ :: _ : List (I × I)) : Multiset (I × I))
      rw [pairOf_eq k, ← Multiset.cons_coe, Multiset.singleton_add]

/-- A sequence of steps that drops wires from `f` has a transfer whose source is `f`. -/
theorem exists_drop {f : I} {X Y : MultidirectionalTaped (discreteData I d)}
    (ss : Steps X Y) (k : ℕ) (h : 0 < weight (fun τ => dropFrom f τ) ss.hom) :
    ∃ x ∈ stepTransfers _ k ss, x.source = f := by
  induction ss generalizing k with
  | nil X => exact absurd h (lt_irrefl 0)
  | cons s ss ih =>
    rw [Steps.weight_cons] at h
    cases s with
    | base g =>
      obtain ⟨x, hx, hxs⟩ := ih (k + 1) (by simpa [Step.weight] using h)
      exact ⟨x, hx, hxs⟩
    | transfer w =>
      change 0 < dropFrom f w.held.2.2 + _ at h
      by_cases h0 : 0 < dropFrom f w.held.2.2
      · exact ⟨_, List.mem_cons_self, source_of_dropFrom_pos k _ h0⟩
      · obtain ⟨x, hx, hxs⟩ := ih (k + 1) (by omega)
        exact ⟨x, List.mem_cons_of_mem _ hx, hxs⟩

/-- In a sequence of steps that starts with no wires on the covariant chain `f` and drops
wires from `f`, some transfer grabs onto `f` at an earlier step than some transfer that
drops from `f`. -/
theorem exists_grab_before_drop {f : I} (hf : d f = covariant)
    {X Y : MultidirectionalTaped (discreteData I d)} (ss : Steps X Y) :
    ∀ k : ℕ, size (X.chains f) = 0 → 0 < weight (fun τ => dropFrom f τ) ss.hom →
    ∃ x ∈ stepTransfers _ k ss, ∃ y ∈ stepTransfers _ k ss,
      x.source = f ∧ y.target = f ∧ y.step < x.step := by
  induction ss with
  | nil X => exact fun _ _ h => absurd h (lt_irrefl 0)
  | cons s ss ih =>
    intro k h0 h
    rw [Steps.weight_cons] at h
    cases s with
    | base g =>
      have hY := size_eq_of_hom (g f)
      obtain ⟨x, hx, y, hy, hxy⟩ := ih (k + 1) (by omega) (by simpa [Step.weight] using h)
      exact ⟨x, hx, y, hy, hxy⟩
    | transfer w =>
      change 0 < dropFrom f w.held.2.2 + _ at h
      have hw := size_whiskered hf w
      by_cases ht : (stepTransfer _ k w.held.2.2).target = f
      · have hd := dropFrom_eq_zero_of_target k _ ht
        rw [hd, zero_add] at h
        obtain ⟨x, hx, hxs⟩ := exists_drop ss (k + 1) h
        have hle := le_step_of_mem_stepTransfers _ (k + 1) ss x hx
        refine ⟨x, List.mem_cons_of_mem _ hx, _, List.mem_cons_self, hxs, ht, ?_⟩
        rw [stepTransfer_step]
        omega
      · have hg := grabOnto_eq_zero_of_target k _ ht
        obtain ⟨x, hx, y, hy, hxy⟩ := ih (k + 1) (by omega) (by omega)
        exact ⟨x, List.mem_cons_of_mem _ hx, y, List.mem_cons_of_mem _ hy, hxy⟩

/-- One wire, the object `1` of `Wires`. -/
def oneWire : Wires := Discrete.mk (Multiplicative.ofAdd 1)

omit [DecidableEq I] in
/-- One wire on the chain `i`. -/
def wireOn (i : I) : (discreteData I d).Chain i := Directed.ofBase (d i) oneWire

omit [DecidableEq I] in
/-- The object `wireOn i` has one wire. -/
theorem size_wireOn (i : I) : size (wireOn (d := d) i) = 1 := by
  exact (size_ofBase (d i) oneWire).trans rfl

omit [DecidableEq I] in
/-- One wire on `s` links to one wire on `t` when `s ≠ t` and `s ≤ t`. -/
theorem link_wireOn {s t : I} (hst : s ≠ t) (hle : s ≤ t) :
    (discreteData I d).link s t (wireOn s) (wireOn t) :=
  ⟨hst, hle, by simp [discreteData, wireOn]⟩

/-- The codomain of the transfer from `r` to `f` is the domain of the transfer from `f` to
`r`, so the two compose. -/
theorem loop_object {f r : I} (hfr : f ≠ r) :
    (⟨(discreteData I d).transferTarget r f (wireOn r) (wireOn f)⟩ :
      MultidirectionalTaped (discreteData I d)) =
      ⟨(discreteData I d).transferSource f r (wireOn f) (wireOn r)⟩ :=
  congrArg FreeDirectedTapedCategory.mk (Function.update_comm hfr.symm _ _ _)

/-- The loop between two equivalent chains `f` and `r`: a transfer of one wire from `r` to
`f`, followed by a transfer of the same wire from `f` back to `r`. The two transfers are
composed in series through the object they share, so the interchange law cannot reorder
them. -/
def loop {f r : I} (hfr : f ≠ r) (hle : f ≤ r) (hge : r ≤ f) :
    (⟨(discreteData I d).transferSource r f (wireOn r) (wireOn f)⟩ :
      MultidirectionalTaped (discreteData I d)) ⟶
      ⟨(discreteData I d).transferTarget f r (wireOn f) (wireOn r)⟩ :=
  MultidirectionalTaped.transfer _ ⟨0⟩ r f _ _ (link_wireOn hfr.symm hge) ≫
    eqToHom (loop_object hfr) ≫
    MultidirectionalTaped.transfer _ ⟨1⟩ f r _ _ (link_wireOn hfr hle)

/-- When `f` is covariant and `r` contravariant, no sequence of steps of `loop` has a
schedule. Every sequence of steps of `loop` holds one transfer from `r` to `f` and one from
`f` to `r`, and the transfer from `f` to `r` drops the wire that the transfer from `r` to
`f` grabbed, so it comes at a later step. `not_schedulable_of_crossing` then gives the
cycle. -/
theorem loop_not_schedulable {f r : I} (hf : d f = covariant) (hr : d r = contravariant)
    (hfr : f ≠ r) (hle : f ≤ r) (hge : r ≤ f) {X Y : MultidirectionalTaped (discreteData I d)}
    (ss : Steps X Y) (hX : X = ⟨(discreteData I d).transferSource r f (wireOn r) (wireOn f)⟩)
    (hY : Y = ⟨(discreteData I d).transferTarget f r (wireOn f) (wireOn r)⟩)
    (hss : ss.hom = eqToHom hX ≫ loop hfr hle hge ≫ eqToHom hY.symm) :
    ¬ Schedulable d (stepTransfers _ 0 ss) := by
  have hpair : weight (fun τ => pairOf τ) ss.hom = {(r, f)} + {(f, r)} := by
    rw [hss, loop, weight_comp, weight_comp, weight_comp, weight_comp, weight_eqToHom,
      weight_eqToHom, weight_eqToHom]
    simp only [MultidirectionalTaped.transfer, weight_transfer, pairOf, zero_add, add_zero]
  have hdrop : weight (fun τ => dropFrom f τ) ss.hom = 1 := by
    rw [hss, loop, weight_comp, weight_comp, weight_comp, weight_comp, weight_eqToHom,
      weight_eqToHom, weight_eqToHom]
    simp only [MultidirectionalTaped.transfer, weight_transfer, dropFrom, hfr.symm,
      ↓reduceIte, size_wireOn, zero_add, add_zero]
  have h0 : size (X.chains f) = 0 := by
    subst hX
    simp only [MultidirectionalData.transferSource, Function.update_self,
      (discreteData I d).codomainPart_of_covariant hf, size_unit]
  obtain ⟨x, hx, y, hy, hxs, hyt, hlt⟩ :=
    exists_grab_before_drop hf ss 0 h0 (by rw [hdrop]; exact Nat.one_pos)
  have hmem : ∀ z ∈ stepTransfers _ 0 ss, (z.source, z.target) = (r, f) ∨
      (z.source, z.target) = (f, r) := by
    intro z hz
    have hz' : (z.source, z.target) ∈ (((stepTransfers _ 0 ss).map
        fun x => (x.source, x.target) : List (I × I)) : Multiset (I × I)) :=
      Multiset.mem_coe.2 (List.mem_map_of_mem hz)
    rw [← weight_pairOf ss 0, hpair] at hz'
    simpa using hz'
  have hys : y.source = r := by
    rcases hmem y hy with h | h <;> simp only [Prod.mk.injEq] at h
    · exact h.1
    · exact absurd (hyt.symm.trans h.2) hfr
  have hxt : x.target = r := by
    rcases hmem x hx with h | h <;> simp only [Prod.mk.injEq] at h
    · exact absurd (hxs.symm.trans h.1) hfr
    · exact h.2
  exact not_schedulable_of_crossing hf hr hx hy hxs hxt hys hyt hlt

end DiscreteChains

open DiscreteChains in
/-- The necessity of the scheduling rule, stated for morphisms of `discreteData I d`, whose
chains and target category hold `Wires = Discrete (Multiplicative ℕ)` with identity
functors. If two chains equivalent in the preorder have opposite directions, then
`discreteData I d` has a morphism of which no sequence of steps has a schedule. The
theorem is proved for this data only. -/
theorem exists_hom_forall_steps_not_schedulable {I : Type w} [Preorder I] [DecidableEq I]
    {d : I → CovariantOrContravariant} (h : ¬ PhasesShareDirection d) :
    ∃ (X Y : MultidirectionalTaped (discreteData I d)) (g : X ⟶ Y),
      ∀ ss : FreeDirectedTapedCategory.Steps X Y, ss.hom = g →
        ¬ Schedulable d (MultidirectionalTaped.stepTransfers _ 0 ss) := by
  obtain ⟨f, r, hf, hr, hfr, hrf⟩ : ∃ f r : I, d f = covariant ∧ d r = contravariant ∧
      f ≤ r ∧ r ≤ f := by
    simp only [PhasesShareDirection, not_forall] at h
    obtain ⟨s, t, hst, hts, hne⟩ := h
    cases hs : d s <;> cases ht : d t
    · exact absurd (hs.trans ht.symm) hne
    · exact ⟨s, t, hs, ht, hst, hts⟩
    · exact ⟨t, s, ht, hs, hts, hst⟩
    · exact absurd (hs.trans ht.symm) hne
  have hne : f ≠ r := fun e => by rw [e, hr] at hf; cases hf
  refine ⟨_, _, loop hne hfr hrf, fun ss hss =>
    loop_not_schedulable hf hr hne hfr hrf ss rfl rfl (by rw [hss]; simp)⟩

/-- The scheduling rule on the preorder, stated for morphisms of `discreteData I d`, whose
chains and target category hold `Wires = Discrete (Multiplicative ℕ)` with identity
functors. Every morphism of `discreteData I d` has a sequence of steps with a schedule
exactly when the phases share their directions. -/
theorem forall_hom_schedulable_iff {I : Type w} [Preorder I] [DecidableEq I]
    {d : I → CovariantOrContravariant} :
    (∀ (X Y : MultidirectionalTaped (discreteData I d)) (g : X ⟶ Y),
      ∃ ss : FreeDirectedTapedCategory.Steps X Y, ss.hom = g ∧
        Schedulable d (MultidirectionalTaped.stepTransfers _ 0 ss)) ↔
      PhasesShareDirection d := by
  constructor
  · intro h
    by_contra hd
    obtain ⟨X, Y, g, hg⟩ := exists_hom_forall_steps_not_schedulable hd
    obtain ⟨ss, hss, hsch⟩ := h X Y g
    exact hg ss hss hsch
  · intro hd X Y g
    have hS : (discreteData I d).Ordered :=
      ((discreteData I d).ordered_iff_phasesShareDirection).2 hd
    obtain ⟨ss, hss, -, hsch⟩ := MultidirectionalTaped.exists_schedulable_steps _ hS g
    exact ⟨ss, hss, hsch⟩

end LeanNCD
