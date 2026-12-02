/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Mathlib.Order.Extension.Linear
import Mathlib.Order.Antisymmetrization
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Logic.Relation
import para.data_structure.MultidirectionalTaped

/-!
# Scheduling the glue of a multidirectional heterogeneous taped expression

The glue of a multidirectional heterogeneous taped expression runs every step of every
chain once. This module asks when such a run exists, and answers it by a condition on the
preorder $\preceq$ of the chains.

An expression is read as a sequence of steps $1, \dots, n$. Each step is a generator: a
base morphism, or one transfer. A product of transfers slides apart into a sequence of
single transfers, so one transfer to a step loses no expression. The direction of a chain
is the variance of its functor, given by `d : I → CovariantOrContravariant`. A covariant
chain runs its steps in the order $1, \dots, n$, and a contravariant chain runs them in the order
$n, \dots, 1$, since its composition is reversed in the target category. A transfer at the
step $k$ from the chain $s$ to the chain $t$ requires the step $k$ of $s$, which drops, to
run before the step $k$ of $t$, which grabs. A base morphism imposes nothing across chains.
`Before` orders all the steps of one chain by their position, whether or not they touch the
same wires, so it records more requirements than the wires of the expression impose.
`Before` is the relation that these requirements generate. A run is a schedule: a map of
the steps into a linear order along which `Before` increases. `Schedulable` says that a
schedule exists.

The results are four.

- `schedulable_of_allowed`. If every transfer of a list goes down the preorder,
  $s \preceq t$, one transfer to a step, and two equivalent chains share a direction, then
  the list has a schedule. The schedule runs the equivalence classes of the preorder, the
  phases, in a linear extension of their order, and runs each phase in its own direction.
  `MultidirectionalTaped.exists_schedulable_steps` in `para/algebra/StepNormalForm.lean`
  applies it to the sequences of steps of every morphism.
- `phasesShareDirection_of_forall_schedulable`. Conversely, if every list of transfers that
  go down the preorder has a schedule, then equivalent chains share a direction. Two
  equivalent chains of opposite directions admit a list of two transfers whose requirements
  form a cycle.
- `looseAllowed_not_schedulable`. There are four chains, one of them contravariant, whose
  phases share their directions, and a list of transfers obeying the looser rule, which
  also admits a transfer between incomparable chains of the same direction, that has no
  schedule. The looser rule can therefore fail when some chain is contravariant.
- `schedulable_of_covariant`. When every chain is covariant, every list with one transfer
  to a step has a schedule, whatever the preorder. The looser rule is safe in that case.

The second and third results are statements about lists of transfers. A list is not an
invariant of a morphism. The interchange law slides two transfers on independent wires past
each other, so one morphism has sequences of steps whose transfers come in different
orders. A list without a schedule therefore shows that some ordering of the steps cannot
be run, and does not show by itself that some morphism cannot be run.
`para/processing/ScheduleNecessity.lean` proves the necessity of the rule for morphisms:
`exists_hom_forall_steps_not_schedulable` gives, for two equivalent chains of opposite
directions, a morphism of a multidirectional heterogeneous taped category of which no
sequence of steps has a schedule.

`MultidirectionalData.ordered_iff_phasesShareDirection` shows that the side condition of
the paper is the condition on phases.
-/

namespace LeanNCD

open CovariantOrContravariant Relation

universe u

/-- A transfer at a step of an expression: the step `step` drops on the chain `source` and
grabs on the chain `target`. The chains differ, as in the definition of the paper. -/
structure StepTransfer (I : Type u) where
  step : ℕ
  source : I
  target : I
  ne : source ≠ target

variable {I : Type u}

/-- At most one transfer is placed at each step. -/
def StepsUnique (ts : List (StepTransfer I)) : Prop :=
  ∀ a ∈ ts, ∀ b ∈ ts, a.step = b.step → a = b

/-- The order in which the chain `i` runs its steps: the step `k` runs before the step `k'`
when `k < k'` on a covariant chain, and when `k' < k` on a contravariant chain. -/
def ChainBefore (d : I → CovariantOrContravariant) (i : I) (k k' : ℕ) : Prop :=
  match d i with
  | covariant => k < k'
  | contravariant => k' < k

/-- The requirements of the glue on the order of the steps. A step `(i, k)` is the step `k`
of the chain `i`. -/
inductive Before (d : I → CovariantOrContravariant) (ts : List (StepTransfer I)) :
    I × ℕ → I × ℕ → Prop
  | chain (i : I) (k k' : ℕ) : ChainBefore d i k k' → Before d ts (i, k) (i, k')
  | transfer (x : StepTransfer I) : x ∈ ts → Before d ts (x.source, x.step) (x.target, x.step)

/-- A list of transfers is schedulable when the steps of the chains map into a linear order
along which every requirement of `Before` increases. -/
def Schedulable (d : I → CovariantOrContravariant) (ts : List (StepTransfer I)) : Prop :=
  ∃ (α : Type u) (_ : LinearOrder α) (time : I × ℕ → α),
    ∀ a b, Before d ts a b → time a < time b

/-- A schedulable list of transfers has no cycle of requirements. -/
theorem Schedulable.acyclic {d : I → CovariantOrContravariant} {ts : List (StepTransfer I)}
    (h : Schedulable d ts) (a : I × ℕ) : ¬ TransGen (Before d ts) a a := by
  obtain ⟨α, _, time, ht⟩ := h
  have mono : ∀ a b, TransGen (Before d ts) a b → time a < time b := fun a b hab => by
    induction hab with
    | single h => exact ht _ _ h
    | tail _ h ih => exact ih.trans (ht _ _ h)
  exact fun hc => lt_irrefl _ (mono a a hc)

section Preorder

variable [Preorder I]

/-- A list of transfers is admitted when every transfer goes down the preorder, with one
transfer to a step. -/
def Allowed (ts : List (StepTransfer I)) : Prop :=
  StepsUnique ts ∧ ∀ x ∈ ts, x.source ≤ x.target

/-- Two chains equivalent in the preorder, $s \preceq t$ and $t \preceq s$, share a
direction. An equivalence class of the preorder is a phase. -/
def PhasesShareDirection (d : I → CovariantOrContravariant) : Prop :=
  ∀ s t : I, s ≤ t → t ≤ s → d s = d t

/-- The phase of a chain, placed in a linear extension of the order of the phases. -/
noncomputable def phase (i : I) : LinearExtension (Antisymmetrization I (· ≤ ·)) :=
  toLinearExtension (toAntisymmetrization (· ≤ ·) i)

/-- The phases of two chains follow the preorder. -/
theorem phase_le {s t : I} (h : s ≤ t) : phase s ≤ phase t :=
  toLinearExtension.monotone ((toAntisymmetrization_le_toAntisymmetrization_iff).2 h)

/-- Two equivalent chains have the same phase. -/
theorem phase_eq {s t : I} (hst : s ≤ t) (hts : t ≤ s) : phase s = phase t := by
  unfold phase
  rw [(toAntisymmetrization_eq _ _ _).2 ⟨hst, hts⟩]

/-- A chain strictly before another has a strictly earlier phase. -/
theorem phase_lt {s t : I} (hst : s ≤ t) (hts : ¬ t ≤ s) : phase s < phase t := by
  refine lt_of_le_of_ne (phase_le hst) fun h => hts ?_
  have h' : toAntisymmetrization (α := I) (· ≤ ·) s = toAntisymmetrization (· ≤ ·) t := h
  exact ((toAntisymmetrization_eq _ _ _).1 h').2

/-- The position of the step `k` within the run of its phase: `k` on a covariant chain and
`-k` on a contravariant chain. -/
def stepKey (d : I → CovariantOrContravariant) (i : I) (k : ℕ) : ℤ :=
  match d i with
  | covariant => k
  | contravariant => -k

open Classical in
/-- Within one step, the chain that drops runs before the chain that grabs. -/
noncomputable def role (ts : List (StepTransfer I)) (i : I) (k : ℕ) : ℕ :=
  if ∃ x ∈ ts, x.step = k ∧ x.source = i then 0 else 1

/-- The schedule of `schedulable_of_allowed`: by phase, then by position in the run of the
phase, then by role within the step. -/
noncomputable def time (d : I → CovariantOrContravariant) (ts : List (StepTransfer I))
    (a : I × ℕ) : Lex (LinearExtension (Antisymmetrization I (· ≤ ·)) × Lex (ℤ × ℕ)) :=
  toLex (phase a.1, toLex (stepKey d a.1 a.2, role ts a.1 a.2))

/-- If every transfer of a list goes down the preorder, one transfer to a step, and the
phases share their directions, then the list has a schedule. -/
theorem schedulable_of_allowed {d : I → CovariantOrContravariant}
    (hd : PhasesShareDirection d) {ts : List (StepTransfer I)} (hts : Allowed ts) :
    Schedulable d ts := by
  refine ⟨_, inferInstance, time d ts, ?_⟩
  intro a b h
  cases h with
  | chain i k k' hk =>
    have key : stepKey d i k < stepKey d i k' := by
      rcases hdi : d i with _ | _ <;> simp only [ChainBefore, stepKey, hdi] at hk ⊢ <;> omega
    simp [time, Prod.Lex.toLex_lt_toLex, key]
  | transfer x hx =>
    simp only [time, Prod.Lex.toLex_lt_toLex]
    by_cases hback : x.target ≤ x.source
    · have hdir := hd _ _ (hts.2 x hx) hback
      have hsrc : role ts x.source x.step = 0 := by
        simp only [role]
        split_ifs with h
        · rfl
        · exact absurd ⟨x, hx, rfl, rfl⟩ h
      have htgt : role ts x.target x.step = 1 := by
        simp only [role]
        split_ifs with h
        · obtain ⟨y, hy, hstep, hy'⟩ := h
          have := hts.1 y hy x hx hstep
          subst this
          exact absurd hy' y.ne
        · rfl
      refine Or.inr ⟨phase_eq (hts.2 x hx) hback, Or.inr ⟨?_, ?_⟩⟩
      · simp only [stepKey, hdir]
      · rw [hsrc, htgt]; exact Nat.zero_lt_one
    · exact Or.inl (phase_lt (hts.2 x hx) hback)

/-- If every list of transfers that go down the preorder, one to a step, has a schedule,
then the phases share their directions. A covariant chain `f` and a contravariant chain
`r` that are equivalent admit the list that transfers from `r` to `f` at the step 1 and
from `f` to `r` at the step 2. Its requirements form the cycle
$(f,2) \to (r,2) \to (r,1) \to (f,1) \to (f,2)$. The statement is about lists of
transfers. `exists_hom_forall_steps_not_schedulable` in
`para/processing/ScheduleNecessity.lean` gives a morphism of which every sequence of steps
has this order of transfers. -/
theorem phasesShareDirection_of_forall_schedulable {d : I → CovariantOrContravariant}
    (h : ∀ ts : List (StepTransfer I), Allowed ts → Schedulable d ts) :
    PhasesShareDirection d := by
  intro s t hst hts
  by_contra hne
  obtain ⟨f, r, hf, hr, hfr, hrf⟩ : ∃ f r : I, d f = covariant ∧ d r = contravariant ∧
      f ≤ r ∧ r ≤ f := by
    cases hs : d s <;> cases ht : d t
    · exact absurd (hs.trans ht.symm) hne
    · exact ⟨s, t, hs, ht, hst, hts⟩
    · exact ⟨t, s, ht, hs, hts, hst⟩
    · exact absurd (hs.trans ht.symm) hne
  have hfr' : f ≠ r := fun e => by rw [e, hr] at hf; cases hf
  let x : StepTransfer I := ⟨2, f, r, hfr'⟩
  let y : StepTransfer I := ⟨1, r, f, hfr'.symm⟩
  have hall : Allowed [x, y] := by
    refine ⟨?_, ?_⟩
    · intro a ha b hb e
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all [x, y]
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      exacts [hfr, hrf]
  have e1 : Before d [x, y] (f, 2) (r, 2) := Before.transfer x (by simp)
  have e2 : Before d [x, y] (r, 2) (r, 1) := Before.chain r 2 1 (by simp [ChainBefore, hr])
  have e3 : Before d [x, y] (r, 1) (f, 1) := Before.transfer y (by simp)
  have e4 : Before d [x, y] (f, 1) (f, 2) := Before.chain f 1 2 (by simp [ChainBefore, hf])
  exact (h _ hall).acyclic (f, 2)
    (TransGen.head e1 (TransGen.head e2 (TransGen.head e3 (TransGen.single e4))))

/-- Every list of transfers that go down the preorder, one to a step, has a schedule exactly
when the phases share their directions. `forall_hom_schedulable_iff` in
`para/processing/ScheduleNecessity.lean` states the same equivalence for the morphisms of a
multidirectional heterogeneous taped category. -/
theorem forall_schedulable_iff {d : I → CovariantOrContravariant} :
    (∀ ts : List (StepTransfer I), Allowed ts → Schedulable d ts) ↔
      PhasesShareDirection d :=
  ⟨phasesShareDirection_of_forall_schedulable, fun hd _ hts => schedulable_of_allowed hd hts⟩

/-- Chains that all share one direction satisfy the condition on phases. The taped and the
heterogeneous taped categories are of this kind, with the preorder that relates every
pair of chains. -/
theorem phasesShareDirection_of_constant {d : I → CovariantOrContravariant}
    (hd : ∀ s t, d s = d t) : PhasesShareDirection d :=
  fun s t _ _ => hd s t

end Preorder

/-- A partial order satisfies the condition on phases for any directions, since each phase
is one chain. The two chains of the multidirectional taped category, forward before
reverse, and three chains forward before reverse before forward are of this kind. -/
theorem phasesShareDirection_of_partialOrder [PartialOrder I]
    (d : I → CovariantOrContravariant) : PhasesShareDirection d :=
  fun s t hst hts => by rw [le_antisymm hst hts]

open Classical in
/-- When every chain is covariant, every list with one transfer to a step has a schedule,
whatever the preorder. The schedule runs the steps in the order $1, \dots, n$,
and within the step `k` runs the chain that drops before the chain that grabs. A cycle of
requirements therefore needs a contravariant chain. -/
theorem schedulable_of_covariant {d : I → CovariantOrContravariant}
    (hd : ∀ i, d i = covariant) {ts : List (StepTransfer I)} (hts : StepsUnique ts) :
    Schedulable d ts := by
  let roleOf : I → ℕ → ℕ := fun i k => if ∃ x ∈ ts, x.step = k ∧ x.source = i then 0 else 1
  refine ⟨ULift.{u} (Lex (ℕ × ℕ)), inferInstance,
    fun a => ULift.up (toLex (a.2, roleOf a.1 a.2)), ?_⟩
  intro a b h
  change toLex (a.2, roleOf a.1 a.2) < toLex (b.2, roleOf b.1 b.2)
  cases h with
  | chain i k k' hk =>
    have hk' : k < k' := by simpa [ChainBefore, hd i] using hk
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inl hk')
  | transfer x hx =>
    have hsrc : roleOf x.source x.step = 0 := by
      simp only [roleOf]
      rw [ite_eq_left_iff]
      exact fun h => absurd ⟨x, hx, rfl, rfl⟩ h
    have htgt : roleOf x.target x.step = 1 := by
      simp only [roleOf]
      rw [ite_eq_right_iff]
      rintro ⟨y, hy, hstep, hy'⟩
      have := hts y hy x hx hstep
      subst this
      exact absurd hy' y.ne
    rw [hsrc, htgt]
    exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Nat.zero_lt_one⟩)

section Loose

variable [Preorder I]

/-- The looser rule: a transfer goes down the preorder, or joins two incomparable chains of
the same direction. -/
def LooseAllowed (d : I → CovariantOrContravariant) (ts : List (StepTransfer I)) : Prop :=
  StepsUnique ts ∧ ∀ x ∈ ts, x.source ≤ x.target ∨
    (¬ x.source ≤ x.target ∧ ¬ x.target ≤ x.source ∧ d x.source = d x.target)

end Loose

/-- Four chains for the counterexample to the looser rule: `s` before `r` before `t`, and
`u` incomparable to the other three. -/
inductive FourChain
  | s
  | r
  | t
  | u
  deriving DecidableEq

namespace FourChain

/-- The relation $\preceq$ of the four chains. -/
def precedes : FourChain → FourChain → Bool
  | s, s | r, r | t, t | u, u => true
  | s, r | r, t | s, t => true
  | _, _ => false

instance : LE FourChain := ⟨fun a b => precedes a b = true⟩

instance : DecidableRel (α := FourChain) (· ≤ ·) :=
  fun a b => inferInstanceAs (Decidable (precedes a b = true))

instance : Preorder FourChain where
  le_refl a := by cases a <;> rfl
  le_trans a b c hab hbc := by
    change precedes _ _ = true at hab hbc ⊢
    cases a <;> cases b <;> cases c <;> simp_all [precedes]

/-- The directions of the four chains: `r` is contravariant and the others covariant. -/
def direction : FourChain → CovariantOrContravariant
  | r => contravariant
  | _ => covariant

/-- Each phase of the four chains is one chain, so the phases share their directions. -/
theorem phasesShareDirection : PhasesShareDirection direction := by
  intro a b hab hba
  change precedes _ _ = true at hab hba
  cases a <;> cases b <;> simp_all [precedes, direction]

/-- The transfers of the counterexample: from `r` to `t` at the step 1, from `t` to `u` at
the step 2, from `u` to `s` at the step 3, and from `s` to `r` at the step 4. -/
def transfers : List (StepTransfer FourChain) :=
  [⟨1, r, t, by decide⟩, ⟨2, t, u, by decide⟩, ⟨3, u, s, by decide⟩, ⟨4, s, r, by decide⟩]

/-- The transfers of the counterexample obey the looser rule. -/
theorem looseAllowed : LooseAllowed direction transfers := by
  refine ⟨?_, ?_⟩
  · intro a ha b hb e
    simp only [transfers, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp_all
  · intro x hx
    simp only [transfers, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> decide

/-- The requirements of `transfers` form the cycle
$(r,1) \to (t,1) \to (t,2) \to (u,2) \to (u,3) \to (s,3) \to (s,4) \to (r,4) \to (r,1)$.
The last requirement holds because `r` is contravariant and runs its step 4 before its
step 1. -/
theorem not_schedulable : ¬ Schedulable direction transfers := by
  intro h
  have m : ∀ {x : StepTransfer FourChain}, x ∈ transfers →
      Before direction transfers (x.source, x.step) (x.target, x.step) :=
    fun hx => Before.transfer _ hx
  have c : ∀ (i : FourChain) (k k' : ℕ), ChainBefore direction i k k' →
      Before direction transfers (i, k) (i, k') := Before.chain
  refine h.acyclic (r, 1) ?_
  refine TransGen.head (m (x := ⟨1, r, t, by decide⟩) (by simp [transfers])) ?_
  refine TransGen.head (c t 1 2 (by simp [ChainBefore, direction])) ?_
  refine TransGen.head (m (x := ⟨2, t, u, by decide⟩) (by simp [transfers])) ?_
  refine TransGen.head (c u 2 3 (by simp [ChainBefore, direction])) ?_
  refine TransGen.head (m (x := ⟨3, u, s, by decide⟩) (by simp [transfers])) ?_
  refine TransGen.head (c s 3 4 (by simp [ChainBefore, direction])) ?_
  refine TransGen.head (m (x := ⟨4, s, r, by decide⟩) (by simp [transfers])) ?_
  exact TransGen.single (c r 4 1 (by simp [ChainBefore, direction]))

end FourChain

/-- There is a preorder whose phases share their directions, with one contravariant chain,
and a list of transfers obeying the looser rule that has no schedule. The statement is
about a list of transfers. The looser rule is not the rule of a multidirectional
heterogeneous taped category, whose transfers go down the preorder, so the list is not
read off a morphism. When every chain is covariant the looser rule is safe, by
`schedulable_of_covariant`. -/
theorem looseAllowed_not_schedulable :
    ∃ (I : Type) (_ : Preorder I) (d : I → CovariantOrContravariant)
      (ts : List (StepTransfer I)),
      PhasesShareDirection d ∧ LooseAllowed d ts ∧ ¬ Schedulable d ts :=
  ⟨FourChain, inferInstance, FourChain.direction, FourChain.transfers,
    FourChain.phasesShareDirection, FourChain.looseAllowed, FourChain.not_schedulable⟩

namespace MultidirectionalData

open CategoryTheory MonoidalCategory

variable {I : Type u} {C : I → Type*} [∀ i, Category (C i)] [∀ i, MonoidalCategory (C i)]
  {D : Type*} [Category D] [MonoidalCategory D]

/-- The side condition of the paper, `Ordered`, is the condition that the phases of the
preorder share their directions. -/
theorem ordered_iff_phasesShareDirection (S : MultidirectionalData I C D) :
    S.Ordered ↔ @PhasesShareDirection I S.order S.direction := by
  let _ := S.order
  constructor
  · intro h s t hst hts
    by_contra hne
    cases hs : S.direction s <;> cases ht : S.direction t
    · exact hne (hs.trans ht.symm)
    · exact h s t hs ht hst hts
    · exact h t s ht hs hts hst
    · exact hne (hs.trans ht.symm)
  · intro h s t hs ht hst hts
    have := h s t hst hts
    rw [hs, ht] at this
    cases this

end MultidirectionalData

end LeanNCD
