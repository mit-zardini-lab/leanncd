/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import para.algebra.StepNormalForm

/-!
# The selection of a TopK passed through a heterogeneous taped category

The authors' request of 2026-11-25 reads a transfer within an expression in two ways. In the
first, a heterogeneous taped category (HTC) passes the data. This file states that reading
for the selection of a `TopK` and derives its order guarantee from the scheduling results of
`para/processing/Schedule.lean` and `para/algebra/StepNormalForm.lean`. The selection and its
consumers are models chosen after the diagram library's vault note *Sparse Axes*, and the paper has no
definition of them.

A transfer of the paper has one grab, so a selection read by several consumers is copied on
the chain of the `TopK` and passed to each consumer by a transfer of its own, one step
after another. `indexTransfers r k cs` is that sequence: the transfer at the step `k + i`
drops on the chain `r` of the `TopK` and grabs on the chain `cs[i]` of the `i`-th consumer.
`allowed_indexTransfers` and `schedulable_indexTransfers` show that the sequence is
admitted and has a schedule whenever each consumer chain lies down the preorder from `r`.

Three corollaries of the definition of a schedule state the order guarantee of the first
reading. `Before.transfer_orders_steps` follows from the transitivity of the order of a
schedule: a step that runs before a drop on the source chain runs before every step that
runs after the grab on the target chain. `topK_runs_before_consumer` specializes it to one
transfer of `indexTransfers`. It is named after the `TopK`, but it holds for any step that the
chain `r` runs before the drop. `MultidirectionalTaped.exists_steps_transfer_order` combines
it with `exists_schedulable_steps`, whose schedule it reads, for every morphism of the
multidirectional heterogeneous taped category.
-/

namespace LeanNCD

open Relation

universe w

variable {I : Type w}

/-- A corollary of the definition of a schedule, by transitivity of its order. In a schedule,
a step that the chain `x.source` runs before the drop of the transfer `x` runs before every
step that the chain `x.target` runs after the grab of `x`. This is the transfer-order
guarantee of the taped reading. -/
theorem Before.transfer_orders_steps {d : I → CovariantOrContravariant}
    {ts : List (StepTransfer I)} {α : Type*} [LinearOrder α] {time : I × ℕ → α}
    (ht : ∀ a b, Before d ts a b → time a < time b) {x : StepTransfer I} (hx : x ∈ ts)
    {a b : ℕ} (ha : ChainBefore d x.source a x.step) (hb : ChainBefore d x.target x.step b) :
    time (x.source, a) < time (x.target, b) :=
  (ht _ _ (.chain _ _ _ ha)).trans
    ((ht _ _ (.transfer x hx)).trans (ht _ _ (.chain _ _ _ hb)))

/-- The transfers that pass the selection of a `TopK` on the chain `r` to its consumers: the
transfer at the step `k + i` drops on `r` and grabs on the `i`-th chain of `cs`. the diagram library's
`para/algebra/para_sparse_expansion.py` writes one drop and one grab per consumer into one
slot; the paper's transfer has one grab, so here the selection is copied on `r` and each
copy has a transfer of its own. -/
def indexTransfers (r : I) : ℕ → List {c : I // r ≠ c} → List (StepTransfer I)
  | _, [] => []
  | k, c :: cs => ⟨k, r, c.1, c.2⟩ :: indexTransfers r (k + 1) cs

/-- Each transfer of `indexTransfers r k cs` drops on `r`, stands at a step from `k` on, and
grabs on a chain of `cs`. -/
theorem mem_indexTransfers {r : I} {k : ℕ} {cs : List {c : I // r ≠ c}} {x : StepTransfer I}
    (hx : x ∈ indexTransfers r k cs) :
    x.source = r ∧ k ≤ x.step ∧ ∃ c ∈ cs, x.target = c.1 := by
  induction cs generalizing k with
  | nil => simp [indexTransfers] at hx
  | cons c cs ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨rfl, le_rfl, c, by simp, rfl⟩
    · obtain ⟨h1, h2, c', hc', h3⟩ := ih hx
      exact ⟨h1, by omega, c', by simp [hc'], h3⟩

/-- The transfer that passes the selection to the `i`-th consumer stands at the step
`k + i`. -/
theorem getElem_mem_indexTransfers (r : I) (k : ℕ) (cs : List {c : I // r ≠ c}) (i : ℕ)
    (hi : i < cs.length) :
    (⟨k + i, r, cs[i].1, cs[i].2⟩ : StepTransfer I) ∈ indexTransfers r k cs := by
  induction cs generalizing k i with
  | nil => simp at hi
  | cons c cs ih =>
    cases i with
    | zero => simp [indexTransfers]
    | succ i =>
      have := ih (k + 1) i (by simpa using hi)
      simp only [indexTransfers, List.mem_cons]
      right
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- The transfers of `indexTransfers r k cs` stand at distinct steps. -/
theorem stepsUnique_indexTransfers (r : I) (k : ℕ) (cs : List {c : I // r ≠ c}) :
    StepsUnique (indexTransfers r k cs) := by
  induction cs generalizing k with
  | nil => simp [StepsUnique, indexTransfers]
  | cons c cs ih =>
    intro a ha b hb e
    simp only [indexTransfers, List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · have := (mem_indexTransfers hb).2.1; simp at e; omega
    · have := (mem_indexTransfers ha).2.1; simp at e; omega
    · exact ih (k + 1) a ha b hb e

section Preorder

variable [Preorder I]

/-- The transfers of the selection are admitted when every consumer chain lies down the
preorder from the chain of the `TopK`. -/
theorem allowed_indexTransfers (r : I) (k : ℕ) (cs : List {c : I // r ≠ c})
    (hle : ∀ c ∈ cs, r ≤ c.1) : Allowed (indexTransfers r k cs) := by
  refine ⟨stepsUnique_indexTransfers r k cs, fun x hx => ?_⟩
  obtain ⟨h1, -, c, hc, h3⟩ := mem_indexTransfers hx
  rw [h1, h3]
  exact hle c hc

/-- The transfers of the selection have a schedule when the phases share their
directions. -/
theorem schedulable_indexTransfers {d : I → CovariantOrContravariant}
    (hd : PhasesShareDirection d) (r : I) (k : ℕ) (cs : List {c : I // r ≠ c})
    (hle : ∀ c ∈ cs, r ≤ c.1) : Schedulable d (indexTransfers r k cs) :=
  schedulable_of_allowed hd (allowed_indexTransfers r k cs hle)

end Preorder

/-- A corollary of `Before.transfer_orders_steps` for the `i`-th transfer of
`indexTransfers r k cs`. In every schedule of an expression holding those transfers, the step
`k₀` that the chain `r` runs before the drop to the `i`-th consumer runs before every step
`k'` that the consumer chain runs after the grab. The statement mentions no `TopK`. It is
named after the `TopK` because the `TopK` is the step of `r` that writes the selection, and it
holds for any step of `r` before the drop. -/
theorem topK_runs_before_consumer {d : I → CovariantOrContravariant} {r : I} {k : ℕ}
    {cs : List {c : I // r ≠ c}} {ts : List (StepTransfer I)}
    (hts : indexTransfers r k cs ⊆ ts) {α : Type*} [LinearOrder α] {time : I × ℕ → α}
    (ht : ∀ a b, Before d ts a b → time a < time b) (i : ℕ) (hi : i < cs.length)
    {k₀ k' : ℕ} (htopK : ChainBefore d r k₀ (k + i))
    (hconsumer : ChainBefore d cs[i].1 (k + i) k') :
    time (r, k₀) < time (cs[i].1, k') :=
  Before.transfer_orders_steps ht (x := ⟨k + i, r, cs[i].1, cs[i].2⟩)
    (hts (getElem_mem_indexTransfers r k cs i hi)) htopK hconsumer

namespace MultidirectionalTaped

open CategoryTheory MonoidalCategory FreeDirectedTapedCategory

universe z v u v' u'

variable [DecidableEq I] {C : I → Type u} [∀ i, Category.{v} (C i)]
  [∀ i, MonoidalCategory (C i)] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
variable (S : MultidirectionalData I C D)

/-- A corollary of `exists_schedulable_steps` and `Before.transfer_orders_steps`, for every
morphism of the multidirectional heterogeneous taped category whose preorder satisfies the
side condition `Ordered`. The morphism is a composite of steps, and the schedule of those
steps that `exists_schedulable_steps` provides runs, for every transfer, each step of the
source chain before the drop ahead of each step of the target chain after the grab. -/
theorem exists_steps_transfer_order (hS : S.Ordered) {X Y : MultidirectionalTaped S}
    (f : X ⟶ Y) :
    ∃ ss : Steps X Y, ss.hom = f ∧ ∃ (α : Type w) (_ : LinearOrder α) (time : I × ℕ → α),
      ∀ x ∈ stepTransfers S 0 ss, ∀ a b, ChainBefore S.direction x.source a x.step →
        ChainBefore S.direction x.target x.step b →
          time (x.source, a) < time (x.target, b) := by
  obtain ⟨ss, hss, -, α, _, time, ht⟩ := exists_schedulable_steps S hS f
  exact ⟨ss, hss, α, _, time, fun x hx a b ha hb => Before.transfer_orders_steps ht hx ha hb⟩

end MultidirectionalTaped

end LeanNCD
