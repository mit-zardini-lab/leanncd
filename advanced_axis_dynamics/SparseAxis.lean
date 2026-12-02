/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import advanced_axis_dynamics.UniversalUnit
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Sort
import Mathlib.Data.Fintype.EquivFin

/-!
# Sparse axes

the diagram library's vault note the project notes Axes.md` describes a `SparseAxis` as an
axis of extent `n` of which `k` positions hold a value, printed `k/n`. Which `k` positions
hold a value is decided per index of the degree, so the axis cannot name them. A `TopK`
produces the positions as an index array, and every operator that reads the sparse axis
afterwards reads the index array as a second operand. The sparse axis, the selection and the
consumers are models chosen after the diagram library's vault notes *Sparse Axes* and *The Universal Unit*,
and the paper has no definition of any of them.

`SparseAxis` states the object over an abstract type of axes. `Selection n k` is the index
array that names the active positions. `Selection.topK` computes one, `Selection.topK_isTopK`
shows that it holds the `k` largest scores, and `Selection.topK_antitone` shows that it lists
them in decreasing order of score. `Selection.scatter` writes a payload of `k` values onto the
`n` positions with the universal unit of `advanced_axis_dynamics/UniversalUnit.lean` at every
inactive position, and `Selection.gather` reads the `k` active positions back.
`Selection.scatter_gather` shows that gathering and scattering back masks the dense array.
`Consumer` is an operation that takes the selection as a second input beside its payload.

`Selection.exists_perm_of_scatter_eq` and `Selection.scatter_permute` show that a pair of a
selection and a payload determines the dense array exactly up to the order of the entries.
`Consumer.Equivariant.scatter_run` shows that a consumer whose result does not depend on
that order is an operation on the dense array, which is what makes the diagram library's compressed form
on `k/n` well defined. `Consumer.scatter_perPosition_gather` is the soundness of sparse
execution in `Type`, and `advanced_axis_dynamics/SparseLift.lean` states the naturality of a
lift in a cartesian monoidal category that this soundness instantiates.

the diagram library calls each of the `k` positions a slot. This file calls them entries, because a slot
is a place on the tape.
-/

namespace LeanNCD

/-- The size of an axis. The concrete `Axis` of `data_structure/` is expected to provide
one. -/
class AxisSize (Axis : Type*) where
  size : Axis → ℕ

/-- A sparse axis, the diagram library's `deepseek.data_structure.SparseAxis`, printed `k/n`. It is drawn
from a parent axis of extent `n = size parent`, and `activity` of its positions hold a value.
Which positions those are is not part of the object. A `Selection` carries them. -/
structure SparseAxis (Axis : Type*) [AxisSize Axis] where
  parent : Axis
  activity : ℕ
  activity_le : activity ≤ AxisSize.size parent

/-- The index array of a sparse axis: for each of `k` entries, the position of the parent
axis it came from. This is the `Nat(n)` wire on `k` that the diagram library's `TopK` emits in the
`WEIGHTS_SELECT` form. The positions are distinct. -/
structure Selection (n k : ℕ) where
  index : Fin k → Fin n
  injective : Function.Injective index

/-- Two selections are equal when their index arrays are. -/
@[ext] theorem Selection.ext {n k : ℕ} {s s' : Selection n k} (h : s.index = s'.index) :
    s = s' := by
  cases s; cases s'; cases h; rfl

/-- The selections that may populate a sparse axis. -/
abbrev SparseAxis.Population {Axis : Type*} [AxisSize Axis] (a : SparseAxis Axis) : Type :=
  Selection (AxisSize.size a.parent) a.activity

namespace Selection

variable {n k : ℕ} {α β γ : Type*}

/-- The active positions of the parent axis. -/
def population (s : Selection n k) : Finset (Fin n) :=
  Finset.univ.map ⟨s.index, s.injective⟩

/-- A selection of `k` entries has `k` active positions. -/
theorem card_population (s : Selection n k) : s.population.card = k := by
  simp [population]

/-- A position is active exactly when some entry reads it. -/
theorem mem_population (s : Selection n k) (i : Fin n) :
    i ∈ s.population ↔ ∃ j, s.index j = i := by
  simp [population]

/-- The entry that a position of the parent axis is held by, if it is active. -/
def entryAt (s : Selection n k) (i : Fin n) : Option (Fin k) :=
  (List.finRange k).find? (fun j => s.index j = i)

/-- The position read by the entry `j` is held by `j`. -/
theorem entryAt_index (s : Selection n k) (j : Fin k) : s.entryAt (s.index j) = some j := by
  unfold entryAt
  cases h : (List.finRange k).find? (fun j' => s.index j' = s.index j) with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simp) (h j (List.mem_finRange j))
  | some j' =>
    have := List.find?_some h
    simp only [decide_eq_true_eq] at this
    rw [s.injective this]

/-- A position is held by no entry exactly when it is inactive. -/
theorem entryAt_eq_none_iff (s : Selection n k) (i : Fin n) :
    s.entryAt i = none ↔ i ∉ s.population := by
  rw [entryAt, List.find?_eq_none, mem_population]
  simp

/-- The dense array of a sparse payload: each active position holds the value of its entry
and every other position holds the universal unit. -/
def scatter (s : Selection n k) (p : Fin k → α) : Fin n → WithUnit α :=
  fun i => (s.entryAt i).map p

/-- the diagram library's `IndexSelect`, read at every entry: entry `j` reads position `index j`. -/
def gather (s : Selection n k) (x : Fin n → β) : Fin k → β := x ∘ s.index

/-- Reading the active positions back returns the payload. -/
theorem gather_scatter (s : Selection n k) (p : Fin k → α) :
    s.gather (s.scatter p) = fun j => WithUnit.value (p j) := by
  funext j
  simp [gather, scatter, entryAt_index, WithUnit.value]

/-- A position holds the universal unit exactly when the selection leaves it inactive. -/
theorem scatter_eq_unit_iff (s : Selection n k) (p : Fin k → α) (i : Fin n) :
    s.scatter p i = WithUnit.unit ↔ i ∉ s.population := by
  rw [← entryAt_eq_none_iff, scatter, WithUnit.unit, Option.map_eq_none_iff]

/-- An elementwise operation that preserves the universal unit commutes with the scatter.
Applying it to the payload of `k` values computes the dense result on `n` positions. -/
theorem pointwise_scatter (s : Selection n k) (f : α → β) (p : Fin k → α) :
    (fun i => WithUnit.pointwise f (s.scatter p i)) = s.scatter (f ∘ p) := by
  funext i
  simp [scatter, WithUnit.pointwise, Option.map_map]

/-- A sum over the parent axis that reads the universal unit as `0` equals the sum over the
payload. -/
theorem sum_scatter {M : Type*} [AddCommMonoid M] (s : Selection n k) (p : Fin k → M) :
    ∑ i, WithUnit.fill 0 (s.scatter p i) = ∑ j, p j := by
  rw [← Finset.sum_subset (Finset.subset_univ s.population)]
  · rw [population, Finset.sum_map]
    simp [scatter, entryAt_index, WithUnit.fill]
  · intro i _ hi
    rw [← scatter_eq_unit_iff s p] at hi
    rw [hi]
    rfl

/-- A selection is an injection of the `k` entries into the `n` positions, a monomorphism
of Fin, the category of reindexings of `data_structure/FinReindexing.lean`. -/
def toEmbedding (s : Selection n k) : Fin k ↪ Fin n := ⟨s.index, s.injective⟩

/-- The selection given by an injection of the entries into the positions. -/
def ofEmbedding (φ : Fin k ↪ Fin n) : Selection n k := ⟨φ, φ.injective⟩

@[simp] theorem ofEmbedding_toEmbedding (s : Selection n k) : ofEmbedding s.toEmbedding = s :=
  rfl

@[simp] theorem toEmbedding_ofEmbedding (φ : Fin k ↪ Fin n) : (ofEmbedding φ).toEmbedding = φ :=
  rfl

/-- The dense array `x` with every inactive position replaced by the universal unit. -/
def mask (s : Selection n k) (x : Fin n → α) : Fin n → WithUnit α :=
  fun i => if i ∈ s.population then WithUnit.value (x i) else WithUnit.unit

/-- Gathering the active positions and scattering them back masks the dense array: the
active positions keep their values and the others hold the universal unit. The scatter
needs the unit, since an inactive position has no entry to read. -/
theorem scatter_gather (s : Selection n k) (x : Fin n → α) :
    s.scatter (s.gather x) = s.mask x := by
  funext i
  by_cases hi : i ∈ s.population
  · obtain ⟨j, rfl⟩ := (mem_population s i).1 hi
    simp [scatter, gather, mask, entryAt_index, WithUnit.value, hi]
  · rw [(scatter_eq_unit_iff _ _ i).2 hi]
    simp [mask, hi]

/-- The selection with its entries permuted. -/
def permute (s : Selection n k) (σ : Equiv.Perm (Fin k)) : Selection n k where
  index := s.index ∘ σ
  injective := s.injective.comp σ.injective

/-- Permuting the entries of the selection and of the payload together leaves the dense
array unchanged. The pair of a payload and a selection therefore determines the dense array
only up to the order of the entries. -/
theorem scatter_permute (s : Selection n k) (σ : Equiv.Perm (Fin k)) (p : Fin k → α) :
    (s.permute σ).scatter (p ∘ σ) = s.scatter p := by
  funext i
  by_cases hi : i ∈ s.population
  · obtain ⟨j, rfl⟩ := (mem_population s i).1 hi
    have hσ : (s.permute σ).index (σ.symm j) = s.index j := by simp [permute]
    rw [← hσ]
    simp only [scatter, entryAt_index]
    rw [hσ, entryAt_index]
    simp
  · have hp : i ∉ (s.permute σ).population := by
      simp only [mem_population, permute, Function.comp_apply, not_exists] at hi ⊢
      exact fun j => hi (σ j)
    rw [(scatter_eq_unit_iff _ _ i).2 hp, (scatter_eq_unit_iff _ _ i).2 hi]

/-- Two pairs of a selection and a payload with one dense array differ by a permutation of
the entries. With `scatter_permute`, this states that the diagram library's isomorphism
$[\mathbb{R}, k/n] \cong [\mathbb{R}, k] \otimes [\mathrm{Nat}(n), k]$ holds up to the order of
the entries. -/
theorem exists_perm_of_scatter_eq (s s' : Selection n k) (p p' : Fin k → α)
    (h : s.scatter p = s'.scatter p') :
    ∃ σ : Equiv.Perm (Fin k), s' = s.permute σ ∧ p' = p ∘ σ := by
  have hmem : ∀ j', s'.index j' ∈ s.population := by
    intro j'
    by_contra hj
    have h1 := (scatter_eq_unit_iff s p (s'.index j')).2 hj
    rw [h] at h1
    have h2 := (scatter_eq_unit_iff s' p' (s'.index j')).1 h1
    exact h2 ((mem_population _ _).2 ⟨j', rfl⟩)
  choose f hf using fun j' => (mem_population s (s'.index j')).1 (hmem j')
  have hinj : Function.Injective f := fun a b hab => s'.injective (by rw [← hf a, ← hf b, hab])
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  refine ⟨σ, Selection.ext (funext fun j' => (hf j').symm), funext fun j' => ?_⟩
  have h3 := congrFun h (s'.index j')
  rw [← hf j'] at h3
  simp only [scatter, entryAt_index, Option.map_some] at h3
  rw [hf j', entryAt_index] at h3
  simpa [σ] using h3.symm

/-- The positions of the parent axis sorted by decreasing score, ties kept in their order. -/
private def sortedByScore {α : Type*} [LinearOrder α] (score : Fin n → α) : List (Fin n) :=
  (List.finRange n).mergeSort (fun i j => decide (score j ≤ score i))

private theorem length_sortedByScore {α : Type*} [LinearOrder α] (score : Fin n → α) :
    (sortedByScore score).length = n := by
  simp [sortedByScore]

private theorem pairwise_sortedByScore {α : Type*} [LinearOrder α] (score : Fin n → α) :
    (sortedByScore score).Pairwise (fun a b => score b ≤ score a) := by
  have h := List.pairwise_mergeSort (l := List.finRange n)
    (le := fun a b => decide (score b ≤ score a))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hbc hab)
    (fun a b => by simpa using le_total (score b) (score a))
  simpa [sortedByScore] using h

/-- The selection holding the scores' `k` largest values, in decreasing order of score.
the diagram library's `deepseek.TopK` in the `ONLY_SELECTION` form. `topK_isTopK` and `topK_antitone`
prove the two properties. -/
def topK {α : Type*} [LinearOrder α] (h : k ≤ n) (score : Fin n → α) : Selection n k where
  index j := (sortedByScore score)[j.val]'(by rw [length_sortedByScore]; omega)
  injective j j' hj := Fin.ext ((List.Nodup.getElem_inj_iff
    ((List.mergeSort_perm _ _).symm.nodup_iff.1 (List.nodup_finRange n))).1 hj)

/-- A selection holds the top `k` scores when no inactive position scores higher than an
active one. -/
def IsTopK {α : Type*} [LinearOrder α] (score : Fin n → α) (s : Selection n k) : Prop :=
  ∀ j, ∀ i ∉ s.population, score i ≤ score (s.index j)

/-- The selection of `topK` holds the top `k` scores. -/
theorem topK_isTopK {α : Type*} [LinearOrder α] (h : k ≤ n) (score : Fin n → α) :
    IsTopK score (topK h score) := by
  intro j i hi
  have hlen := length_sortedByScore score
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem (by simp [sortedByScore] : i ∈ sortedByScore score)
  have hkm : k ≤ m := by
    by_contra hlt
    exact hi ((mem_population _ _).2 ⟨⟨m, by omega⟩, rfl⟩)
  exact List.pairwise_iff_getElem.1 (pairwise_sortedByScore score) j.val m (by omega) hm
    (by omega)

/-- The selection of `topK` lists its entries in decreasing order of score: a later entry
scores at most as much as an earlier one. -/
theorem topK_antitone {α : Type*} [LinearOrder α] (h : k ≤ n) (score : Fin n → α) :
    Antitone (fun j => score ((topK h score).index j)) := by
  intro j j' hjj'
  rcases hjj'.lt_or_eq with hlt | rfl
  · have hlen := length_sortedByScore score
    exact List.pairwise_iff_getElem.1 (pairwise_sortedByScore score) j.val j'.val
      (by omega) (by omega) hlt
  · exact le_rfl

end Selection

/-- An operation that reads a sparse axis. It takes the selection as a second input beside
its payload of `k` values, as each `Linear`, `Select` and `Inject` in the diagram library's
`para/algebra/para_sparse_expansion.py` grabs the index the `TopK` dropped. -/
structure Consumer (n k : ℕ) (α β : Type*) where
  run : Selection n k → (Fin k → α) → (Fin k → β)

namespace Consumer

variable {n k : ℕ} {α β γ : Type*}

/-- Two consumers in sequence. The selection is copied to both. -/
def andThen (c₁ : Consumer n k α β) (c₂ : Consumer n k β γ) : Consumer n k α γ where
  run s := c₂.run s ∘ c₁.run s

/-- A consumer that applies, at each entry, the operation of the parent position the entry
came from. An expert `Linear` of a mixture of experts is one, with `op i` the expert `i`. -/
def perPosition (op : Fin n → α → β) : Consumer n k α β where
  run s p j := op (s.index j) (p j)

/-- A per-position consumer on the payload computes the dense per-position operation, which
preserves the universal unit at every inactive position. The selection is the information
the consumer needs to compute on `k` values where the dense operation computes on `n`. -/
theorem scatter_perPosition (op : Fin n → α → β) (s : Selection n k) (p : Fin k → α) :
    s.scatter ((perPosition op).run s p) =
      fun i => WithUnit.pointwise (op i) (s.scatter p i) := by
  funext i
  by_cases hi : i ∈ s.population
  · obtain ⟨j, rfl⟩ := (Selection.mem_population s i).1 hi
    simp [Selection.scatter, Selection.entryAt_index, perPosition, WithUnit.pointwise]
  · rw [(Selection.scatter_eq_unit_iff _ _ i).2 hi, (Selection.scatter_eq_unit_iff _ _ i).2 hi]
    rfl

/-- Two per-position consumers reading one selection equal one consumer that reads it once.
Copying the selection to each consumer therefore agrees with reading it a single time. -/
theorem perPosition_andThen (op₁ : Fin n → α → β) (op₂ : Fin n → β → γ) :
    (perPosition (k := k) op₁).andThen (perPosition op₂) =
      perPosition (fun i => op₂ i ∘ op₁ i) := rfl

/-- Two consumers in sequence, run on the selection of a `TopK`, run each consumer on that one
selection. The statement holds by the definition of `andThen`, which copies the selection. -/
theorem shared_topK {σ : Type*} [LinearOrder σ] (h : k ≤ n) (score : Fin n → σ)
    (c₁ : Consumer n k α β) (c₂ : Consumer n k β γ) (p : Fin k → α) :
    (c₁.andThen c₂).run (Selection.topK h score) p =
      c₂.run (Selection.topK h score) (c₁.run (Selection.topK h score) p) := rfl

/-- A consumer is equivariant when permuting its entries, in the selection and in the
payload together, permutes its result in the same way. -/
def Equivariant (c : Consumer n k α β) : Prop :=
  ∀ (s : Selection n k) (σ : Equiv.Perm (Fin k)) (p : Fin k → α),
    c.run (s.permute σ) (p ∘ σ) = c.run s p ∘ σ

/-- A per-position consumer is equivariant. -/
theorem perPosition_equivariant (op : Fin n → α → β) :
    (perPosition (k := k) op).Equivariant := fun _ _ _ => rfl

/-- Two equivariant consumers in sequence form an equivariant consumer. -/
theorem Equivariant.andThen {c₁ : Consumer n k α β} {c₂ : Consumer n k β γ}
    (h₁ : c₁.Equivariant) (h₂ : c₂.Equivariant) : (c₁.andThen c₂).Equivariant := by
  intro s σ p
  simp only [Consumer.andThen, Function.comp_def]
  have := h₁ s σ p
  simp only [Function.comp_def] at this
  rw [this]
  exact h₂ s σ _

/-- An equivariant consumer is an operation on the sparse axis itself: two pairs of a
selection and a payload with one dense array give results with one dense array. The
compressed form of the diagram library, one wire on `k/n`, is therefore well defined for exactly the
consumers whose result does not depend on the order of the entries. -/
theorem Equivariant.scatter_run {c : Consumer n k α β} (hc : c.Equivariant)
    {s s' : Selection n k} {p p' : Fin k → α} (h : s.scatter p = s'.scatter p') :
    s.scatter (c.run s p) = s'.scatter (c.run s' p') := by
  obtain ⟨σ, rfl, rfl⟩ := Selection.exists_perm_of_scatter_eq s s' p p' h
  rw [hc s σ p, Selection.scatter_permute]

/-- Running a per-position consumer on the gathered positions and scattering the result
equals running the dense per-position operation on every position and masking the
inactive ones with the universal unit. This is the soundness of sparse execution in
`Type`. -/
theorem scatter_perPosition_gather (op : Fin n → α → β) (s : Selection n k)
    (x : Fin n → α) :
    s.scatter ((perPosition op).run s (s.gather x)) = s.mask (fun i => op i (x i)) :=
  Selection.scatter_gather s (fun i => op i (x i))

end Consumer

end LeanNCD
