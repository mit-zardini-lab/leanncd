/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import graphs.data_structure.Hypergraph

/-!
# Transfers within an expression, in two readings

A value passed within an expression from the operator that writes it to the operators that
read it, such as the selection of a `TopK`, can be read in two ways.

In the first reading the expression is a term of a heterogeneous taped category (HTC), from
*Models are Morphisms* (the paper and the paper).
The value crosses by a transfer, one morphism of the term that the cut on the source chain
turns into a drop and the cut on each target chain into a grab. `TapedExpr` states the term as
a sequential list of steps, which is the interface this file needs from the taped syntax of
`para/`. The paper writes "Technically, as transfers are introduced in pairs, they always have
a reliable sequential order". `TapedExpr.transfer_infix` and `TapedExpr.scoped_transfer_iff`
state that order, and `TapedExpr.acyclic_glue` derives from it that the glued hypergraph is
acyclic.

In the second reading the expression is a family of partial hypergraphs, one per chain, which
name a slot and are connected by nothing else. the diagram library's
`para/algebra/para_sparse_expansion.py` produces this form, and `para/algebra/tie_tapes.py`
glues it. `glueCuts` glues such a family. `PartialGraphOrderGuarantee` is the guarantee that
checking each partial hypergraph for acyclicity on its own suffices, and
`not_partialGraphOrderGuarantee` refutes it: two acyclic partial hypergraphs can glue into a
cycle, so the partial-graph reading needs a global check of the glue.
`acyclic_glueCuts_of_wellScoped` shows that a family obtained by cutting a well-scoped taped
term glues into an acyclic hypergraph. `PartialGraphsAreCutsConjecture` states the converse up
to reordering the steps of each cut, and `graphs/processing/PartialGraphCuts.lean` proves it
as `PartialCuts.partialGraphsAreCuts`. Since the converse discards the order within each cut,
a partial graph is read there as the bag of steps of its chain.
-/

namespace LeanNCD

/-- The label of a hyperedge in a glued taped expression: a base morphism, a drop or a grab. -/
inductive TapeLabel (M : Type*) where
  | base (morphism : M)
  | drop
  | grab
  deriving DecidableEq, Repr

namespace TapeLabel

variable {M : Type*}

/-- The hyperedge of a drop of `node` into `slot`. It consumes the node and produces the
slot's node, which takes the slot's UID. -/
def dropEdge (slot node : UID) : HyperEdge (TapeLabel M) := ⟨slot, .drop, [node], [slot]⟩

/-- The hyperedge of a grab from `slot` into `node`. It takes the UID of the node it writes,
so two grabs of one slot are distinct hyperedges when they write distinct nodes. -/
def grabEdge (slot node : UID) : HyperEdge (TapeLabel M) := ⟨node, .grab, [slot], [node]⟩

/-- A base morphism as a hyperedge of the glued expression. -/
def baseEdge (e : HyperEdge M) : HyperEdge (TapeLabel M) := ⟨e.uid, .base e.label, e.dom, e.cod⟩

end TapeLabel

open TapeLabel

/-- A step of a taped term, which is either a base morphism on one chain or a transfer. The
transfer of `slot` drops `node` on the chain `source` and grabs it on each chain of `grabs`,
into the node given beside the chain. The paper's transfer $\tau^{P}_{s \to t}$ has one grab.
the diagram library's selection slot has one drop and one grab per consumer, so a transfer here takes a list
of grabs. -/
inductive TapedStep (M Chain : Type*) where
  | base (chain : Chain) (edge : HyperEdge M)
  | transfer (slot : UID) (source : Chain) (node : UID) (grabs : List (Chain × UID))

/-- A taped term, read as the sequential composite of its steps. This is the interface the
transfer readings need from the taped category of *Models are Morphisms*. The products of
the term are forgotten, which the glue also forgets. -/
abbrev TapedExpr (M Chain : Type*) := List (TapedStep M Chain)

/-- A step of a grab-drop expression on one chain, the image of a cut. -/
inductive GBStep (M : Type*) where
  | base (edge : HyperEdge M)
  | drop (slot node : UID)
  | grab (slot node : UID)

namespace GBStep

variable {M : Type*}

/-- The hyperedge of one grab-drop step in the glued hypergraph. -/
def glue : GBStep M → HyperEdge (TapeLabel M)
  | base e => baseEdge e
  | drop σ v => dropEdge σ v
  | grab σ w => grabEdge σ w

end GBStep

/-- The edge list is scoped by `avail`: each hyperedge consumes only nodes of `avail` or
nodes produced by hyperedges listed before it. -/
def Scoped {L : Type*} : List UID → List (HyperEdge L) → Prop
  | _, [] => True
  | avail, e :: es => (∀ v ∈ e.dom, v ∈ avail) ∧ Scoped (avail ++ e.cod) es

/-- Scoping is decidable, by checking the hyperedges in order. -/
instance decidableScoped {L : Type*} :
    ∀ (avail : List UID) (es : List (HyperEdge L)), Decidable (Scoped avail es)
  | _, [] => isTrue trivial
  | avail, e :: es =>
    haveI := decidableScoped (avail ++ e.cod) es
    inferInstanceAs (Decidable ((∀ v ∈ e.dom, v ∈ avail) ∧ Scoped (avail ++ e.cod) es))

/-- Two edge lists in sequence are scoped exactly when the first is scoped and the second is
scoped by the available nodes together with every node the first produces. -/
theorem scoped_append {L : Type*} (avail : List UID) (l₁ l₂ : List (HyperEdge L)) :
    Scoped avail (l₁ ++ l₂) ↔
      Scoped avail l₁ ∧ Scoped (avail ++ l₁.flatMap HyperEdge.cod) l₂ := by
  induction l₁ generalizing avail with
  | nil => simp [Scoped]
  | cons e l₁ ih =>
    simp only [List.cons_append, Scoped, ih, List.flatMap_cons, List.append_assoc]
    exact and_assoc.symm

/-- An edge list that is scoped, and in which no node is produced twice or both produced and
read from outside, is in a sequential order. -/
theorem sequential_of_scoped {L : Type*} (avail : List UID) (es : List (HyperEdge L))
    (hs : Scoped avail es) (hn : (avail ++ es.flatMap HyperEdge.cod).Nodup) :
    Hypergraph.Sequential es := by
  induction es generalizing avail with
  | nil => exact ⟨List.Pairwise.nil, by simp⟩
  | cons e es ih =>
    obtain ⟨hdom, hs⟩ := hs
    rw [List.flatMap_cons, ← List.append_assoc] at hn
    have hdisj := List.disjoint_of_nodup_append hn
    have hdisj' := List.disjoint_of_nodup_append (List.Nodup.of_append_left hn)
    obtain ⟨hpair, hself⟩ := ih _ hs hn
    refine ⟨List.Pairwise.cons ?_ hpair, ?_⟩
    · rintro b hb ⟨v, hvb, hve⟩
      exact hdisj (List.mem_append_left _ (hdom v hve)) (List.mem_flatMap.2 ⟨b, hb, hvb⟩)
    · intro c hc
      rcases List.mem_cons.1 hc with rfl | hc
      · rintro ⟨v, hvc, hvd⟩
        exact hdisj' (hdom v hvd) hvc
      · exact hself c hc

namespace TapedStep

variable {M Chain : Type*}

/-- The hyperedges of a step in the glued hypergraph. A transfer becomes its drop followed by
its grabs. -/
def glue : TapedStep M Chain → List (HyperEdge (TapeLabel M))
  | base _ e => [baseEdge e]
  | transfer σ _ v gs => dropEdge σ v :: gs.map (fun g => grabEdge σ g.2)

/-- The chains a step touches. -/
def chains : TapedStep M Chain → List Chain
  | base c _ => [c]
  | transfer _ s _ gs => s :: gs.map Prod.fst

/-- The cut of a step on chain `j`, after the paper's cut $\kappa_j$. A transfer becomes a
drop on its source chain and a grab on each target chain. When the source and a target are
the same chain the cut writes the drop before the grab. -/
def cut [DecidableEq Chain] (j : Chain) : TapedStep M Chain → List (GBStep M)
  | base c e => if c = j then [.base e] else []
  | transfer σ s v gs =>
    (if s = j then [.drop σ v] else []) ++ (gs.filter (fun g => g.1 = j)).map (fun g => .grab σ g.2)

end TapedStep

namespace TapedExpr

variable {M Chain : Type*}

/-- The glue of a taped term, after the paper's glue $\gamma$: the hypergraph of every base
morphism, with the slot of each transfer as a node produced by its drop and consumed by its
grabs. -/
def glue (e : TapedExpr M Chain) : Hypergraph (TapeLabel M) where
  edges := e.flatMap TapedStep.glue

/-- The cut of a taped term on chain `j`, a grab-drop expression. -/
def cut [DecidableEq Chain] (j : Chain) (e : TapedExpr M Chain) : List (GBStep M) :=
  e.flatMap (TapedStep.cut j)

/-- A taped term is well scoped when each step reads only nodes of `dom` or nodes written by
an earlier step, and no node is written twice or both written and read from outside. The
composite of a taped category satisfies this by construction. -/
def WellScoped (e : TapedExpr M Chain) (dom : List UID) : Prop :=
  Scoped dom e.glue.edges ∧ (dom ++ e.glue.produced).Nodup

instance (e : TapedExpr M Chain) (dom : List UID) : Decidable (e.WellScoped dom) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The glue of a well-scoped taped term is acyclic. -/
theorem acyclic_glue (e : TapedExpr M Chain) (dom : List UID) (h : e.WellScoped dom) :
    e.glue.Acyclic :=
  Hypergraph.acyclic_of_sequential _ (sequential_of_scoped dom _ h.1 h.2)

/-- The drop of a transfer and its grabs stand together, in that order, in the glued edge
list. This is the reliable sequential order of the paper's transfers. -/
theorem transfer_infix (e : TapedExpr M Chain) (σ : UID) (s : Chain) (v : UID)
    (gs : List (Chain × UID)) (h : TapedStep.transfer σ s v gs ∈ e) :
    (dropEdge σ v :: gs.map (fun g => grabEdge σ g.2)) <:+: e.glue.edges := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h
  refine ⟨l₁.flatMap TapedStep.glue, l₂.flatMap TapedStep.glue, ?_⟩
  simp [glue, TapedStep.glue]

private theorem scoped_grabs (σ : UID) (gs : List (Chain × UID)) (avail : List UID)
    (hσ : σ ∈ avail) :
    Scoped avail (gs.map (fun g => (grabEdge σ g.2 : HyperEdge (TapeLabel M)))) := by
  induction gs generalizing avail with
  | nil => trivial
  | cons g gs ih =>
    refine ⟨fun v hv => ?_, ih _ (List.mem_append_left _ hσ)⟩
    simp only [grabEdge, List.mem_singleton] at hv
    exact hv ▸ hσ

/-- A transfer is scoped exactly when the node it drops is available. Its grabs read the slot
its own drop has just written, so they never fail to be scoped. -/
theorem scoped_transfer_iff (avail : List UID) (σ : UID) (s : Chain) (v : UID)
    (gs : List (Chain × UID)) (rest : List (HyperEdge (TapeLabel M))) :
    Scoped avail ((TapedStep.transfer σ s v gs).glue ++ rest) ↔
      v ∈ avail ∧ Scoped (avail ++ σ :: gs.map Prod.snd) rest := by
  have hcod : (gs.map (fun g => (grabEdge σ g.2 : HyperEdge (TapeLabel M)))).flatMap
      HyperEdge.cod = gs.map Prod.snd := by
    induction gs with
    | nil => rfl
    | cons g gs ih => simpa [grabEdge] using ih
  simp only [TapedStep.glue, List.cons_append, Scoped, dropEdge, List.mem_singleton,
    forall_eq, scoped_append, hcod, List.append_assoc]
  constructor
  · rintro ⟨hv, _, hr⟩
    exact ⟨hv, hr⟩
  · rintro ⟨hv, hr⟩
    exact ⟨hv, scoped_grabs σ gs _ (List.mem_append_right _ (List.mem_singleton_self σ)), hr⟩

end TapedExpr

/-- The glue of a family of grab-drop expressions, one per chain of `chains`, joined along the
UIDs of their slots and nodes. This is the glue of the partial-graph reading, the diagram library's
`para/algebra/tie_tapes.py`. -/
def glueCuts {M Chain : Type*} (chains : List Chain) (cuts : Chain → List (GBStep M)) :
    Hypergraph (TapeLabel M) where
  edges := chains.flatMap (fun j => (cuts j).map GBStep.glue)

section Cuts

variable {M Chain : Type*} [DecidableEq Chain]

private theorem mem_step_glue_iff (st : TapedStep M Chain) (chains : List Chain)
    (hc : ∀ c ∈ st.chains, c ∈ chains) (x : HyperEdge (TapeLabel M)) :
    x ∈ st.glue ↔ ∃ j ∈ chains, x ∈ (st.cut j).map GBStep.glue := by
  cases st with
  | base c e =>
    simp only [TapedStep.glue, TapedStep.cut, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨c, hc c (by simp [TapedStep.chains]), by simp [GBStep.glue]⟩
    · rintro ⟨j, _, hx⟩
      split_ifs at hx <;> simp_all [GBStep.glue]
  | transfer σ s v gs =>
    simp only [TapedStep.glue, TapedStep.cut, List.mem_cons, List.mem_map, List.map_append,
      List.mem_append, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (rfl | ⟨g, hg, rfl⟩)
      · exact ⟨s, hc s (by simp [TapedStep.chains]), Or.inl (by simp [GBStep.glue])⟩
      · refine ⟨g.1, hc g.1 (by
          simp only [TapedStep.chains, List.mem_cons, List.mem_map]
          exact Or.inr ⟨g, hg, rfl⟩), Or.inr ?_⟩
        exact ⟨GBStep.grab σ g.2, ⟨g, ⟨hg, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨j, _, hx | ⟨y, ⟨g, ⟨hg, _⟩, rfl⟩, rfl⟩⟩
      · split_ifs at hx <;> simp_all [GBStep.glue]
      · exact Or.inr ⟨g, hg, rfl⟩

/-- Gluing the cuts of a taped term gives the hyperedges of the glue of the term. The paper's
worked example of the paper states this for one term. -/
theorem mem_glueCuts_iff (e : TapedExpr M Chain) (chains : List Chain)
    (hc : ∀ st ∈ e, ∀ c ∈ st.chains, c ∈ chains) (x : HyperEdge (TapeLabel M)) :
    x ∈ (glueCuts chains (fun j => e.cut j)).edges ↔ x ∈ e.glue.edges := by
  simp only [glueCuts, TapedExpr.glue, TapedExpr.cut, List.mem_flatMap, List.map_flatMap]
  constructor
  · rintro ⟨j, hj, st, hst, hx⟩
    exact ⟨st, hst, (mem_step_glue_iff st chains (hc st hst) x).2 ⟨j, hj, hx⟩⟩
  · rintro ⟨st, hst, hx⟩
    obtain ⟨j, hj, hx⟩ := (mem_step_glue_iff st chains (hc st hst) x).1 hx
    exact ⟨j, hj, st, hst, hx⟩

/-- The partial hypergraphs obtained by cutting a well-scoped taped term glue into an acyclic
hypergraph. The order guarantee of the first reading carries over to the cuts of a term. -/
theorem acyclic_glueCuts_of_wellScoped (e : TapedExpr M Chain) (dom : List UID)
    (chains : List Chain) (hc : ∀ st ∈ e, ∀ c ∈ st.chains, c ∈ chains)
    (h : e.WellScoped dom) : (glueCuts chains (fun j => e.cut j)).Acyclic :=
  (Hypergraph.acyclic_congr (mem_glueCuts_iff e chains hc)).2 (e.acyclic_glue dom h)

end Cuts

/-- The local-check guarantee of the partial-graph reading: any family of grab-drop
expressions, each acyclic on its own, whose glue gives each node one producer glues into an
acyclic hypergraph. Under this guarantee a check of each partial hypergraph would suffice.
`not_partialGraphOrderGuarantee` refutes it, so the partial-graph reading requires a global
check that the glue is acyclic. -/
def PartialGraphOrderGuarantee (M Chain : Type*) : Prop :=
  ∀ (chains : List Chain) (cuts : Chain → List (GBStep M)),
    (∀ j ∈ chains, (Hypergraph.mk [] [] ((cuts j).map GBStep.glue)).Acyclic) →
    (glueCuts chains cuts).OneProducer → (glueCuts chains cuts).Acyclic

/-- Two chains, each of which grabs a slot, computes, and drops into the slot the other grabs.
Each chain alone is acyclic, each node has one producer in the glue, and the glue is a cycle.
The partial-graph reading therefore loses the transfer-order guarantee of the taped reading.
The counterexample needs only two distinct chains and one label, so the guarantee fails for
every type of morphisms and every type of chains with two elements. One chain cannot give a
counterexample: a chain that grabs a slot and drops into it already holds the cycle. -/
theorem not_partialGraphOrderGuarantee_of_ne {M Chain : Type*} (m : M) (a b : Chain)
    (hab : a ≠ b) : ¬ PartialGraphOrderGuarantee M Chain := by
  classical
  intro hguarantee
  let ga : HyperEdge M := ⟨⟨50⟩, m, [⟨1⟩], [⟨2⟩]⟩
  let gb : HyperEdge M := ⟨⟨51⟩, m, [⟨3⟩], [⟨4⟩]⟩
  let ca : List (GBStep M) := [.grab ⟨100⟩ ⟨1⟩, .base ga, .drop ⟨101⟩ ⟨2⟩]
  let cb : List (GBStep M) := [.grab ⟨101⟩ ⟨3⟩, .base gb, .drop ⟨100⟩ ⟨4⟩]
  let cuts : Chain → List (GBStep M) := fun j => if j = a then ca else cb
  have hca : cuts a = ca := by simp [cuts]
  have hcb : cuts b = cb := by simp [cuts, Ne.symm hab]
  have hedges : (glueCuts [a, b] cuts).edges = (ca ++ cb).map GBStep.glue := by
    simp [glueCuts, hca, hcb]
  have hacyc := hguarantee [a, b] cuts
    (by
      intro j hj
      apply Hypergraph.acyclic_of_sequential
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · rw [hca]
        simp [Hypergraph.Sequential, HyperEdge.Feeds, GBStep.glue, TapeLabel.dropEdge,
          TapeLabel.grabEdge, TapeLabel.baseEdge, ga, ca]
      · rw [hcb]
        simp [Hypergraph.Sequential, HyperEdge.Feeds, GBStep.glue, TapeLabel.dropEdge,
          TapeLabel.grabEdge, TapeLabel.baseEdge, gb, cb])
    (by
      simp only [Hypergraph.OneProducer, Hypergraph.produced, hedges]
      simp [glueCuts, GBStep.glue, TapeLabel.dropEdge, TapeLabel.grabEdge, TapeLabel.baseEdge,
        ga, gb, ca, cb])
  let g := glueCuts [a, b] cuts
  have dep : ∀ x y : GBStep M, x ∈ ca ++ cb → y ∈ ca ++ cb →
      (∃ v ∈ x.glue.cod, v ∈ y.glue.dom) → Relation.TransGen g.Depends x.glue y.glue :=
    fun x y hx hy hf =>
    Relation.TransGen.single ⟨by simp only [g, hedges]; exact List.mem_map_of_mem hx,
      by simp only [g, hedges]; exact List.mem_map_of_mem hy, hf⟩
  apply hacyc (GBStep.glue (.drop (M := M) ⟨100⟩ ⟨4⟩))
  refine (dep _ (.grab ⟨100⟩ ⟨1⟩) (by simp [cb]) (by simp [ca])
    ⟨_, List.mem_singleton_self _, List.mem_singleton_self _⟩).trans ?_
  refine (dep _ (.base ga) (by simp [ca]) (by simp [ca])
    ⟨_, List.mem_singleton_self _, List.mem_singleton_self _⟩).trans ?_
  refine (dep _ (.drop ⟨101⟩ ⟨2⟩) (by simp [ca]) (by simp [ca])
    ⟨_, List.mem_singleton_self _, List.mem_singleton_self _⟩).trans ?_
  refine (dep _ (.grab ⟨101⟩ ⟨3⟩) (by simp [ca]) (by simp [cb])
    ⟨_, List.mem_singleton_self _, List.mem_singleton_self _⟩).trans ?_
  refine (dep _ (.base gb) (by simp [cb]) (by simp [cb])
    ⟨_, List.mem_singleton_self _, List.mem_singleton_self _⟩).trans ?_
  exact dep _ _ (by simp [cb]) (by simp [cb])
    ⟨_, List.mem_singleton_self _, List.mem_singleton_self _⟩

/-- The counterexample of `not_partialGraphOrderGuarantee_of_ne` with natural numbers for
the labels and the chains. -/
theorem not_partialGraphOrderGuarantee : ¬ PartialGraphOrderGuarantee ℕ ℕ :=
  not_partialGraphOrderGuarantee_of_ne 0 0 1 (by decide)

/-- A family of grab-drop expressions whose glue is acyclic, gives each node one producer,
reads from outside only the nodes of `dom`, and whose grabs read only slots that some drop
writes, is the family of cuts of a well-scoped taped term, up to reordering the steps of each
cut. The conclusion `(e.cut j).Perm (cuts j)` discards the order of the steps within each cut,
and no hypothesis asks that `cuts j` list its steps in an order consistent with the glue, so a
partial graph is read here as the bag of steps of its chain. The statement is proved as
`PartialCuts.partialGraphsAreCuts` in `graphs/processing/PartialGraphCuts.lean`, which orders
the steps of all the cuts by a topological sort of the glue and places the grabs of each slot
at its drop. The name keeps the word conjecture because the draft cites it.
`PartialCuts.PartialGraphsAreCutsInOrder` states the version that keeps the order of each
cut. -/
def PartialGraphsAreCutsConjecture (M Chain : Type*) [DecidableEq Chain] : Prop :=
  ∀ (chains : List Chain) (cuts : Chain → List (GBStep M)) (dom : List UID),
    chains.Nodup →
    (dom ++ (glueCuts chains cuts).produced).Nodup →
    (∀ v ∈ (glueCuts chains cuts).consumed, v ∈ dom ∨ v ∈ (glueCuts chains cuts).produced) →
    (∀ j ∈ chains, ∀ σ w, GBStep.grab σ w ∈ cuts j →
      ∃ i ∈ chains, ∃ v, GBStep.drop σ v ∈ cuts i) →
    (glueCuts chains cuts).Acyclic →
    ∃ e : TapedExpr M Chain, e.WellScoped dom ∧ (∀ st ∈ e, ∀ c ∈ st.chains, c ∈ chains) ∧
      ∀ j ∈ chains, (e.cut j).Perm (cuts j)

end LeanNCD
