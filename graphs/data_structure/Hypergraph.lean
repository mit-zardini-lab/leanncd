/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import data_structure.UID
import Mathlib.Logic.Relation
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Dedup

/-!
# Hypergraphs

*Models are Morphisms* (the paper, subsection "Hypergraph
Representation") turns the connections of an expression into nodes. Each node has a single
producer and any number of consumers. A hypergraph is then a collection of morphisms and
nodes, with every node named by a UID. the diagram library's counterpart is
`graphs/data_structure/Hypergraph.py`, where a wire is a `HypergraphObject` identified by its
uid and a `HypergraphRoot` wraps one morphism.

`HyperEdge` is a morphism of the hypergraph with the nodes it consumes and the nodes it
produces. `Hypergraph` is a list of hyperedges with a domain and a codomain. `OneProducer`
states that each node has at most one producer. `Acyclic` states that no hyperedge depends on
its own output. `glue` joins two hypergraphs along the nodes whose UIDs they share.

Gluing two acyclic hypergraphs can produce a cycle, as `glue_can_create_cycle` shows.
`acyclic_glue` and `acyclic_of_preorder` state conditions under which the glued hypergraph is
acyclic: a preorder on the parts along which every shared node is produced before it is
consumed.
-/

namespace LeanNCD

/-- A morphism of a hypergraph, the diagram library's `HypergraphRoot`. `label` is the morphism it wraps,
`dom` the nodes it consumes and `cod` the nodes it produces. -/
structure HyperEdge (M : Type*) where
  uid : UID
  label : M
  dom : List UID
  cod : List UID
  deriving DecidableEq, Repr

namespace HyperEdge

variable {M : Type*}

/-- `a` feeds `b` when a node that `a` produces is a node that `b` consumes. -/
def Feeds (a b : HyperEdge M) : Prop := ∃ v ∈ a.cod, v ∈ b.dom

instance (a b : HyperEdge M) : Decidable (a.Feeds b) :=
  inferInstanceAs (Decidable (∃ v ∈ a.cod, v ∈ b.dom))

end HyperEdge

/-- A hypergraph of morphisms and nodes, the diagram library's `Multigraph` with its subgraphs flattened.
`dom` lists the nodes the hypergraph reads from outside and `cod` the nodes it hands out. -/
structure Hypergraph (M : Type*) where
  dom : List UID := []
  cod : List UID := []
  edges : List (HyperEdge M)
  deriving Repr

namespace Hypergraph

variable {M : Type*}

/-- The hyperedges producing the node `v`. -/
def producers (g : Hypergraph M) (v : UID) : List (HyperEdge M) :=
  g.edges.filter (fun e => v ∈ e.cod)

/-- The hyperedges consuming the node `v`. -/
def consumers (g : Hypergraph M) (v : UID) : List (HyperEdge M) :=
  g.edges.filter (fun e => v ∈ e.dom)

/-- Every node some hyperedge produces, with repetition. -/
def produced (g : Hypergraph M) : List UID := g.edges.flatMap HyperEdge.cod

/-- Every node some hyperedge consumes, with repetition. -/
def consumed (g : Hypergraph M) : List UID := g.edges.flatMap HyperEdge.dom

/-- Each node has at most one producer, counting the domain as the producer of its nodes.
This is the paper's "Each node has a single producer". -/
def OneProducer (g : Hypergraph M) : Prop := (g.dom ++ g.produced).Nodup

instance (g : Hypergraph M) : Decidable g.OneProducer :=
  inferInstanceAs (Decidable (List.Nodup _))

/-- A node is copied when it has more than one consumer. -/
def IsCopied (g : Hypergraph M) (v : UID) : Prop := 2 ≤ (g.consumers v).length

instance (g : Hypergraph M) (v : UID) : Decidable (g.IsCopied v) :=
  inferInstanceAs (Decidable (2 ≤ _))

/-- The nodes consumed in the hypergraph that nothing in it produces and that its domain does
not list. A hypergraph with a dangling node is a partial hypergraph, whose producer of that
node is elsewhere. -/
def dangling (g : Hypergraph M) : List UID :=
  (g.consumed.filter (fun v => v ∉ g.produced ∧ v ∉ g.dom)).dedup

/-- The dependency between two hyperedges of the hypergraph. -/
def Depends (g : Hypergraph M) (a b : HyperEdge M) : Prop :=
  a ∈ g.edges ∧ b ∈ g.edges ∧ a.Feeds b

instance [DecidableEq M] (g : Hypergraph M) (a b : HyperEdge M) : Decidable (g.Depends a b) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- No hyperedge depends, through any chain of dependencies, on its own output. -/
def Acyclic (g : Hypergraph M) : Prop := ∀ a, ¬ Relation.TransGen g.Depends a a

/-- Acyclicity reads only which hyperedges the hypergraph holds, so it is unchanged by
reordering or repeating them. -/
theorem acyclic_congr {g h : Hypergraph M} (hmem : ∀ e, e ∈ g.edges ↔ e ∈ h.edges) :
    g.Acyclic ↔ h.Acyclic := by
  have : g.Depends = h.Depends := by
    funext a b
    simp [Depends, hmem]
  simp [Acyclic, this]

/-- The edge list is in a sequential order: no hyperedge is fed by itself or by a hyperedge
listed after it. A composite of morphisms lists its hyperedges in this order. -/
def Sequential (es : List (HyperEdge M)) : Prop :=
  es.Pairwise (fun a b => ¬ b.Feeds a) ∧ ∀ e ∈ es, ¬ e.Feeds e

instance (es : List (HyperEdge M)) : Decidable (Sequential es) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem transGen_cons {e : HyperEdge M} {es : List (HyperEdge M)}
    (hseq : Sequential (e :: es)) {a b : HyperEdge M}
    (h : Relation.TransGen (Hypergraph.Depends ⟨[], [], e :: es⟩) a b) :
    b ≠ e ∧ (a = e ∨ Relation.TransGen (Hypergraph.Depends ⟨[], [], es⟩) a b) := by
  obtain ⟨hpair, hself⟩ := hseq
  rw [List.pairwise_cons] at hpair
  have notFed : ∀ c ∈ e :: es, ¬ c.Feeds e := by
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact hself c (by simp)
    · exact hpair.1 c hc
  have inTail : ∀ c ∈ e :: es, c ≠ e → c ∈ es := fun c hc hne =>
    (List.mem_cons.1 hc).resolve_left hne
  induction h with
  | single hab =>
    obtain ⟨ha, hb, hf⟩ := hab
    have hbe : _ ≠ e := fun hbe => notFed _ ha (hbe ▸ hf)
    refine ⟨hbe, ?_⟩
    by_cases hae : a = e
    · exact Or.inl hae
    · exact Or.inr (Relation.TransGen.single ⟨inTail _ ha hae, inTail _ hb hbe, hf⟩)
  | tail _ hcb ih =>
    obtain ⟨hc, hb, hf⟩ := hcb
    obtain ⟨hce, ih⟩ := ih
    have hbe : _ ≠ e := fun hbe => notFed _ hc (hbe ▸ hf)
    refine ⟨hbe, ?_⟩
    have step : Hypergraph.Depends ⟨[], [], es⟩ _ _ := ⟨inTail _ hc hce, inTail _ hb hbe, hf⟩
    rcases ih with hae | ih
    · exact Or.inl hae
    · exact Or.inr (ih.tail step)

/-- A hypergraph whose edge list is in a sequential order is acyclic. -/
theorem acyclic_of_sequential (g : Hypergraph M) (h : Sequential g.edges) : g.Acyclic := by
  obtain ⟨dom, cod, es⟩ := g
  change Hypergraph.Acyclic ⟨[], [], es⟩
  simp only at h
  induction es with
  | nil =>
    intro a ha
    cases ha with
    | single hd => exact absurd hd.1 (by simp)
    | tail _ hd => exact absurd hd.1 (by simp)
  | cons e es ih =>
    intro a ha
    obtain ⟨hae, hrest⟩ := transGen_cons h ha
    rcases hrest with rfl | hrest
    · exact hae rfl
    · exact ih ⟨(List.pairwise_cons.1 h.1).2, fun c hc => h.2 c (by simp [hc])⟩ a hrest

/-- The hypergraph joining `g` and `h` along the nodes whose UIDs they share. A node of
`h`'s domain that `g` produces is no longer read from outside. -/
def glue (g h : Hypergraph M) : Hypergraph M where
  dom := g.dom ++ h.dom.filter (fun v => v ∉ g.produced)
  cod := g.cod ++ h.cod
  edges := g.edges ++ h.edges

/-- No hyperedge of `h` feeds a hyperedge of `g`. Every node the two share is produced in `g`
before it is consumed in `h`, or is not produced in either. -/
def NoBackFeed (g h : Hypergraph M) : Prop := ∀ b ∈ h.edges, ∀ a ∈ g.edges, ¬ b.Feeds a

/-- Gluing two acyclic hypergraphs is acyclic when no hyperedge of the second feeds a
hyperedge of the first. -/
theorem acyclic_glue {g h : Hypergraph M} (hg : g.Acyclic) (hh : h.Acyclic)
    (hback : NoBackFeed g h) : (glue g h).Acyclic := by
  have claim : ∀ a b, Relation.TransGen (glue g h).Depends a b →
      (a ∈ h.edges → Relation.TransGen h.Depends a b) ∧
      (b ∉ h.edges → Relation.TransGen g.Depends a b) := by
    intro a b hab
    induction hab with
    | single hab =>
      obtain ⟨ha, hb, hf⟩ := hab
      simp only [glue, List.mem_append] at ha hb
      refine ⟨fun hah => ?_, fun hbh => ?_⟩
      · have hbh : _ ∈ h.edges := hb.resolve_left fun hbg => hback _ hah _ hbg hf
        exact Relation.TransGen.single ⟨hah, hbh, hf⟩
      · have hbg := hb.resolve_right hbh
        have hag : a ∈ g.edges := ha.resolve_right fun hah => hback _ hah _ hbg hf
        exact Relation.TransGen.single ⟨hag, hbg, hf⟩
    | @tail c d _ hcb ih =>
      obtain ⟨hc, hb, hf⟩ := hcb
      simp only [glue, List.mem_append] at hc hb
      refine ⟨fun hah => ?_, fun hbh => ?_⟩
      · have ih := ih.1 hah
        have hch : c ∈ h.edges := by
          obtain ⟨_, _, hd⟩ := Relation.TransGen.tail'_iff.1 ih
          exact hd.2.1
        have hbh : _ ∈ h.edges := hb.resolve_left fun hbg => hback _ hch _ hbg hf
        exact ih.tail ⟨hch, hbh, hf⟩
      · have hbg := hb.resolve_right hbh
        have hch : _ ∉ h.edges := fun hch => hback _ hch _ hbg hf
        exact (ih.2 hch).tail ⟨hc.resolve_right hch, hbg, hf⟩
  intro a ha
  by_cases hah : a ∈ h.edges
  · exact hh a ((claim a a ha).1 hah)
  · exact hg a ((claim a a ha).2 hah)

/-- The glue of a list of parts, in order. -/
def glueAll : List (Hypergraph M) → Hypergraph M
  | [] => ⟨[], [], []⟩
  | g :: gs => glue g (glueAll gs)

/-- The hyperedges of the glue of a list of parts are those of the parts, in order. -/
theorem edges_glueAll (gs : List (Hypergraph M)) :
    (glueAll gs).edges = gs.flatMap Hypergraph.edges := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [glueAll, glue, ih]

/-- Gluing a list of acyclic parts is acyclic when no part feeds a part listed before it. -/
theorem acyclic_glueAll (gs : List (Hypergraph M)) (hacyc : ∀ g ∈ gs, g.Acyclic)
    (hback : gs.Pairwise NoBackFeed) : (glueAll gs).Acyclic := by
  induction gs with
  | nil =>
    intro a ha
    cases ha with
    | single hd => exact absurd hd.1 (by simp [glueAll])
    | tail _ hd => exact absurd hd.1 (by simp [glueAll])
  | cons g gs ih =>
    rw [List.pairwise_cons] at hback
    refine acyclic_glue (hacyc g (by simp)) (ih (fun g hg => hacyc g (by simp [hg])) hback.2)
      ?_
    intro b hb a ha
    rw [edges_glueAll, List.mem_flatMap] at hb
    obtain ⟨g', hg', hb⟩ := hb
    exact hback.1 g' hg' b hb a ha

/-- The edges of the hypergraph that satisfy `S`, with the dependencies among them. -/
def DependsWithin (g : Hypergraph M) (S : HyperEdge M → Prop) (a b : HyperEdge M) : Prop :=
  g.Depends a b ∧ S a ∧ S b

/-- The preorder condition. Each hyperedge is assigned to a part, a dependency either stays in
one part or goes to a strictly later part, and each part is acyclic on its own. The
hypergraph is then acyclic. The multidirectional taped category of *Models are Morphisms*
(the paper) uses a preorder on its chains in this way. -/
theorem acyclic_of_preorder {I : Type*} [Preorder I] (g : Hypergraph M)
    (part : HyperEdge M → I)
    (hstep : ∀ a b, g.Depends a b → part a = part b ∨ part a < part b)
    (hpart : ∀ i a, ¬ Relation.TransGen (g.DependsWithin (fun e => part e = i)) a a) :
    g.Acyclic := by
  have claim : ∀ a b, Relation.TransGen g.Depends a b →
      part a < part b ∨
        (part a = part b ∧
          Relation.TransGen (g.DependsWithin (fun e => part e = part a)) a b) := by
    intro a b hab
    induction hab with
    | single hab =>
      rcases hstep _ _ hab with heq | hlt
      · exact Or.inr ⟨heq, Relation.TransGen.single ⟨hab, rfl, heq.symm⟩⟩
      · exact Or.inl hlt
    | tail _ hcb ih =>
      rcases hstep _ _ hcb with heq | hlt
      · rcases ih with hlt' | ⟨heq', hw⟩
        · exact Or.inl (lt_of_lt_of_eq hlt' heq)
        · exact Or.inr ⟨heq'.trans heq, hw.tail ⟨hcb, heq'.symm, (heq'.trans heq).symm⟩⟩
      · rcases ih with hlt' | ⟨heq', _⟩
        · exact Or.inl (lt_trans hlt' hlt)
        · exact Or.inl (lt_of_eq_of_lt heq' hlt)
  intro a ha
  rcases claim a a ha with hlt | ⟨_, hw⟩
  · exact lt_irrefl _ hlt
  · exact hpart _ a hw

/-- Gluing two acyclic partial hypergraphs can create a cycle. The first consumes `β` and
produces `α`, the second consumes `α` and produces `β`, and each node has one producer in
the glue. -/
theorem glue_can_create_cycle :
    ∃ g h : Hypergraph Unit, g.Acyclic ∧ h.Acyclic ∧ (glue g h).OneProducer ∧
      ¬ (glue g h).Acyclic := by
  let f : HyperEdge Unit := ⟨⟨0⟩, (), [⟨11⟩], [⟨10⟩]⟩
  let e : HyperEdge Unit := ⟨⟨1⟩, (), [⟨10⟩], [⟨11⟩]⟩
  refine ⟨⟨[], [], [f]⟩, ⟨[], [], [e]⟩, acyclic_of_sequential _ (by decide),
    acyclic_of_sequential _ (by decide), by decide, fun hacyc => hacyc f ?_⟩
  have hfe : (glue ⟨[], [], [f]⟩ ⟨[], [], [e]⟩).Depends f e := by
    refine ⟨by simp [glue], by simp [glue], ?_⟩
    exact ⟨⟨10⟩, by simp [f], by simp [e]⟩
  have hef : (glue ⟨[], [], [f]⟩ ⟨[], [], [e]⟩).Depends e f := by
    refine ⟨by simp [glue], by simp [glue], ?_⟩
    exact ⟨⟨11⟩, by simp [e], by simp [f]⟩
  exact (Relation.TransGen.single hfe).tail hef

end Hypergraph

end LeanNCD
