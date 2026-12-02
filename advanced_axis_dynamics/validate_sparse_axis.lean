/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import advanced_axis_dynamics.SparseAxis
import advanced_axis_dynamics.SparseLift
import graphs.processing.PartialGraphCuts
import graphs.processing.IndexTransfer
import Mathlib.Data.Fin.VecNotation

/-!
# Checks of sparse axes, the universal unit and the two readings of a transfer

The checks follow one layer of a mixture of experts, as the diagram library's vault note
the project notes Axes.md` writes it: a router scores four experts, a `TopK`
keeps two, and every expert projection after it reads the selection. The checks cover the
selection and the universal unit, the soundness of sparse execution, the order guarantee of
the taped reading, and the cuts of a family of partial graphs. The sparse axis, the
universal unit, the selection and the consumers are models chosen after the diagram library's vault notes
*Sparse Axes* and *The Universal Unit*, and the paper has no definition of any of them.
-/

set_option linter.hashCommand false

namespace LeanNCD.ValidateSparseAxis

open LeanNCD CategoryTheory MonoidalCategory

def scores : Fin 4 → ℕ := ![3, 7, 1, 5]

def selection : Selection 4 2 := Selection.topK (by decide) scores

#guard selection.index 0 = 1
#guard selection.index 1 = 3
#guard selection.population = {1, 3}

def payload : Fin 2 → ℕ := ![70, 50]

#guard (List.finRange 4).map (selection.scatter payload) = [none, some 70, none, some 50]
#guard selection.gather (selection.scatter payload) 0 = some 70
#guard selection.gather (selection.scatter payload) 1 = some 50
#guard (∑ i, WithUnit.fill 0 (selection.scatter payload i)) = 120

example : Selection.IsTopK scores selection := Selection.topK_isTopK _ _

#guard decide (scores (selection.index 1) ≤ scores (selection.index 0))

example : scores (selection.index 1) ≤ scores (selection.index 0) :=
  Selection.topK_antitone _ _ (by decide)

def expertScale : Fin 4 → ℕ → ℕ := fun i x => (i.val + 1) * x

def expertOutput : Fin 2 → ℕ := (Consumer.perPosition expertScale).run selection payload

#guard (List.finRange 4).map (selection.scatter expertOutput) =
  [none, some 140, none, some 200]

#guard (FoldOperation.sum ℕ).fold [some 2, none, some 3] = 5
#guard WithUnit.pointwise₂ (· * ·) (WithUnit.value (2 : ℕ)) (WithUnit.value 3) = some 6
#guard WithUnit.pointwise₂ (· * ·) (WithUnit.value (2 : ℕ)) WithUnit.unit = none
#guard (FoldOperation.max ℕ).fold [some ((2 : ℕ) : WithBot ℕ), none, some ((3 : ℕ) : WithBot ℕ)] =
  ((3 : ℕ) : WithBot ℕ)

def x : UID := ⟨10⟩
def routerScores : UID := ⟨11⟩
def gateValues : UID := ⟨12⟩
def selectionNode : UID := ⟨13⟩
def hidden : UID := ⟨17⟩
def expertOut : UID := ⟨18⟩
def combined : UID := ⟨19⟩
def gradient : UID := ⟨20⟩
def selectionSlot : UID := ⟨90⟩

/-- The tied form, with the selection on a node that the `TopK` produces and three
operators consume. -/
def tiedLayer : Hypergraph String where
  dom := [x]
  edges :=
    [ ⟨⟨1⟩, "Linear<L>", [x], [routerScores]⟩,
      ⟨⟨2⟩, "TopK", [routerScores], [gateValues, selectionNode]⟩,
      ⟨⟨3⟩, "Linear<W_in>", [selectionNode, x], [hidden]⟩,
      ⟨⟨4⟩, "Linear<W_out>", [selectionNode, hidden], [expertOut]⟩,
      ⟨⟨5⟩, "Einops", [gateValues, expertOut], [combined]⟩,
      ⟨⟨6⟩, "Inject", [selectionNode, combined], [gradient]⟩ ]

#guard (tiedLayer.producers selectionNode).length = 1
#guard (tiedLayer.consumers selectionNode).length = 3
#guard decide (tiedLayer.IsCopied selectionNode)
#guard decide tiedLayer.OneProducer
#guard decide (Hypergraph.Sequential tiedLayer.edges)

example : tiedLayer.Acyclic := Hypergraph.acyclic_of_sequential _ (by decide)

/-- The same layer as a taped term on one chain. The `TopK` drops the selection into a slot
and each consumer grabs it into a node of its own. -/
def tapedLayer : TapedExpr String ℕ :=
  [ .base 0 ⟨⟨1⟩, "Linear<L>", [x], [routerScores]⟩,
    .base 0 ⟨⟨2⟩, "TopK", [routerScores], [gateValues, selectionNode]⟩,
    .transfer selectionSlot 0 selectionNode [(0, ⟨14⟩), (0, ⟨15⟩), (0, ⟨16⟩)],
    .base 0 ⟨⟨3⟩, "Linear<W_in>", [⟨14⟩, x], [hidden]⟩,
    .base 0 ⟨⟨4⟩, "Linear<W_out>", [⟨15⟩, hidden], [expertOut]⟩,
    .base 0 ⟨⟨5⟩, "Einops", [gateValues, expertOut], [combined]⟩,
    .base 0 ⟨⟨6⟩, "Inject", [⟨16⟩, combined], [gradient]⟩ ]

#guard decide (tapedLayer.WellScoped [x])
#guard (tapedLayer.glue.producers selectionSlot).length = 1
#guard (tapedLayer.glue.consumers selectionSlot).length = 3
#guard (tapedLayer.cut 0).length = 10

example : tapedLayer.glue.Acyclic := tapedLayer.acyclic_glue [x] (by decide)

/-- The transfer of the selection placed before the `TopK` that writes it, so that the
consumer grabs the selection before the `TopK` has produced it. The consumer `Linear` stands
after the transfer and reads the node the grab writes. The term is not well scoped, and its
only fault is that the transfer drops a node that no earlier step writes. -/
def grabBeforeDrop : TapedExpr String ℕ :=
  [ .transfer selectionSlot 0 selectionNode [(0, ⟨14⟩)],
    .base 0 ⟨⟨3⟩, "Linear<W_in>", [⟨14⟩, x], [hidden]⟩,
    .base 0 ⟨⟨2⟩, "TopK", [x], [selectionNode]⟩ ]

#guard !decide (grabBeforeDrop.WellScoped [x])
#guard decide (TapedExpr.WellScoped (grabBeforeDrop.rotateRight 1) [x])

def dense : Fin 4 → ℕ := ![10, 20, 30, 40]

#guard (List.finRange 4).map (selection.mask dense) = [none, some 20, none, some 40]
#guard (List.finRange 4).map (selection.scatter
    ((Consumer.perPosition expertScale).run selection (selection.gather dense))) =
  [none, some 40, none, some 160]

example : selection.scatter ((Consumer.perPosition expertScale).run selection
    (selection.gather dense)) = selection.mask (fun i => expertScale i (dense i)) :=
  Consumer.scatter_perPosition_gather _ _ _

def swapped : Selection 4 2 := selection.permute (Equiv.swap 0 1)

#guard swapped.index 0 = 3
#guard (List.finRange 4).map (swapped.scatter (payload ∘ Equiv.swap 0 1)) =
  (List.finRange 4).map (selection.scatter payload)

example : swapped.scatter ((Consumer.perPosition expertScale).run swapped
    (payload ∘ Equiv.swap 0 1)) = selection.scatter ((Consumer.perPosition expertScale).run
      selection payload) :=
  (Consumer.perPosition_equivariant expertScale).scatter_run (Selection.scatter_permute _ _ _)

def denseLift : (liftFunctor (Type) 4).obj ℕ := liftOfFun 4 dense

#guard (List.finRange 2).map (liftToFun 2 ℕ (reindex selection.index ℕ denseLift)) = [20, 40]

def expertWeights : (liftFunctor (Type) 4).obj ℕ := liftOfFun 4 ![1, 2, 3, 4]

def expert : ℕ ⊗ ℕ ⟶ ℕ := TypeCat.ofHom fun p => p.1 * p.2

#guard (List.finRange 2).map (liftToFun 2 ℕ
    ((zipBroadcast 4 ℕ ℕ ≫ lift 4 expert ≫ reindex selection.index ℕ) (expertWeights, 5))) =
  [10, 20]
#guard (List.finRange 2).map (liftToFun 2 ℕ
    (((reindex selection.index ℕ ▷ ℕ) ≫ zipBroadcast 2 ℕ ℕ ≫ lift 2 expert)
      (expertWeights, 5))) = [10, 20]

example : zipBroadcast 4 ℕ ℕ ≫ lift 4 expert ≫ reindex selection.index ℕ =
    (reindex selection.index ℕ ▷ ℕ) ≫ zipBroadcast 2 ℕ ℕ ≫ lift 2 expert :=
  sparse_experts_sound selection expert

/-- The selection of `topK` on `scores`, written out: positions `1` and `3`, which happen to
be in increasing order. -/
def ascending : Selection 4 2 := ⟨![1, 3], by decide⟩

#guard (List.finRange 2).map ascending.index = (List.finRange 2).map selection.index

theorem ascending_strictMono : StrictMono ascending.index := by decide

#guard (List.finRange 2).map (Thinning.ofStrictMono ascending.index ascending_strictMono).toFun =
  [1, 3]

example : (Thinning.ofStrictMono ascending.index ascending_strictMono).toFun = ascending.index :=
  Thinning.toFun_ofStrictMono _ _

example (f : ℕ ⟶ ℕ) :
    lift 4 f ≫ Thinning.reindexMono (Thinning.ofStrictMono ascending.index ascending_strictMono) ℕ =
      Thinning.reindexMono (Thinning.ofStrictMono ascending.index ascending_strictMono) ℕ ≫
        lift 2 f :=
  sparse_lift_sound_strictMono ascending ascending_strictMono f

/-- The selection passed from the chain `0` of the `TopK` to two consumer chains, `1` and
`2`, at the steps `3` and `4`. -/
def consumers : List {c : ℕ // 0 ≠ c} := [⟨1, by decide⟩, ⟨2, by decide⟩]

#guard (indexTransfers 0 3 consumers).map (fun x => (x.step, x.source, x.target)) =
  [(3, 0, 1), (4, 0, 2)]

example : Schedulable (fun _ : ℕ => CovariantOrContravariant.covariant)
    (indexTransfers 0 3 consumers) :=
  schedulable_indexTransfers (phasesShareDirection_of_constant fun _ _ => rfl) 0 3 consumers
    (by decide)

/-- In every schedule, the `TopK` at the step `1` of the chain `0` runs before the step `6`
of the second consumer chain. -/
example {α : Type} [LinearOrder α] (time : ℕ × ℕ → α)
    (ht : ∀ a b, Before (fun _ : ℕ => CovariantOrContravariant.covariant)
      (indexTransfers 0 3 consumers) a b → time a < time b) :
    time (0, 1) < time (2, 6) :=
  topK_runs_before_consumer (List.Subset.refl _) ht 1 (by decide)
    (by simp [ChainBefore]) (by simp [ChainBefore])

/-- The mixture of experts read as partial graphs: the chain `0` scores and selects and drops
the selection, and the chain `1` grabs it and runs the expert. -/
def routerCut : List (GBStep String) :=
  [ .base ⟨⟨1⟩, "Linear<L>", [x], [routerScores]⟩,
    .base ⟨⟨2⟩, "TopK", [routerScores], [gateValues, selectionNode]⟩,
    .drop selectionSlot selectionNode ]

def expertCut : List (GBStep String) :=
  [ .grab selectionSlot ⟨14⟩,
    .base ⟨⟨3⟩, "Linear<W_in>", [⟨14⟩, x], [hidden]⟩ ]

def moeCuts : ℕ → List (GBStep String) := fun j => if j = 0 then routerCut else expertCut

#guard decide (Scoped [x] (glueCuts [0, 1] moeCuts).edges)
#guard decide (([x] ++ (glueCuts [0, 1] moeCuts).produced).Nodup)

def moeInterleaving : List (PartialCuts.Occ String ℕ) := PartialCuts.tagged [0, 1] moeCuts

#guard (PartialCuts.assemble moeInterleaving).length = 4
#guard decide ((PartialCuts.assemble moeInterleaving).WellScoped [x])
#guard ((PartialCuts.assemble moeInterleaving).cut 1).map GBStep.glue = expertCut.map GBStep.glue

example : ∃ e : TapedExpr String ℕ, e.WellScoped [x] ∧
    (∀ st ∈ e, ∀ c ∈ st.chains, c ∈ [0, 1]) ∧ ∀ j ∈ [0, 1], (e.cut j).Perm (moeCuts j) :=
  PartialCuts.partialGraphsAreCuts_of_scoped_glue [0, 1] moeCuts [x] (by decide) (by decide)
    (by
      intro j hj σ w h
      refine ⟨0, by simp, selectionNode, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> simp [moeCuts, routerCut, expertCut] at h ⊢; simp [h])
    (by decide)

/-- The partial-graph reading of a mixture of experts with no order guarantee: the chain of
the `TopK` grabs a value that the expert chain computes from the selection. -/
example : ¬ PartialGraphOrderGuarantee String ℕ :=
  not_partialGraphOrderGuarantee_of_ne "TopK" 0 1 (by decide)

example : PartialGraphsAreCutsConjecture String ℕ := PartialCuts.partialGraphsAreCuts

end LeanNCD.ValidateSparseAxis
