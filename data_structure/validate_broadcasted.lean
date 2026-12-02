/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import data_structure.BroadcastedCategory

/-!
# Checks of weaves and `Broadcasted`

The checks build weaves and broadcasted operations from concrete axes and compare their
targets, degrees, domains and codomains with the values computed by hand. They mirror
the behaviour of the diagram library's `Weave` and `Broadcasted` in `data_structure/BroadcastedCategory.py`.
-/

set_option linter.hashCommand false

namespace LeanNCD

namespace ValidateBroadcasted

def queries : Axis := Axis.ofSize 1 3
def keys : Axis := Axis.ofSize 2 4
def features : Axis := Axis.symbolic 3 30

abbrev Br := Broadcasted String Datatype Axis (Rearrangement Axis)

def featureWeave : Weave Datatype := ⟨.reals, [.tiled, .axis features]⟩

#guard featureWeave.target = ⟨.reals, [features]⟩
#guard featureWeave.tiledCount = 1
#guard featureWeave.imprintToDegree [queries] = ⟨.reals, [queries, features]⟩
#guard featureWeave.selectDegree [10, 20] = [10]
#guard featureWeave.selectTarget [10, 20] = [20]
#guard featureWeave.targetIdx = [1]
#guard featureWeave.rearrangementMapping = [0, 1]
#guard (Weave.mk Datatype.reals [.axis features, .tiled]).rearrangementMapping = [1, 0]
#guard featureWeave.imprintTarget (⟨.reals, [keys]⟩ : Array Datatype) =
  ⟨.reals, [.tiled, .axis keys]⟩
#guard Weave.fromArray (⟨.reals, [queries, keys]⟩ : Array Datatype) =
  ⟨.reals, [.axis queries, .axis keys]⟩

example : (Rearrangement.identity [queries, keys]).cod = [queries, keys] := by simp
#guard (Rearrangement.mk [1, 0] [queries, keys]).cod = [keys, queries]

/-- The exponential of every feature vector, broadcast over the queries. -/
def broadcastExp : Br where
  operator := "exp"
  inputWeaves := [featureWeave]
  outputWeaves := [featureWeave]
  reindexings := [Rearrangement.identity [queries]]

#guard broadcastExp.degree = [queries]
#guard broadcastExp.dom = [⟨.reals, [queries, features]⟩]
#guard broadcastExp.cod = [⟨.reals, [queries, features]⟩]
#guard broadcastExp.hasEmptyDomain = false

/-- A repetition over the queries: the reindexing drops the query axis, so the input has
no `TILED` position and the output repeats it along the queries. -/
def repeatAlongQueries : Br where
  operator := "identity"
  inputWeaves := [⟨.reals, [.axis features]⟩]
  outputWeaves := [featureWeave]
  reindexings := [⟨[], [queries]⟩]

#guard repeatAlongQueries.degree = [queries]
#guard repeatAlongQueries.dom = [⟨.reals, [features]⟩]
#guard repeatAlongQueries.cod = [⟨.reals, [queries, features]⟩]

/-- A transpose over the degree `(queries, keys)`. -/
def transposeScores : Br where
  operator := "identity"
  inputWeaves := [⟨.reals, [.tiled, .tiled]⟩]
  outputWeaves := [⟨.reals, [.tiled, .tiled]⟩]
  reindexings := [⟨[1, 0], [queries, keys]⟩]

#guard transposeScores.dom = [⟨.reals, [keys, queries]⟩]
#guard transposeScores.cod = [⟨.reals, [queries, keys]⟩]

/-- A sampler with no inputs, broadcast over the queries. Its degree cannot be derived from
reindexings, so it is given by the backup degree. -/
def sampleNormal : Br where
  operator := "normal"
  outputWeaves := [⟨.reals, [.tiled]⟩]
  backupDegree := some [queries]

#guard sampleNormal.hasEmptyDomain
#guard sampleNormal.degree = [queries]
#guard sampleNormal.dom = []
#guard sampleNormal.cod = [⟨.reals, [queries]⟩]

/-- Without the backup degree the same sampler has the empty degree, and its output weave
has a `TILED` position left unfilled. -/
example : ({ sampleNormal with backupDegree := none } : Br).degree = [] := rfl

def templateBackupDegree (b : Br) : Option (Option (List Axis)) :=
  match b.template with
  | .ok b' => some b'.backupDegree
  | .error _ => none

#guard templateBackupDegree sampleNormal = some (some [queries])
#guard templateBackupDegree { sampleNormal with backupDegree := none } = some (some [])
#guard templateBackupDegree broadcastExp = some none
#guard templateBackupDegree { broadcastExp with backupDegree := some [queries] } = none
#guard templateBackupDegree { broadcastExp with reindexings := [] } = none

example : sampleNormal.WellFormed where
  length_reindexings := rfl
  backupDegree_isSome_iff := by decide
  dom_reindexing := by simp [sampleNormal]
  tiledCount_inputWeave := by simp [sampleNormal]
  tiledCount_outputWeave := by decide

example : sampleNormal.backupDegree = some sampleNormal.degree := rfl

example : broadcastExp.WellFormed where
  length_reindexings := rfl
  backupDegree_isSome_iff := by decide
  dom_reindexing := by decide
  tiledCount_inputWeave := by decide
  tiledCount_outputWeave := by decide

example : repeatAlongQueries.WellFormed where
  length_reindexings := rfl
  backupDegree_isSome_iff := by decide
  dom_reindexing := by decide
  tiledCount_inputWeave := by decide
  tiledCount_outputWeave := by decide

end ValidateBroadcasted

end LeanNCD
