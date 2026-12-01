/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import data_structure.Term

/-!
# Typed readings of the diagram library terms

Typed readings of a few classes of the diagram library, taken from a generic `Term` whose references
have been replaced by `TermDocument.resolve`. Each structure holds the fields of one
the diagram library class under their the diagram library names, so that a later module can map it to the
mathematical definition. A field whose class is not read here is kept as a `Term`.
-/

namespace MaM

namespace TermDecoders

/-- A `UID` of the diagram library's `data_structure/Term.py`: the class of the term it identifies,
from the field `_type`, the number `_id`, and the optional display name `_name`. -/
structure UIDRecord where
  typeName : String
  id : Nat
  name : Option Term
  deriving Repr

/-- An axis of the diagram library's `data_structure/StrideCategory.py:Axis`, a `UTerm` with the
field `_size`. `typeName` is `RawAxis` for a plain axis. `extraFields` holds the fields a
subclass such as `ConcatenatedAxis` or `AffineSparseAxis` adds after `_size`. -/
structure AxisRecord where
  typeName : String
  uid : UIDRecord
  size : Term
  extraFields : List (String × Term)
  deriving Repr

/-- An entry of the shape of a weave: an axis, or the member `TILED` of the diagram library's
`WeaveMode`, which marks where the axes of the degree are placed. -/
inductive WeaveEntry where
  | axis (a : AxisRecord)
  | tiled
  deriving Repr

/-- A weave of the diagram library's `data_structure/BroadcastedCategory.py:Weave`, with the fields
`datatype` and `_shape`. WWM `deep_sections/3StrideBroadcasted_pure.tex`, Definition
"Weaves and Broadcasted Operations", defines the weave. -/
structure WeaveRecord where
  datatype : Term
  shape : List WeaveEntry
  deriving Repr

/-- A broadcasted operation of the diagram library's `data_structure/BroadcastedCategory.py:Broadcasted`,
with the fields `operator`, `input_weaves`, `output_weaves`, `reindexings` and
`backup_degree`. `backupDegree` is the degree of an operation with no inputs, which the
reindexings cannot give, and is `none` for an operation with inputs. The authors' request
in the project notes records as a mistake of WWM that an operation with no inputs needs its degree
given in this way. -/
structure BroadcastedRecord where
  operator : Term
  inputWeaves : List WeaveRecord
  outputWeaves : List WeaveRecord
  reindexings : List Term
  backupDegree : Option (List AxisRecord)
  deriving Repr

/-- A slot of the tape, the diagram library's `para/data_structure/Para.py:TapeSlot`, a `UTerm` with no
fields of its own. `outer` is true for the subclass `OuterTapeSlot`. -/
structure TapeSlotRecord where
  outer : Bool
  uid : UIDRecord
  deriving Repr

/-- Whether a seed reads the tape or writes it. -/
inductive SeedKind where
  | grab
  | drop
  deriving DecidableEq, Repr

/-- A grab or a drop of the diagram library's `para/data_structure/Para.py`, a `ParaMorphism` with the
fields `tape` and `size`. MaM `alt/2GrabDropNamed.tex`, Definition "Grab/Drop Category",
defines the two. `typeName` names the subclass, such as `LoopGrab`, and `extraFields`
holds the field `index` that `LoopGrab` and `LoopDrop` add. -/
structure SeedRecord where
  kind : SeedKind
  typeName : String
  tape : TapeSlotRecord
  size : Term
  extraFields : List (String × Term)
  deriving Repr

/-- A body with its slots named against its operands and results, the diagram library's
`para/data_structure/ParaWrap.py:ParaWrap`, with the fields `body`, `grabs` and `drops`.
An entry of `grabs` or `drops` is `None`, a `TapeSlot`, or one of the slot entries of
`Para.py`, kept as a `Term`. -/
structure ParaWrapRecord where
  body : Term
  grabs : List Term
  drops : List Term
  deriving Repr

/-- Several expressions read side by side, the diagram library's
`para/data_structure/MultiCategory.py:MultiCategory`, with the one field `content`.
`contravariant` marks each row wrapped in a `Contravariant`, a reversed chain. -/
structure MultiCategoryRecord where
  rows : List Term
  contravariant : List Bool
  deriving Repr

/-- The class names of the diagram library that are grabs. -/
def grabTypeNames : List String :=
  ["Grab", "StreamGrab", "LoopGrab", "ReductionGrab", "CacheGrab"]

/-- The class names of the diagram library that are drops. -/
def dropTypeNames : List String :=
  ["Drop", "StreamDrop", "LoopDrop", "ReductionDrop", "CacheDrop"]

private def expectNode (t : Term) (accepted : String → Bool) (what : String) :
    Except String (String × List (String × Term)) :=
  match t with
  | .node n fs => if accepted n then pure (n, fs) else throw s!"{n} is not {what}"
  | _ => throw s!"a term that is not a node is not {what}"

private def requireField (fields : List (String × Term)) (key : String) : Except String Term :=
  match Term.field? fields key with
  | some v => pure v
  | none => throw s!"the field {key} is missing"

private def tupleItems : Term → Except String (List Term)
  | .tuple items => pure items
  | _ => throw "a tuple was expected"

/-- Read a `UID`. -/
def decodeUID (t : Term) : Except String UIDRecord := do
  let (_, fs) ← expectNode t (· == "UID") "a UID"
  let .registeredType typeName ← requireField fs "_type" | throw "_type is not a class"
  let some id := (← requireField fs "_id").nat? | throw "_id is not a natural number"
  let name ← requireField fs "_name"
  return ⟨typeName, id, match name with | .primitive .none => none | n => some n⟩

/-- Read an axis: a node whose first two fields are `uid` and `_size`. -/
def decodeAxis (t : Term) : Except String AxisRecord := do
  let .node typeName (("uid", uid) :: ("_size", size) :: extra) := t
    | throw "an axis is a node with the fields uid and _size first"
  return ⟨typeName, ← decodeUID uid, size, extra⟩

/-- Read an entry of a weave's shape. -/
def decodeWeaveEntry : Term → Except String WeaveEntry
  | .registeredEnum "WeaveMode" "TILED" => pure .tiled
  | t => .axis <$> decodeAxis t

/-- Read a `Weave`. -/
def decodeWeave (t : Term) : Except String WeaveRecord := do
  let (_, fs) ← expectNode t (· == "Weave") "a Weave"
  let shape ← tupleItems (← requireField fs "_shape")
  return ⟨← requireField fs "datatype", ← shape.mapM decodeWeaveEntry⟩

/-- Read a `Broadcasted`. -/
def decodeBroadcasted (t : Term) : Except String BroadcastedRecord := do
  let (_, fs) ← expectNode t (· == "Broadcasted") "a Broadcasted"
  let inputs ← tupleItems (← requireField fs "input_weaves")
  let outputs ← tupleItems (← requireField fs "output_weaves")
  let reindexings ← tupleItems (← requireField fs "reindexings")
  let backup ← match ← requireField fs "backup_degree" with
    | .primitive .none => pure none
    | degree => do
      let (_, dfs) ← expectNode degree (· == "ProdObject") "a ProdObject"
      some <$> ((← tupleItems (← requireField dfs "content")).mapM decodeAxis)
  return ⟨← requireField fs "operator", ← inputs.mapM decodeWeave,
    ← outputs.mapM decodeWeave, reindexings, backup⟩

/-- Read a `TapeSlot` or an `OuterTapeSlot`. -/
def decodeTapeSlot (t : Term) : Except String TapeSlotRecord := do
  let (n, fs) ← expectNode t (fun n => n == "TapeSlot" || n == "OuterTapeSlot") "a tape slot"
  return ⟨n == "OuterTapeSlot", ← decodeUID (← requireField fs "uid")⟩

/-- Read a grab or a drop of any subclass. -/
def decodeSeed (t : Term) : Except String SeedRecord := do
  let .node typeName (("tape", tape) :: ("size", size) :: extra) := t
    | throw "a seed is a node with the fields tape and size first"
  let kind ← if grabTypeNames.contains typeName then pure SeedKind.grab
    else if dropTypeNames.contains typeName then pure SeedKind.drop
    else throw s!"{typeName} is neither a grab nor a drop"
  return ⟨kind, typeName, ← decodeTapeSlot tape, size, extra⟩

/-- Read a `ParaWrap`. -/
def decodeParaWrap (t : Term) : Except String ParaWrapRecord := do
  let (_, fs) ← expectNode t (· == "ParaWrap") "a ParaWrap"
  return ⟨← requireField fs "body", ← tupleItems (← requireField fs "grabs"),
    ← tupleItems (← requireField fs "drops")⟩

/-- Read a `MultiCategory`. -/
def decodeMultiCategory (t : Term) : Except String MultiCategoryRecord := do
  let (_, fs) ← expectNode t (· == "MultiCategory") "a MultiCategory"
  let rows ← tupleItems (← requireField fs "content")
  return ⟨rows, rows.map fun r => r.typeName? == some "Contravariant"⟩

/-- Every node of `t` whose class is one of `names`, outermost first. -/
partial def nodesNamed (names : List String) : Term → List Term
  | .tuple items => items.flatMap (nodesNamed names)
  | t@(.node n fs) =>
    (if names.contains n then [t] else []) ++ fs.flatMap fun (_, v) => nodesNamed names v
  | _ => []

end TermDecoders

end MaM
