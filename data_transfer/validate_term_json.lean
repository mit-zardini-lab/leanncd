/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import data_transfer.TermJson
import data_transfer.TermDecoders

/-!
Checks of the term JSON on small documents written by hand after the diagram library's
`data_transfer/term_json.py`. `validations/validate_json_round_trip.lean` checks the
documents the diagram library wrote.
-/

namespace LeanNCD

namespace ValidateTermJson

def uidNode (typeName : String) (id : Nat) (name : String) : Term :=
  .node "UID" [("_type", .registeredType typeName),
    ("_id", .primitive (.number ⟨id, 0⟩)),
    ("_name", .node "DynamicName" [("body", .primitive (.string name))])]

def axisNode (id : Nat) (name : String) : Term :=
  .node "RawAxis" [("uid", uidNode "RawAxis" id name),
    ("_size", .node "Integer" [("_value", .primitive (.number ⟨4, 0⟩))])]

def table : Term :=
  .node "Broadcasted" [
    ("operator", .node "Rotary" [("name", .primitive .none),
      ("base", .primitive (.number ⟨20, 1⟩))]),
    ("input_weaves", .tuple []),
    ("output_weaves", .tuple [.node "Weave" [("datatype", .node "Reals" []),
      ("_shape", .tuple [axisNode 7 "x", .registeredEnum "WeaveMode" "TILED", axisNode 9 "t"])]]),
    ("reindexings", .tuple []),
    ("backup_degree", .node "ProdObject" [("content", .tuple [axisNode 11 "h"])])]

def tableDocument : TermDocument := TermDocument.ofResolved table

example : TermDocument.ofJson tableDocument.toJson = .ok tableDocument :=
  TermDocument.ofJson_toJson _

example : Term.ofJson (Term.toJson table) = .ok table := Term.ofJson_toJson _

#guard tableDocument.uidRepository.map (·.1) == ["7", "9", "11"]

#guard match tableDocument.resolve with
  | .ok t => t == table
  | .error _ => false

#guard match TermDocument.parse (tableDocument.toJson.print (.indented 2)) with
  | .ok d => d.toJson == tableDocument.toJson
  | .error _ => false

#guard match (do TermDecoders.decodeBroadcasted (← tableDocument.resolve) : Except String _) with
  | .ok b => b.inputWeaves.isEmpty && (b.backupDegree.map (·.map (·.uid.id))) == some [11]
      && (b.outputWeaves.head?.map (·.shape.length)) == some 3
  | .error _ => false

def floatsAndText : String :=
  "{\"uid_repository\": {}, \"data\": [2.0, 2, 0.00001, -3.25, \"\\u00e9\\\\beta\", true, null]}"

#guard match TermDocument.parse floatsAndText with
  | .ok d => d.toJson.print .spaced == floatsAndText
  | .error _ => false

#guard (OrderedJson.numberText ⟨20, 1⟩, OrderedJson.numberText ⟨-325, 2⟩,
  OrderedJson.numberText ⟨1, 5⟩) == ("2.0", "-3.25", "0.00001")

#guard (JsonCompression.compress (.obj [("x", .num ⟨7, 0⟩)])).print .compact ==
  "{\"export_form\":\"compressed\",\"version\":1," ++
  "\"value_repository\":[[0,\"x\"],[0,7],[2,[0,1]]],\"data\":2}"

#guard match JsonCompression.decompress (JsonCompression.compress tableDocument.toJson) with
  | .ok j => j == tableDocument.toJson
  | .error _ => false

#guard (Term.ofJson (.obj [("__type__", .num ⟨1, 0⟩)])).toBool == false
#guard (Term.ofJson (.obj [("__ref__", .num ⟨-1, 0⟩)])).toBool == false

end ValidateTermJson

end LeanNCD
