/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import data_transfer.OrderedJson
import Std.Data.HashMap

/-!
# Compressed JSON exports

`JsonCompression.compress` and `JsonCompression.decompress` translate between a JSON value
and the diagram library's compressed export form, in which each distinct value is written once as a
record and referred to by its index. the diagram library's counterpart is
`data_transfer/json_compression.py`.
-/

namespace LeanNCD

namespace JsonCompression

open Lean (JsonNumber)

/-- The kind of a record of a compressed document, as the diagram library's
`data_transfer/json_compression.py:NodeKind` numbers it. A scalar record holds one JSON
scalar. An array record holds the indices of its items. An object record holds the
indices of its field names and field values, alternating. -/
inductive NodeKind where
  | scalar
  | array
  | object
  deriving DecidableEq, Repr

/-- The number the diagram library writes for a kind. -/
def NodeKind.code : NodeKind → Nat
  | .scalar => 0
  | .array => 1
  | .object => 2

private def natNumber (n : Nat) : OrderedJson := .num ⟨.ofNat n, 0⟩

private def natOf? : OrderedJson → Option Nat
  | .num ⟨.ofNat n, 0⟩ => some n
  | _ => none

private def isScalar : OrderedJson → Bool
  | .arr _ | .obj _ => false
  | _ => true

/-- The value a record stands for, given the values of the records before it. Every
index a record holds must name an earlier record, which is the rule the diagram library's
`decode_record` and the diagram library's `decode_record` enforce. -/
def decodeRecord (values : Array OrderedJson) : OrderedJson → Except String OrderedJson
  | .arr [kind, payload] => do
    let some code := natOf? kind | throw "the kind of a record is not a natural number"
    let referenced (j : OrderedJson) : Except String OrderedJson := do
      let some i := natOf? j | throw "a reference is not a natural number"
      if h : i < values.size then pure values[i] else throw s!"reference {i} is not earlier"
    match code, payload with
    | 0, p => if isScalar p then pure p else throw "a scalar record holds a container"
    | 1, .arr refs => return .arr (← refs.mapM referenced)
    | 2, .arr refs => do
      let rec pairs : List OrderedJson → List (String × OrderedJson) →
          Except String (List (String × OrderedJson))
        | [], acc => pure acc.reverse
        | name :: value :: rest, acc => do
          let .str n ← referenced name | throw "a field name is not a string"
          if acc.any (·.1 == n) then throw s!"repeated field name {n}"
          pairs rest ((n, ← referenced value) :: acc)
        | [_], _ => throw "an object record holds an odd number of references"
      return .obj (← pairs refs [])
    | _, _ => throw "a record has an unknown kind or a malformed payload"
  | _ => throw "a record is not a pair"

/-- The JSON value a compressed document stands for. The document is
`{"export_form": "compressed", "version": 1, "value_repository": [...], "data": i}`, as
the diagram library's the project notes Wire Format.md` states under *COMPRESSED exports
share JSON values by content*. -/
def decompress (document : OrderedJson) : Except String OrderedJson := do
  let .obj fields := document | throw "a compressed document is not an object"
  unless OrderedJson.field? fields "export_form" matches some (.str "compressed") do
    throw "the export form is not compressed"
  unless OrderedJson.field? fields "version" matches some (.num ⟨1, 0⟩) do
    throw "the version is not 1"
  let some (.arr records) := OrderedJson.field? fields "value_repository"
    | throw "value_repository is not a list"
  let some root := (OrderedJson.field? fields "data").bind natOf? | throw "data is not an index"
  let values ← records.foldlM (fun values record => do
    return values.push (← decodeRecord values record)) #[]
  if h : root < values.size then pure values[root] else throw "data names no record"

/-- The records written so far and the index of each, keyed by the record's compact
text. the diagram library's `JSONCompressor` keys its records by their encoded text in the same way, so
`1`, `1.0` and `true` are three records. -/
structure Compressor where
  records : Array OrderedJson := #[]
  index : Std.HashMap String Nat := {}

private def intern (record : OrderedJson) : StateM Compressor Nat := do
  let key := record.print .compact
  let s ← get
  match s.index[key]? with
  | some i => pure i
  | none =>
    let next : Compressor :=
      { records := s.records.push record, index := s.index.insert key s.records.size }
    set next
    pure s.records.size

/-- The index of the record of `j`, after writing the records of its parts. The parts
are written first, in order, and for an object each name is written before its value,
which is the order of the diagram library's `JSONCompressor.reference`. -/
partial def reference (j : OrderedJson) : StateM Compressor Nat :=
  match j with
  | .arr items => do
    let refs ← items.mapM reference
    intern (.arr [natNumber NodeKind.array.code, .arr (refs.map natNumber)])
  | .obj fields => do
    let refs ← fields.flatMapM fun (k, v) => do
      let kr ← reference (.str k)
      let vr ← reference v
      pure [kr, vr]
    intern (.arr [natNumber NodeKind.object.code, .arr (refs.map natNumber)])
  | scalar => intern (.arr [natNumber NodeKind.scalar.code, scalar])

/-- The compressed document of `j`, with its fields in the order the diagram library's `compress_json`
writes them. -/
def compress (j : OrderedJson) : OrderedJson :=
  let (root, s) := (reference j).run ({} : Compressor)
  .obj [("export_form", .str "compressed"), ("version", natNumber 1),
    ("value_repository", .arr s.records.toList), ("data", natNumber root)]

end JsonCompression

end LeanNCD
