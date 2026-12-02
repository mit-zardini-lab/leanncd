/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import data_transfer.TermJson
import data_transfer.TermDecoders

/-!
Reads every term export in `validations/data/`, writes it back, and compares. Run from
`lean/` with

    lake env lean --run validations/validate_json_round_trip.lean

Each file is checked four ways. The text Lean writes equals the text the diagram library wrote, byte
for byte. Parsing the text Lean writes gives the JSON value parsing the original gave,
with fields in the same order. The document read back from Lean's text equals the
document read from the original. Replacing every reference and sharing the UIDs again,
as the diagram library's `to_json` does, gives the same document. Lean's text is written to
`validations/data/lean_output/` under the original name, where
a checking script of the diagram library reads it. The typed decoders of
`data_transfer/TermDecoders.lean` are then run on every node of the classes they read,
and the count each decodes is printed.
-/

namespace LeanNCD

namespace RoundTrip

/-- The text the diagram library would write for a document in the form of `original`: indented by two
spaces for the default form, and compact for the compressed form. -/
def serializeLike (original : OrderedJson) (d : TermDocument) : String :=
  match original with
  | .obj fields =>
    match OrderedJson.field? fields "export_form" with
    | some (.str "compressed") => (JsonCompression.compress d.toJson).print .compact
    | _ => d.toJson.print (.indented 2)
  | _ => d.toJson.print (.indented 2)

/-- The number of nodes of `names` in `t`, and the number of them `decode` reads. -/
def decodedCount {α : Type} (names : List String) (decode : Term → Except String α)
    (t : Term) : String :=
  let nodes := TermDecoders.nodesNamed names t
  let read := (nodes.filter fun n => (decode n).toBool).length
  s!"{read}/{nodes.length}"

/-- The counts of the typed decoders on a resolved term. -/
def decoderSummary (t : Term) : String :=
  s!"  decoded: Broadcasted {decodedCount ["Broadcasted"] TermDecoders.decodeBroadcasted t}, " ++
  s!"Weave {decodedCount ["Weave"] TermDecoders.decodeWeave t}, " ++
  s!"RawAxis {decodedCount ["RawAxis"] TermDecoders.decodeAxis t}, " ++
  s!"TapeSlot {decodedCount ["TapeSlot", "OuterTapeSlot"] TermDecoders.decodeTapeSlot t}, " ++
  s!"Grab/Drop {decodedCount (TermDecoders.grabTypeNames ++ TermDecoders.dropTypeNames)
    TermDecoders.decodeSeed t}, " ++
  s!"ParaWrap {decodedCount ["ParaWrap"] TermDecoders.decodeParaWrap t}, " ++
  s!"MultiCategory {decodedCount ["MultiCategory"] TermDecoders.decodeMultiCategory t}"

/-- The result of each check on one file, as one line. -/
def checkFile (path : System.FilePath) (outputDirectory : System.FilePath) :
    IO (Bool × String) := do
  let text ← IO.FS.readFile path
  let some name := path.fileName | return (false, s!"{path}: no file name")
  match (do
      let original ← OrderedJson.parse text
      let document ← TermDocument.ofAnyJson original
      let written := serializeLike original document
      let reparsed ← OrderedJson.parse written
      let documentAgain ← TermDocument.ofAnyJson reparsed
      let resolved ← document.resolve
      pure (original, document, written, reparsed, documentAgain, resolved) : Except String _) with
  | .error e => return (false, s!"{name}: FAILED to read: {e}")
  | .ok (original, document, written, reparsed, documentAgain, resolved) =>
    IO.FS.writeFile (outputDirectory / name) written
    let sameText := written == text || written ++ "\n" == text
    let sameValue := reparsed == original
    let sameDocument := documentAgain.toJson == document.toJson
    let sameSharing := (TermDocument.ofResolved resolved).toJson == document.toJson
    let ok := sameValue && sameDocument && sameSharing
    return (ok, s!"{name}: text identical {sameText}, JSON value equal {sameValue}, " ++
      s!"document equal {sameDocument}, sharing reproduced {sameSharing}, " ++
      s!"{document.uidRepository.length} UID terms\n" ++ decoderSummary resolved)

end RoundTrip

end LeanNCD

open LeanNCD.RoundTrip in
def main : IO UInt32 := do
  let dataDirectory : System.FilePath := "validations" / "data"
  let outputDirectory := dataDirectory / "lean_output"
  IO.FS.createDirAll outputDirectory
  let entries ← dataDirectory.readDir
  let files := (entries.filter (·.path.extension == some "json")).map (·.path)
  let files := files.qsort (·.toString < ·.toString)
  let mut failures := 0
  for file in files do
    let (ok, line) ← checkFile file outputDirectory
    IO.println line
    unless ok do failures := failures + 1
  IO.println s!"{files.size - failures} of {files.size} files round-trip"
  return if failures == 0 then 0 else 1
