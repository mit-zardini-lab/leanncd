/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import data_structure.Term
import data_transfer.OrderedJson
import data_transfer.JsonCompression

/-!
# Terms as JSON

`Term.toJson` and `Term.ofJson` translate between a term and its JSON form, and
`Term.ofJson_toJson` states that reading back the JSON form of a term gives the term.
`TermDocument` is a document of terms with its UID repository, in the default or the
compressed export form, and `TermDocument.ofJson_toJson` is its round trip. the diagram library's
counterpart is `TermJSONConverter` in `data_transfer/term_json.py`.
-/

namespace LeanNCD

namespace Term

mutual

/-- The JSON form of a term, as the diagram library's `data_transfer/term_json.py:TermJSONConverter`
writes it. A node is an object whose first field is `__type__`, a tuple is a list, a
reference is `{"__ref__": uid}`, a registered class is
`{"__registered__": "type", "repr": name}` and a registered enumeration member is
`{"__registered__": "enum", "type": enum, "name": member}`. -/
def toJson : Term → OrderedJson
  | .primitive .none => .null
  | .primitive (.bool b) => .bool b
  | .primitive (.number n) => .num ⟨n.mantissa, n.exponent⟩
  | .primitive (.string s) => .str s
  | .tuple items => .arr (toJsonList items)
  | .node t fields => .obj (("__type__", .str t) :: toJsonFields fields)
  | .reference n => .obj [("__ref__", .num ⟨.ofNat n, 0⟩)]
  | .registeredType r => .obj [("__registered__", .str "type"), ("repr", .str r)]
  | .registeredEnum e m =>
      .obj [("__registered__", .str "enum"), ("type", .str e), ("name", .str m)]

/-- The JSON forms of a list of terms. -/
def toJsonList : List Term → List OrderedJson
  | [] => []
  | t :: ts => toJson t :: toJsonList ts

/-- The JSON forms of a list of named fields, keeping their order. -/
def toJsonFields : List (String × Term) → List (String × OrderedJson)
  | [] => []
  | (k, t) :: fs => (k, toJson t) :: toJsonFields fs

end

mutual

/-- The term a JSON value stands for, read as the diagram library's `TermJSONConverter.reconstruct`
reads it, with two differences. A reference is kept as `Term.reference` and is not
replaced by the term it names. A node must hold `__type__` as its first field, which is
where the diagram library writes it, so that writing the node out again puts every field back in its
place. -/
def ofJson : OrderedJson → Except String Term
  | .null => .ok (.primitive .none)
  | .bool b => .ok (.primitive (.bool b))
  | .num n => .ok (.primitive (.number ⟨n.mantissa, n.exponent⟩))
  | .str s => .ok (.primitive (.string s))
  | .arr items => .tuple <$> ofJsonList items
  | .obj (("__type__", .str t) :: fields) => .node t <$> ofJsonFields fields
  | .obj [("__ref__", .num ⟨.ofNat n, 0⟩)] => .ok (.reference n)
  | .obj [("__registered__", .str "type"), ("repr", .str r)] => .ok (.registeredType r)
  | .obj [("__registered__", .str "enum"), ("type", .str e), ("name", .str m)] =>
      .ok (.registeredEnum e m)
  | .obj _ => .error "an object is neither a term, a reference nor a registered value"

/-- The terms of a list of JSON values. -/
def ofJsonList : List OrderedJson → Except String (List Term)
  | [] => .ok []
  | j :: js => do return (← ofJson j) :: (← ofJsonList js)

/-- The terms of a list of named JSON values, keeping their order. -/
def ofJsonFields : List (String × OrderedJson) → Except String (List (String × Term))
  | [] => .ok []
  | (k, j) :: fs => do return (k, ← ofJson j) :: (← ofJsonFields fs)

end

mutual

/-- Reading back the JSON form of a term gives the term. -/
theorem ofJson_toJson : ∀ t : Term, ofJson (toJson t) = .ok t
  | .primitive .none => rfl
  | .primitive (.bool _) => rfl
  | .primitive (.number _) => rfl
  | .primitive (.string _) => rfl
  | .tuple items => by
      simp only [toJson, ofJson, ofJsonList_toJsonList items]; rfl
  | .node t fields => by
      simp only [toJson, ofJson, ofJsonFields_toJsonFields fields]; rfl
  | .reference _ => rfl
  | .registeredType _ => rfl
  | .registeredEnum _ _ => rfl

/-- Reading back the JSON forms of a list of terms gives the list. -/
theorem ofJsonList_toJsonList : ∀ ts : List Term, ofJsonList (toJsonList ts) = .ok ts
  | [] => rfl
  | t :: ts => by
      simp only [toJsonList, ofJsonList, ofJson_toJson t, ofJsonList_toJsonList ts]; rfl

/-- Reading back the JSON forms of a list of fields gives the list. -/
theorem ofJsonFields_toJsonFields :
    ∀ fs : List (String × Term), ofJsonFields (toJsonFields fs) = .ok fs
  | [] => rfl
  | (k, t) :: fs => by
      simp only [toJsonFields, ofJsonFields, ofJson_toJson t, ofJsonFields_toJsonFields fs]; rfl

end

/-- Equality of terms, in which the order of fields counts. -/
def beq (a b : Term) : Bool := (toJson a).beq (toJson b)

instance : BEq Term := ⟨beq⟩

/-- The term with every reference replaced by the term the repository holds under its
UID, which is what the diagram library's `TermJSONConverter.reconstruct` builds. A reference met again
inside the term it names is a cycle and is rejected. -/
partial def resolve (repository : List (String × Term)) (visiting : List Nat := []) :
    Term → Except String Term
  | .reference n => do
    if visiting.contains n then throw s!"the UID {n} refers to itself"
    let some t := field? repository (toString n) | throw s!"the UID {n} is not in the repository"
    resolve repository (n :: visiting) t
  | .tuple items => .tuple <$> items.mapM (resolve repository visiting)
  | .node t fields =>
    .node t <$> fields.mapM fun (k, v) => do return (k, ← resolve repository visiting v)
  | t => pure t

private def upsert (key : String) (value : Term) :
    List (String × Term) → List (String × Term)
  | [] => [(key, value)]
  | (k, v) :: rest => if k == key then (key, value) :: rest else (k, v) :: upsert key value rest

/-- The term with each node that carries a UID moved into the repository and replaced
by a reference, as the diagram library's `TermJSONConverter.to_json` does it. A node whose UID is
already in the repository becomes a reference without being read, so a second term with
the same UID and different fields is lost, as it is in the diagram library. A node is added to the
repository after the nodes inside it, which fixes the order of the repository. -/
partial def share : Term → StateM (List (String × Term)) Term
  | .tuple items => .tuple <$> items.mapM share
  | .node t fields => do
    match uidNumber? fields with
    | some n =>
      if ((← get).any (·.1 == toString n)) then return .reference n
      let fields' ← fields.mapM fun (k, v) => do return (k, ← share v)
      modify (upsert (toString n) (.node t fields'))
      return .reference n
    | none => .node t <$> fields.mapM fun (k, v) => do return (k, ← share v)
  | t => pure t

end Term

/-- A document of terms as the diagram library's `TermJSONConverter.export_document` writes it: the
terms that carry a UID, keyed by the decimal text of the UID, and the term exported.
the diagram library's `JSONDataStructure` has the same two fields, `uid_repository` and `data`. -/
structure TermDocument where
  uidRepository : List (String × Term)
  data : Term
  deriving Repr, Inhabited

namespace TermDocument

/-- The document as `{"uid_repository": {...}, "data": ...}`, in that order. -/
def toJson (d : TermDocument) : OrderedJson :=
  .obj [("uid_repository", .obj (Term.toJsonFields d.uidRepository)),
    ("data", d.data.toJson)]

/-- The document a JSON value stands for. the diagram library writes `uid_repository` before `data`,
and a document in that order with no other field is read exactly. A document in another
order, or with further fields, is read by looking the two fields up, as the diagram library's
`import_from_json` does. -/
def ofJson : OrderedJson → Except String TermDocument
  | .obj [("uid_repository", .obj repository), ("data", data)] =>
    return ⟨← Term.ofJsonFields repository, ← Term.ofJson data⟩
  | .obj fields => do
    let some (.obj repository) := OrderedJson.field? fields "uid_repository"
      | throw "a term document needs uid_repository"
    let some data := OrderedJson.field? fields "data" | throw "a term document needs data"
    return ⟨← Term.ofJsonFields repository, ← Term.ofJson data⟩
  | _ => throw "a term document is an object"

/-- Reading back the JSON form of a document gives the document. -/
theorem ofJson_toJson (d : TermDocument) : ofJson d.toJson = .ok d := by
  simp only [toJson, ofJson, Term.ofJsonFields_toJsonFields, Term.ofJson_toJson]; rfl

/-- The document of a JSON value in either export form. A value whose field
`export_form` is `"compressed"` is decompressed first, as the diagram library's `import_from_json`
and the diagram library's `TermJSONConverter.import` do. -/
def ofAnyJson (j : OrderedJson) : Except String TermDocument := do
  match j with
  | .obj fields =>
    match OrderedJson.field? fields "export_form" with
    | some (.str "compressed") => ofJson (← JsonCompression.decompress j)
    | none | some (.str "uid_references") => ofJson j
    | some _ => throw "unsupported export form"
  | _ => ofJson j

/-- The document of a JSON text in either export form. -/
def parse (text : String) : Except String TermDocument := do
  ofAnyJson (← OrderedJson.parse text)

/-- The term the document exports, with every reference replaced. -/
def resolve (d : TermDocument) : Except String Term :=
  d.data.resolve d.uidRepository

/-- The document the diagram library's `TermJSONConverter.export_document` writes for a term with no
references. -/
def ofResolved (t : Term) : TermDocument :=
  let (data, repository) := (Term.share t).run []
  ⟨repository, data⟩

end TermDocument

end LeanNCD
