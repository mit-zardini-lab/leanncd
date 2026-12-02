/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/

/-!
# Terms

`Term` is a term of the diagram library read generically, as a tree of class names, fields, tuples,
primitive values and references to UIDs. the diagram library's counterpart is `data_structure/Term.py`.
`data_transfer/TermJson.lean` reads and writes it as JSON.
-/

namespace LeanNCD

/-- A number held in a term, as the integer `mantissa` times $10^{-\mathrm{exponent}}$.

An exponent of zero is a Python `int`, and a positive exponent is a Python `float`
written with that many decimal places, so `2.0` is `⟨20, 1⟩` and `2` is `⟨2, 0⟩`. The
two are kept apart because the diagram library distinguishes `nm.Integer(2)` from a float. -/
structure DecimalNumber where
  mantissa : Int
  exponent : Nat
  deriving DecidableEq, Repr, Inhabited

/-- A value of a term that is not itself a term: Python's `None`, `bool`, `int`,
`float` and `str`, which the diagram library's `data_transfer/term_json.py:json_main` lets through
unchanged. -/
inductive Primitive where
  | none
  | bool (b : Bool)
  | number (n : DecimalNumber)
  | string (s : String)
  deriving DecidableEq, Repr, Inhabited

/-- A term of the diagram library, read generically.

the diagram library's `data_structure/Term.py:Term` is a frozen dataclass whose fields are its parts,
and `GeneralTerm` adds the tuple of terms. This type holds the same tree without knowing
the classes.

* `node typeName fields` is a term of the class `typeName`, with its fields in the order
  of the dataclass declaration. `typeName` is the class's `__qualname__`, the key of
  the diagram library's `TermDirectory`.
* `tuple items` is a `Prod`, which the diagram library writes as a JSON list.
* `reference uid` stands for the term that carries the UID numbered `uid`, which is held
  once in the `uid_repository` of a document. A tree read from a document keeps its
  references, and `TermDocument.resolve` in `data_transfer/TermJson.lean` replaces them.
* `registeredType name` is a Python class held as a value, as the `_type` of a `UID`.
* `registeredEnum enumName member` is a member of an enumeration registered in the diagram library's
  `EnumDirectory`, such as `WeaveMode.TILED`.

The order of the fields is part of the term, since the diagram library constructs a term by passing
its fields positionally. -/
inductive Term where
  | primitive (p : Primitive)
  | tuple (items : List Term)
  | node (typeName : String) (fields : List (String × Term))
  | reference (uid : Nat)
  | registeredType (name : String)
  | registeredEnum (enumName member : String)
  deriving Repr, Inhabited

namespace Term

/-- The field named `key` of a list of fields. -/
def field? (fields : List (String × Term)) (key : String) : Option Term :=
  (fields.find? (·.1 == key)).map (·.2)

/-- The type name of a `node`. -/
def typeName? : Term → Option String
  | .node t _ => some t
  | _ => none

/-- The fields of a `node`. -/
def fields? : Term → Option (List (String × Term))
  | .node _ fs => some fs
  | _ => none

/-- The natural number held in a primitive integer. -/
def nat? : Term → Option Nat
  | .primitive (.number ⟨.ofNat n, 0⟩) => some n
  | _ => none

/-- The number of the UID that a node carries in its field `uid`, which is the field
the diagram library's `UTerm` adds. A node carries one when that field is a `UID` node whose `_id` is
an integer. the diagram library's `TermJSONConverter.to_json` tests the same condition with
`hasattr(data, 'uid')`. -/
def uidNumber? (fields : List (String × Term)) : Option Nat := do
  let uid ← field? fields "uid"
  guard (uid.typeName? == some "UID")
  (field? (← uid.fields?) "_id") >>= nat?

end Term

end LeanNCD
