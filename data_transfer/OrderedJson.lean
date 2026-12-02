/-
Written by Claude Opus 5.5, effort default, 2026-11-25.
-/
import Lean.Data.Json

/-!
# JSON with ordered fields

`OrderedJson` is a JSON value whose objects keep the order of their fields, with
`OrderedJson.parse` to read a JSON text and `OrderedJson.print` to write one as Python's
`json.dumps` writes it. the diagram library writes its term exports with `json.dumps` in
`data_transfer/term_json.py`, and the diagram library reads the fields of an object in order.
-/

namespace LeanNCD

open Lean (JsonNumber)
open Std.Internal.Parsec Std.Internal.Parsec.String

/-- A JSON value whose objects keep their fields in the order they were written.

`Lean.Json` stores an object as a map sorted by key, so it loses the order of the
fields. the diagram library builds a term by passing the fields of its JSON object to the
constructor positionally, in `src/data_transfer/json.ts:TermJSONConverter.to_term`, so a
term written with its fields reordered is a different term to the diagram library. This type keeps the
order, and the number keeps the mantissa and exponent it was written with, so `2.0`
and `2` stay apart. -/
inductive OrderedJson where
  | null
  | bool (b : Bool)
  | num (n : JsonNumber)
  | str (s : String)
  | arr (items : List OrderedJson)
  | obj (fields : List (String × OrderedJson))
  deriving Inhabited, Repr

namespace OrderedJson

/-- Equality of two values, in which the order of the fields of an object counts. -/
partial def beq : OrderedJson → OrderedJson → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a.mantissa == b.mantissa && a.exponent == b.exponent
  | .str a, .str b => a == b
  | .arr as, .arr bs => as.length == bs.length && (as.zip bs).all fun (a, b) => beq a b
  | .obj as, .obj bs =>
      as.length == bs.length && (as.zip bs).all fun (a, b) => a.1 == b.1 && beq a.2 b.2
  | _, _ => false

instance : BEq OrderedJson := ⟨beq⟩

/-- The field named `key`, if the object has one. -/
def field? (fields : List (String × OrderedJson)) (key : String) : Option OrderedJson :=
  (fields.find? (·.1 == key)).map (·.2)

section Parser

mutual

partial def arrayCore (acc : Array OrderedJson) : Parser (Array OrderedJson) := do
  let hd ← anyCore
  let acc' := acc.push hd
  let c ← any
  if c == ']' then
    ws
    return acc'
  else if c == ',' then
    ws
    arrayCore acc'
  else
    fail "unexpected character in array"

partial def objectCore (acc : Array (String × OrderedJson)) :
    Parser (Array (String × OrderedJson)) := do
  Lean.Json.Parser.lookahead (fun c => c == '"') "\""; skip
  let k ← Lean.Json.Parser.str; ws
  if acc.any (·.1 == k) then fail s!"duplicate object key {k.quote}"
  Lean.Json.Parser.lookahead (fun c => c == ':') ":"; skip; ws
  let v ← anyCore
  let c ← any
  if c == '}' then
    ws
    return acc.push (k, v)
  else if c == ',' then
    ws
    objectCore (acc.push (k, v))
  else
    fail "unexpected character in object"

partial def anyCore : Parser OrderedJson := do
  let c ← peek!
  if c == '[' then
    skip; ws
    let c ← peek!
    if c == ']' then
      skip; ws
      return .arr []
    else
      return .arr (← arrayCore #[]).toList
  else if c == '{' then
    skip; ws
    let c ← peek!
    if c == '}' then
      skip; ws
      return .obj []
    else
      return .obj (← objectCore #[]).toList
  else if c == '\"' then
    skip
    let s ← Lean.Json.Parser.str
    ws
    return .str s
  else if c == 'f' then
    skipString "false"; ws
    return .bool false
  else if c == 't' then
    skipString "true"; ws
    return .bool true
  else if c == 'n' then
    skipString "null"; ws
    return .null
  else if c == '-' || ('0' <= c && c <= '9') then
    let n ← Lean.Json.Parser.num
    ws
    return .num n
  else
    fail "unexpected input"

end

/-- Parse a JSON text, keeping the order of fields. The grammar is that of
`Lean.Json.parse`, whose pieces it reuses, and an object with a repeated key is
rejected as `Lean.Json.parse` rejects it. -/
def parse (s : String) : Except String OrderedJson :=
  Parser.run (do ws; let res ← anyCore; eof; return res) s

end Parser

section Printer

private def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

private def unicodeEscape (code : Nat) : String :=
  "\\u" ++ String.ofList [hexDigit (code / 4096 % 16), hexDigit (code / 256 % 16),
    hexDigit (code / 16 % 16), hexDigit (code % 16)]

/-- A character escaped as Python's `json.dumps` escapes it with `ensure_ascii=True`,
which is its default. A character outside the printable ASCII range is written as
`\uXXXX` in lowercase hexadecimal, and one above `U+FFFF` as a surrogate pair. -/
def pythonEscapeChar (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | '\x08' => "\\b"
  | '\x0c' => "\\f"
  | c =>
    if ' ' ≤ c && c ≤ '~' then c.toString
    else if c.toNat < 0x10000 then unicodeEscape c.toNat
    else
      let v := c.toNat - 0x10000
      unicodeEscape (0xD800 + v / 1024) ++ unicodeEscape (0xDC00 + v % 1024)

/-- A string as a JSON string literal, written as Python's `json.dumps` writes it. -/
def pythonQuote (s : String) : String :=
  "\"" ++ String.join (s.toList.map pythonEscapeChar) ++ "\""

/-- A number written with exactly its mantissa and exponent: `(20, 1)` is `2.0` and
`(1, 5)` is `0.00001`. `Lean.JsonNumber.toString` normalizes `2.0` to `2`, and Python
reads `2` as an integer, so it cannot be used here. -/
def numberText (n : JsonNumber) : String :=
  if n.exponent = 0 then toString n.mantissa
  else
    let sign := if n.mantissa < 0 then "-" else ""
    let digits := toString n.mantissa.natAbs
    let padded := String.ofList (List.replicate (n.exponent + 1 - digits.length) '0') ++ digits
    let whole := padded.take (padded.length - n.exponent)
    let fraction := padded.drop (padded.length - n.exponent)
    sign ++ whole.toString ++ "." ++ fraction.toString

/-- The layout of a printed JSON text, as the arguments `indent` and `separators` of
Python's `json.dumps` set it. -/
structure PrintStyle where
  indent : Option Nat
  itemSeparator : String
  keySeparator : String

/-- The layout of `json.dumps(value, indent=n)`. -/
def PrintStyle.indented (n : Nat) : PrintStyle := ⟨some n, ",", ": "⟩
/-- The layout of `json.dumps(value)`. -/
def PrintStyle.spaced : PrintStyle := ⟨none, ", ", ": "⟩
/-- The layout of `json.dumps(value, separators=(',', ':'))`. -/
def PrintStyle.compact : PrintStyle := ⟨none, ",", ":"⟩

/-- The value as text, laid out as Python's `json.dumps` lays it out in `style`. -/
partial def print (style : PrintStyle) (j : OrderedJson) (depth : Nat := 0) : String :=
  let newline (d : Nat) : String :=
    match style.indent with
    | some n => "\n" ++ String.ofList (List.replicate (n * d) ' ')
    | none => ""
  let join (parts : List String) : String :=
    newline (depth + 1) ++ String.intercalate (style.itemSeparator ++ newline (depth + 1)) parts
      ++ newline depth
  match j with
  | .null => "null"
  | .bool true => "true"
  | .bool false => "false"
  | .num n => numberText n
  | .str s => pythonQuote s
  | .arr [] => "[]"
  | .arr items => "[" ++ join (items.map (print style · (depth + 1))) ++ "]"
  | .obj [] => "{}"
  | .obj fields =>
      "{" ++ join (fields.map fun (k, v) =>
        pythonQuote k ++ style.keySeparator ++ print style v (depth + 1)) ++ "}"

end Printer

end OrderedJson

end LeanNCD
