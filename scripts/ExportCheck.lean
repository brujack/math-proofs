import Lean
/-!
# Export checker

Ties an export (the NDJSON the kernels judge) to the `.olean` files it was taken from
(audit check C19, docs/superpowers/specs/2026-12-23-export-faithfulness-design.md).

    ExportCheck faithful <module> <export> <target>...
    ExportCheck statements <module> <challenge export> <theorem,...> <target>...
    ExportCheck empty <module>
    ExportCheck closure <module>

`faithful` compares every record of an export with the module it was exported from.
`statements` walks from the targets over a challenge export and compares what it reaches
with the solution module: a pinned theorem by universe parameters and type, every other
constant whole.
`empty` says whether the module's own compiled data holds any constant; it reads no export.
`closure` lists the `.olean` of every module reachable from the module by imports; it
judges nothing and reads no export.

It reads the export with its own JSON tokenizer and format reader. It deliberately uses
neither `LeanExport`, `Export` nor `Lean.Json`: the exporter writes with those, and a
misreading shared with the writer would cancel out.

Exit 0: one success line on stdout: for `faithful` and `statements`, what was compared
agrees; for `empty`, the module holds no constant. Exit 1: one refusal line on stdout, the
opposite judgment: the export is not faithful, or the module holds constants. `closure`
exits 0 with its count line and one path per line, or 2. Exit 2:
everything else, no judgment. A crash or a format the reader does not know must never
read as a failed proof, so every exception is caught (Lean itself exits 1 on an uncaught
one). Callers set `LEAN_ABORT_ON_PANIC=1`.

One source compiles on every audited toolchain.
-/
open Lean

namespace ExportCheck

/-- Why a run ended without success: `refused` is a judgment, `noJudgment` is not. -/
inductive Fail where
  | refused (reason : String)
  | noJudgment (reason : String)

/-! ## JSON -/

inductive J where
  | str (value : String)
  | num (value : Nat)
  | bool (value : Bool)
  | arr (items : Array J)
  | obj (fields : Array (String × J))
  | null
  deriving Inhabited

/-- Tokenizer monad: the state is the byte position. -/
abbrev P := EStateM String Nat

def invalid {α : Type} : P α := do
  throw s!"invalid JSON at byte {← get}"

@[inline] def peek (b : ByteArray) : P UInt8 := do
  let i ← get
  if h : i < b.size then return b[i] else invalid

@[inline] def advance : P Unit := modify (· + 1)

@[inline] def expect (b : ByteArray) (c : Char) : P Unit := do
  if (← peek b) != c.toNat.toUInt8 then invalid
  advance

def hexDigit (b : ByteArray) : P Nat := do
  let c := (← peek b).toNat
  advance
  if 48 ≤ c && c ≤ 57 then return c - 48
  if 97 ≤ c && c ≤ 102 then return c - 87
  if 65 ≤ c && c ≤ 70 then return c - 55
  invalid

def hex4 (b : ByteArray) : P Nat := do
  let mut v := 0
  for _ in [0:4] do
    v := v * 16 + (← hexDigit b)
  return v

/-- The character of a `\u` escape, joining a surrogate pair. A lone surrogate is refused
here because `Char.ofNat` would silently turn it into another character. -/
def unicodeEscape (b : ByteArray) : P Char := do
  let high ← hex4 b
  if 0xD800 ≤ high && high < 0xDC00 then
    expect b '\\'
    expect b 'u'
    let low ← hex4 b
    unless 0xDC00 ≤ low && low < 0xE000 do invalid
    return Char.ofNat (0x10000 + (high - 0xD800) * 1024 + (low - 0xDC00))
  if 0xDC00 ≤ high && high < 0xE000 then invalid
  return Char.ofNat high

def escapeChar (b : ByteArray) : P Char := do
  let c ← peek b
  advance
  match Char.ofNat c.toNat with
  | 'n' => return '\n'
  | 't' => return '\t'
  | 'r' => return '\r'
  | 'b' => return Char.ofNat 8
  | 'f' => return Char.ofNat 12
  | '"' => return '"'
  | '\\' => return '\\'
  | '/' => return '/'
  | 'u' => unicodeEscape b
  | _ => invalid

/-- The rest of a string, after its opening quote. -/
partial def stringBody (b : ByteArray) (acc : ByteArray) : P String := do
  let c ← peek b
  if c < 32 then invalid
  advance
  if c == 34 then
    match String.fromUTF8? acc with
    | some s => return s
    | none => invalid
  else if c == 92 then
    let ch ← escapeChar b
    stringBody b (acc ++ ch.toString.toUTF8)
  else
    stringBody b (acc.push c)

@[inline] def isDigit (c : UInt8) : Bool := 48 ≤ c && c ≤ 57

partial def digits (b : ByteArray) (v : Nat) : P Nat := do
  let i ← get
  if h : i < b.size then
    if isDigit b[i] then
      advance
      digits b (v * 10 + (b[i].toNat - 48))
    else return v
  else return v

/-- A natural number; the format has no sign, fraction or exponent. A leading zero ends
the number, so a digit after it is invalid JSON like any other stray byte. -/
def number (b : ByteArray) : P Nat := do
  let first ← peek b
  if first != 48 then return ← digits b 0
  advance
  return 0

def word (b : ByteArray) (w : String) (v : J) : P J := do
  for c in w.toList do expect b c
  return v

mutual
partial def value (b : ByteArray) : P J := do
  let c ← peek b
  match Char.ofNat c.toNat with
  | '"' =>
    advance
    return .str (← stringBody b .empty)
  | '{' =>
    advance
    object b #[]
  | '[' =>
    advance
    array b #[]
  | 't' => word b "true" (.bool true)
  | 'f' => word b "false" (.bool false)
  | 'n' => word b "null" .null
  | _ =>
    if isDigit c then return .num (← number b) else invalid

/-- The members of an object after `{` (or after a comma). -/
partial def object (b : ByteArray) (acc : Array (String × J)) : P J := do
  if acc.isEmpty && (← peek b) == 125 then
    advance
    return .obj acc
  expect b '"'
  let key ← stringBody b .empty
  if acc.any (·.1 == key) then throw s!"duplicate key {key}"
  expect b ':'
  let acc := acc.push (key, ← value b)
  if (← peek b) == 44 then
    advance
    object b acc
  else
    expect b '}'
    return .obj acc

partial def array (b : ByteArray) (acc : Array J) : P J := do
  if acc.isEmpty && (← peek b) == 93 then
    advance
    return .arr acc
  let acc := acc.push (← value b)
  if (← peek b) == 44 then
    advance
    array b acc
  else
    expect b ']'
    return .arr acc
end

/-- One line of the export: a single value, then nothing but the newline. -/
def parseLine (b : ByteArray) : Except String J :=
  match (value b).run 0 with
  | .ok v i =>
    if i == b.size || (i + 1 == b.size && b.get! i == 10) then .ok v
    else .error "trailing bytes"
  | .error e _ => .error e

/-! ## Lines

Read as bytes: `IO.FS.Handle.getLine` accepts invalid UTF-8, so the tokenizer would judge
other bytes than the file holds. -/

structure Lines where
  handle : IO.FS.Handle
  chunk : ByteArray := .empty
  pos : Nat := 0

/-- The next line with its newline, if it has one; empty at the end of the file. -/
partial def Lines.next (r : Lines) (acc : ByteArray := .empty) :
    IO (ByteArray × Lines) := do
  if r.pos < r.chunk.size then
    match r.chunk.findIdx? (· == 10) r.pos with
    | some i => return (acc ++ r.chunk.extract r.pos (i + 1), { r with pos := i + 1 })
    | none =>
      Lines.next { r with pos := r.chunk.size } (acc ++ r.chunk.extract r.pos r.chunk.size)
  else
    let chunk ← r.handle.read 65536
    if chunk.isEmpty then return (acc, r)
    Lines.next { r with chunk, pos := 0 } acc

/-! ## Export records -/

/-- An expression node, children by index. Binder names, binder kinds and `nondep` are
checked for shape and then dropped: they are not compared. -/
inductive Node where
  | bvar (i : Nat)
  | sort (level : Level)
  | const (name : Name) (levels : List Level)
  | app (fn arg : Nat)
  | lam (type body : Nat)
  | pi (type body : Nat)
  | letE (type value body : Nat)
  | proj (typeName : Name) (idx struct : Nat)
  | nat (n : Nat)
  | str (s : String)
  deriving Inhabited

structure Rule where
  ctor : Name
  nfields : Nat
  rhs : Nat

/-- What a constant record holds beside name, universe parameters and type. -/
inductive Body where
  | axiomDecl (isUnsafe : Bool)
  | defDecl (value : Nat) (hints safety : String) (all : List Name)
  | opaqueDecl (value : Nat) (all : List Name) (isUnsafe : Bool)
  | thmDecl (value : Nat) (all : List Name)
  | quotDecl (kind : String)
  | inductDecl (numParams numIndices : Nat) (all ctors : List Name) (numNested : Nat)
      (isRec isReflexive isUnsafe : Bool)
  | ctorDecl (induct : Name) (cidx numParams numFields : Nat) (isUnsafe : Bool)
  | recDecl (all : List Name) (numParams numIndices numMotives numMinors : Nat)
      (rules : List Rule) (k isUnsafe : Bool)

structure Entry where
  name : Name
  levelParams : List Name
  type : Nat
  body : Body

inductive Record where
  | single (entry : Entry)
  | block (types ctors recs : Array Entry)

/-- The reader's tables. `referenced` holds every constant that must have a record; the
`all` of a definition, theorem or opaque is not one (the exporter names unused siblings). -/
structure Tables where
  names : Array Name := #[.anonymous]
  levels : Array Level := #[.zero]
  exprs : Array Node := #[]
  referenced : NameSet := {}

/-- The reader updates its tables in place (a `StateRefT`, so a table of millions of
nodes is never copied). -/
abbrev ReadM := StateRefT Tables (ExceptT Fail IO)

def refuse {α : Type} (reason : String) : ReadM α := throw (.refused reason)

def unknown {α : Type} (reason : String) : ReadM α := throw (.noJudgment reason)

/-- `j` is an object with exactly `keys`. An unknown key is no judgment (a newer format);
a missing one is a refusal. -/
def shape (j : J) (what : String) (keys : List String) : ReadM Unit := do
  let .obj fields := j | refuse s!"{what}: not an object"
  for (k, _) in fields do
    unless keys.contains k do unknown s!"unknown key {k} in {what}"
  for k in keys do
    unless fields.any (·.1 == k) do refuse s!"{what}: missing key {k}"

def field (j : J) (key : String) : ReadM J := do
  if let .obj fields := j then
    if let some (_, v) := fields.find? (·.1 == key) then return v
  refuse s!"missing key {key}"

def asNat : J → ReadM Nat
  | .num n => pure n
  | _ => refuse "expected a number"

def asString : J → ReadM String
  | .str s => pure s
  | _ => refuse "expected a string"

def asBool : J → ReadM Bool
  | .bool b => pure b
  | _ => refuse "expected a boolean"

def asArray : J → ReadM (Array J)
  | .arr a => pure a
  | _ => refuse "expected an array"

def natAt (j : J) (key : String) : ReadM Nat := do asNat (← field j key)
def boolAt (j : J) (key : String) : ReadM Bool := do asBool (← field j key)
def stringAt (j : J) (key : String) : ReadM String := do asString (← field j key)

def nameRef (j : J) : ReadM Name := do
  let i ← asNat j
  match (← getThe Tables).names[i]? with
  | some n => pure n
  | none => refuse s!"undefined name index {i}"

def levelRef (j : J) : ReadM Level := do
  let i ← asNat j
  match (← getThe Tables).levels[i]? with
  | some l => pure l
  | none => refuse s!"undefined level index {i}"

def exprRef (j : J) : ReadM Nat := do
  let i ← asNat j
  unless i < (← getThe Tables).exprs.size do refuse s!"undefined expression index {i}"
  return i

def nameAt (j : J) (key : String) : ReadM Name := do nameRef (← field j key)
def exprAt (j : J) (key : String) : ReadM Nat := do exprRef (← field j key)

def namesAt (j : J) (key : String) : ReadM (List Name) := do
  return (← (← asArray (← field j key)).mapM nameRef).toList

def levelsAt (j : J) (key : String) : ReadM (List Level) := do
  return (← (← asArray (← field j key)).mapM levelRef).toList

def reference (names : List Name) : ReadM Unit :=
  modifyThe Tables fun t => { t with referenced := names.foldl .insert t.referenced }

/-- The one field of a table line beside its index, which must be one of `kinds`. -/
def nodeKind (j : J) (indexKey what : String) (kinds : List String) :
    ReadM (String × J) := do
  let .obj fields := j | refuse s!"{what} node: not an object"
  match fields.filter (·.1 != indexKey) with
  | #[(k, v)] =>
    unless kinds.contains k do unknown s!"unknown {what} node kind {k}"
    return (k, v)
  | #[] => refuse s!"{what} node: missing key"
  | rest =>
    let extra := (rest.find? (!kinds.contains ·.1)).getD rest[1]!
    unknown s!"unknown key {extra.1} in {what} node"

def checkIndex (j : J) (key what : String) (next : Nat) : ReadM Unit := do
  let i ← natAt j key
  unless i == next do refuse s!"{what} index {i} out of order"

def readName (j : J) : ReadM Unit := do
  checkIndex j "in" "name" (← getThe Tables).names.size
  let (kind, v) ← nodeKind j "in" "name" ["str", "num"]
  let name ← match kind with
    | "str" =>
      shape v "str node" ["pre", "str"]
      pure (Name.str (← nameAt v "pre") (← stringAt v "str"))
    | _ =>
      shape v "num node" ["pre", "i"]
      pure (Name.num (← nameAt v "pre") (← natAt v "i"))
  modifyThe Tables fun t => { t with names := t.names.push name }

def readLevel (j : J) : ReadM Unit := do
  checkIndex j "il" "level" (← getThe Tables).levels.size
  let (kind, v) ← nodeKind j "il" "level" ["succ", "param", "max", "imax"]
  let pair : ReadM (Level × Level) := do
    let #[a, b] ← asArray v | refuse s!"{kind} node: expected two levels"
    return (← levelRef a, ← levelRef b)
  let level ← match kind with
    | "succ" => pure (Level.succ (← levelRef v))
    | "param" => pure (Level.param (← nameRef v))
    | "max" =>
      let (a, b) ← pair
      pure (Level.max a b)
    | _ =>
      let (a, b) ← pair
      pure (Level.imax a b)
  modifyThe Tables fun t => { t with levels := t.levels.push level }

def exprKinds : List String :=
  ["bvar", "sort", "const", "app", "lam", "forallE", "letE", "proj", "natVal", "strVal"]

def binderKinds : List String := ["default", "implicit", "strictImplicit", "instImplicit"]

/-- The type and body of `lam` and `forallE`. -/
def binder (v : J) (kind : String) : ReadM (Nat × Nat) := do
  shape v s!"{kind} node" ["name", "type", "body", "binderInfo"]
  discard <| nameAt v "name"
  let info ← stringAt v "binderInfo"
  unless binderKinds.contains info do unknown s!"unknown binder kind {info}"
  return (← exprAt v "type", ← exprAt v "body")

/-- A literal as the exporter writes it: ASCII digits, no leading zero except "0".
`String.toNat?` alone also takes `_` and leading zeros. -/
def canonicalNat (s : String) : Option Nat :=
  match s.toList with
  | '0' :: _ :: _ => none
  | digits => if digits.all Char.isDigit then s.toNat? else none

def readExpr (j : J) : ReadM Unit := do
  checkIndex j "ie" "expression" (← getThe Tables).exprs.size
  let (kind, v) ← nodeKind j "ie" "expression" exprKinds
  let node ← match kind with
    | "bvar" => pure (Node.bvar (← asNat v))
    | "sort" => pure (Node.sort (← levelRef v))
    | "const" =>
      shape v "const node" ["name", "us"]
      let name ← nameAt v "name"
      reference [name]
      pure (Node.const name (← levelsAt v "us"))
    | "app" =>
      shape v "app node" ["fn", "arg"]
      pure (Node.app (← exprAt v "fn") (← exprAt v "arg"))
    | "lam" =>
      let (type, body) ← binder v kind
      pure (Node.lam type body)
    | "forallE" =>
      let (type, body) ← binder v kind
      pure (Node.pi type body)
    | "letE" =>
      shape v "letE node" ["name", "type", "value", "body", "nondep"]
      discard <| nameAt v "name"
      discard <| boolAt v "nondep"
      pure (Node.letE (← exprAt v "type") (← exprAt v "value") (← exprAt v "body"))
    | "proj" =>
      shape v "proj node" ["typeName", "idx", "struct"]
      let typeName ← nameAt v "typeName"
      reference [typeName]
      pure (Node.proj typeName (← natAt v "idx") (← exprAt v "struct"))
    | "natVal" =>
      let some n := canonicalNat (← asString v) | refuse "natVal: not a natural number"
      pure (Node.nat n)
    | _ => pure (Node.str (← asString v))
  modifyThe Tables fun t => { t with exprs := t.exprs.push node }

def entry (j : J) (body : Body) : ReadM Entry := do
  return {
    name := ← nameAt j "name"
    levelParams := ← namesAt j "levelParams"
    type := ← exprAt j "type"
    body }

def hintsAt (j : J) : ReadM String := do
  match ← field j "hints" with
  | .str s =>
    unless s == "opaque" || s == "abbrev" do unknown s!"unknown reducibility hint {s}"
    return s
  | h =>
    shape h "hints" ["regular"]
    return s!"regular {← natAt h "regular"}"

def safetyAt (j : J) : ReadM String := do
  let s ← stringAt j "safety"
  unless ["safe", "unsafe", "partial"].contains s do unknown s!"unknown safety {s}"
  return s

def commonKeys : List String := ["name", "levelParams", "type"]

def readDecl (kind : String) (v : J) : ReadM Entry := do
  let record (keys : List String) := shape v s!"{kind} record" (commonKeys ++ keys)
  match kind with
  | "axiom" =>
    record ["isUnsafe"]
    entry v (.axiomDecl (← boolAt v "isUnsafe"))
  | "def" =>
    record ["value", "hints", "safety", "all"]
    entry v (.defDecl (← exprAt v "value") (← hintsAt v) (← safetyAt v)
      (← namesAt v "all"))
  | "opaque" =>
    record ["value", "all", "isUnsafe"]
    entry v (.opaqueDecl (← exprAt v "value") (← namesAt v "all")
      (← boolAt v "isUnsafe"))
  | "thm" =>
    record ["value", "all"]
    entry v (.thmDecl (← exprAt v "value") (← namesAt v "all"))
  | _ =>
    record ["kind"]
    let quotKind ← stringAt v "kind"
    unless ["type", "ctor", "lift", "ind"].contains quotKind do
      unknown s!"unknown quotient kind {quotKind}"
    entry v (.quotDecl quotKind)

def readType (v : J) : ReadM Entry := do
  shape v "inductive type" (commonKeys ++ ["numParams", "numIndices", "all", "ctors",
    "numNested", "isRec", "isReflexive", "isUnsafe"])
  let all ← namesAt v "all"
  let ctors ← namesAt v "ctors"
  reference (all ++ ctors)
  entry v (.inductDecl (← natAt v "numParams") (← natAt v "numIndices") all ctors
    (← natAt v "numNested") (← boolAt v "isRec") (← boolAt v "isReflexive")
    (← boolAt v "isUnsafe"))

def readCtor (v : J) : ReadM Entry := do
  shape v "constructor" (commonKeys ++ ["induct", "cidx", "numParams", "numFields",
    "isUnsafe"])
  let induct ← nameAt v "induct"
  reference [induct]
  entry v (.ctorDecl induct (← natAt v "cidx") (← natAt v "numParams")
    (← natAt v "numFields") (← boolAt v "isUnsafe"))

def readRule (v : J) : ReadM Rule := do
  shape v "recursor rule" ["ctor", "nfields", "rhs"]
  let ctor ← nameAt v "ctor"
  reference [ctor]
  return { ctor, nfields := ← natAt v "nfields", rhs := ← exprAt v "rhs" }

def readRec (v : J) : ReadM Entry := do
  shape v "recursor" (commonKeys ++ ["all", "numParams", "numIndices", "numMotives",
    "numMinors", "rules", "k", "isUnsafe"])
  let all ← namesAt v "all"
  reference all
  let rules ← (← asArray (← field v "rules")).mapM readRule
  entry v (.recDecl all (← natAt v "numParams") (← natAt v "numIndices")
    (← natAt v "numMotives") (← natAt v "numMinors") rules.toList (← boolAt v "k")
    (← boolAt v "isUnsafe"))

def readBlock (v : J) : ReadM Record := do
  shape v "inductive record" ["types", "ctors", "recs"]
  let part (key : String) (f : J → ReadM Entry) : ReadM (Array Entry) := do
    (← asArray (← field v key)).mapM f
  return .block (← part "types" readType) (← part "ctors" readCtor)
    (← part "recs" readRec)

def recordKinds : List String := ["axiom", "def", "opaque", "thm", "quot", "inductive"]

/-- One line after the first: a table node (no record) or a constant record. -/
def readLine (j : J) : ReadM (Option Record) := do
  let .obj fields := j | refuse "not an object"
  let has (key : String) := fields.any (·.1 == key)
  if has "meta" then unknown "a second meta record"
  if has "in" then
    readName j
    return none
  if has "il" then
    readLevel j
    return none
  if has "ie" then
    readExpr j
    return none
  match fields with
  | #[(kind, v)] =>
    unless recordKinds.contains kind do unknown s!"unknown record kind {kind}"
    if kind == "inductive" then return some (← readBlock v)
    return some (.single (← readDecl kind v))
  | #[] => refuse "empty record"
  | _ =>
    let extra := (fields.find? (!recordKinds.contains ·.1)).getD fields[1]!
    unknown s!"unknown key {extra.1} in record"

def formatVersion : String := "3.1.0"

/-- The first line must be a `meta` record of the one format this reader knows. -/
def checkMeta (line : ByteArray) : ReadM Unit := do
  let notMeta := "the first line is not a meta record"
  -- an unreadable first line may be a format this reader does not know
  let .ok j := parseLine line | unknown notMeta
  let .obj #[("meta", header)] := j | unknown notMeta
  let .obj fields := header | unknown notMeta
  let some (_, .obj format) := fields.find? (·.1 == "format") | unknown notMeta
  let some (_, .str version) := format.find? (·.1 == "version") | unknown notMeta
  -- the version is judged before any key, so a newer format is reported as such
  unless version == formatVersion do
    unknown s!"export format version {version}, expected {formatVersion}"
  shape header "meta record" ["exporter", "lean", "format"]
  shape (← field header "exporter") "exporter" ["name", "version"]
  shape (← field header "lean") "lean" ["version", "githash"]
  shape (← field header "format") "format" ["version"]

/-! ## Comparison with the environment -/

structure State where
  env : Environment
  /-- Recursors by every type their `all` names. -/
  recursors : NameMap (Array Name)
  /-- Pairs (address of an environment term, node index) already found equal. Only
  environment terms are compared, and they live as long as the run, so an address is
  never reused. -/
  memo : Std.HashSet (USize × Nat) := {}
  declared : NameSet := {}
  compared : Nat := 0

abbrev M := StateRefT State ReadM

def reject {α : Type} (reason : String) : M α := throw (.refused reason)

/-- Run a reader action, prefixing the line number to its failure. -/
def reading {α : Type} (line : Nat) (act : ReadM α) : ReadM α :=
  tryCatchThe Fail act fun
    | .refused r => throw (.refused s!"line {line}: {r}")
    | .noJudgment r => throw (.noJudgment s!"line {line}: {r}")

/-- Does the environment term `e` equal export node `idx`, ignoring `mdata`, binder
names, binder kinds and the `nonDep` flag of `let`? -/
unsafe def same (e : Expr) (idx : Nat) : M Bool := do
  match e with
  | .mdata _ inner => same inner idx
  | _ =>
    let key := (ptrAddrUnsafe e, idx)
    if (← get).memo.contains key then return true
    let some node := (← getThe Tables).exprs[idx]? | return false
    let equal ← match e, node with
      | .bvar i, .bvar j => pure (i == j)
      | .sort l, .sort k => pure (l == k)
      | .const n us, .const m vs => pure (n == m && us == vs)
      | .app f a, .app g b => same f g <&&> same a b
      | .lam _ t b _, .lam t' b' => same t t' <&&> same b b'
      | .forallE _ t b _, .pi t' b' => same t t' <&&> same b b'
      | .letE _ t v b _, .letE t' v' b' => same t t' <&&> same v v' <&&> same b b'
      | .proj s i x, .proj s' i' x' => pure (s == s' && i == i') <&&> same x x'
      | .lit (.natVal a), .nat b => pure (a == b)
      | .lit (.strVal a), .str b => pure (a == b)
      | _, _ => pure false
    if equal then modify fun s => { s with memo := s.memo.insert key }
    return equal

def check (name : Name) (field : String) (equal : Bool) : M Unit :=
  unless equal do reject s!"{name}: {field} differs"

unsafe def checkExpr (name : Name) (field : String) (e : Expr) (idx : Nat) : M Unit := do
  check name field (← same e idx)

unsafe def sameRules (rules : List RecursorRule) (recorded : List Rule) : M Bool := do
  match rules, recorded with
  | [], [] => return true
  | r :: rs, q :: qs =>
    if r.ctor != q.ctor || r.nfields != q.nfields then return false
    if !(← same r.rhs q.rhs) then return false
    sameRules rs qs
  | _, _ => return false

def hintsText : ReducibilityHints → String
  | .opaque => "opaque"
  | .abbrev => "abbrev"
  | .regular n => s!"regular {n.toNat}"

def safetyText : DefinitionSafety → String
  | .safe => "safe"
  | .unsafe => "unsafe"
  | .partial => "partial"

def quotText : QuotKind → String
  | .type => "type"
  | .ctor => "ctor"
  | .lift => "lift"
  | .ind => "ind"

def constantKind : ConstantInfo → String
  | .axiomInfo _ => "an axiom"
  | .defnInfo _ => "a definition"
  | .opaqueInfo _ => "an opaque"
  | .thmInfo _ => "a theorem"
  | .quotInfo _ => "a quotient primitive"
  | .inductInfo _ => "an inductive type"
  | .ctorInfo _ => "a constructor"
  | .recInfo _ => "a recursor"

def bodyKind : Body → String
  | .axiomDecl .. => "an axiom"
  | .defDecl .. => "a definition"
  | .opaqueDecl .. => "an opaque"
  | .thmDecl .. => "a theorem"
  | .quotDecl .. => "a quotient primitive"
  | .inductDecl .. => "an inductive type"
  | .ctorDecl .. => "a constructor"
  | .recDecl .. => "a recursor"

def lookup (name : Name) : M ConstantInfo := do
  match (← get).env.find? name with
  | some c => pure c
  | none => reject s!"{name}: not in the environment"

/-- Every field of one record against the constant of its name. -/
unsafe def compareEntry (r : Entry) : M Unit := do
  let n := r.name
  let c ← lookup n
  if (← get).declared.contains n then reject s!"{n}: recorded twice"
  modify fun s => { s with declared := s.declared.insert n, compared := s.compared + 1 }
  let mismatch : M Unit :=
    reject s!"{n}: recorded as {bodyKind r.body}, the environment holds {constantKind c}"
  unless bodyKind r.body == constantKind c do mismatch
  unless c.levelParams == r.levelParams do reject s!"{n}: universe parameters differ"
  checkExpr n "type" c.type r.type
  match r.body, c with
  | .axiomDecl isUnsafe, .axiomInfo a =>
    check n "isUnsafe" (a.isUnsafe == isUnsafe)
  | .defDecl v hints safety all, .defnInfo a =>
    checkExpr n "value" a.value v
    unless hintsText a.hints == hints do reject s!"{n}: reducibility hints differ"
    check n "safety" (safetyText a.safety == safety)
    check n "all" (a.all == all)
  | .opaqueDecl v all isUnsafe, .opaqueInfo a =>
    checkExpr n "value" a.value v
    check n "all" (a.all == all)
    check n "isUnsafe" (a.isUnsafe == isUnsafe)
  | .thmDecl v all, .thmInfo a =>
    checkExpr n "value" a.value v
    check n "all" (a.all == all)
  | .quotDecl kind, .quotInfo a =>
    unless quotText a.kind == kind do reject s!"{n}: quotient kind differs"
  | .inductDecl numParams numIndices all ctors numNested isRec isReflexive isUnsafe,
      .inductInfo a =>
    check n "numParams" (a.numParams == numParams)
    check n "numIndices" (a.numIndices == numIndices)
    check n "all" (a.all == all)
    check n "ctors" (a.ctors == ctors)
    check n "numNested" (a.numNested == numNested)
    check n "isRec" (a.isRec == isRec)
    check n "isReflexive" (a.isReflexive == isReflexive)
    check n "isUnsafe" (a.isUnsafe == isUnsafe)
  | .ctorDecl induct cidx numParams numFields isUnsafe, .ctorInfo a =>
    check n "induct" (a.induct == induct)
    check n "cidx" (a.cidx == cidx)
    check n "numParams" (a.numParams == numParams)
    check n "numFields" (a.numFields == numFields)
    check n "isUnsafe" (a.isUnsafe == isUnsafe)
  | .recDecl all numParams numIndices numMotives numMinors rules k isUnsafe,
      .recInfo a =>
    check n "all" (a.all == all)
    check n "numParams" (a.numParams == numParams)
    check n "numIndices" (a.numIndices == numIndices)
    check n "numMotives" (a.numMotives == numMotives)
    check n "numMinors" (a.numMinors == numMinors)
    unless ← sameRules a.rules rules do reject s!"{n}: rules differ"
    check n "k" (a.k == k)
    check n "isUnsafe" (a.isUnsafe == isUnsafe)
  | _, _ => mismatch

def sameSet (a b : Array Name) : Bool :=
  a.qsort Name.quickLt == b.qsort Name.quickLt

def inductiveType (name : Name) : M InductiveVal := do
  let .inductInfo v ← lookup name
    | reject s!"{name}: not an inductive type in the environment"
  return v

/-- A block record must hold exactly the environment's block: its types, their
constructors, and every recursor whose `all` names one of the types. -/
def checkBlockSets (types ctors recs : Array Entry) : M Unit := do
  let some first := types[0]? | reject "an inductive record with no types"
  let t0 := first.name
  let members := (← inductiveType t0).all
  let differs (what : String) : M Unit :=
    reject s!"{t0}: the block's {what} differ from the environment's"
  unless sameSet (types.map (·.name)) members.toArray do differs "types"
  let mut wantCtors : Array Name := #[]
  let mut wantRecs : NameSet := {}
  for t in members do
    wantCtors := wantCtors ++ (← inductiveType t).ctors.toArray
    wantRecs := (((← get).recursors.find? t).getD #[]).foldl .insert wantRecs
  unless sameSet (ctors.map (·.name)) wantCtors do differs "constructors"
  unless sameSet (recs.map (·.name)) wantRecs.toList.toArray do differs "recursors"

unsafe def compareRecord : Record → M Unit
  | .single r => compareEntry r
  | .block types ctors recs => do
    checkBlockSets types ctors recs
    for r in types ++ ctors ++ recs do compareEntry r

/-- Read the lines after `meta`, handing each constant record to `act`. -/
def forRecords (lines : Lines) (act : Record → M Unit) : M Unit := do
  let mut lines := lines
  let mut number := 2
  repeat
    let (text, rest) ← lines.next
    if text.isEmpty then break
    lines := rest
    let j ← match parseLine text with
      | .ok j => pure j
      | .error e => reject s!"line {number}: {e}"
    if let some record ← reading number (readLine j) then act record
    number := number + 1

/-- Every target and every constant a record names has a record of its own. -/
def checkComplete (targets : List Name) : M Unit := do
  for t in targets do
    unless (← get).declared.contains t do reject s!"{t}: target has no record"
  for r in (← getThe Tables).referenced.toList do
    unless (← get).declared.contains r do
      reject s!"{r}: referenced but has no record"

def recursorsByType (env : Environment) : NameMap (Array Name) :=
  env.constants.fold (init := {}) fun m n c =>
    match c with
    | .recInfo r =>
      r.all.foldl (fun m t => m.insert t (((m.find? t).getD #[]).push n)) m
    | _ => m

/-! ## `faithful` -/

/-- Read the `meta` line, load the module, and run `act` on the records that follow. -/
unsafe def withExport {α : Type} (module : Name) (file : String) (act : Lines → M α) :
    ExceptT Fail IO α := do
  let handle ← IO.FS.Handle.mk file .read
  let (header, lines) ← Lines.next { handle }
  (checkMeta header).run' {}
  initSearchPath (← findSysroot)
  -- `loadExts := false` runs no initializer of the audited modules; the private level
  -- holds theorem values
  let env ← importModules #[{ module }] {} (loadExts := false) (level := .private)
  ((act lines).run' { env, recursors := recursorsByType env }).run' {}

/-- `faithful` mode; returns the constants compared and the records unreached. -/
unsafe def faithful (module : Name) (file : String) (targets : List Name) :
    ExceptT Fail IO (Nat × Nat) :=
  withExport module file fun lines => do
    forRecords lines compareRecord
    checkComplete targets
    return ((← get).compared, 0)

/-! ## `statements` -/

def Record.entries : Record → Array Entry
  | .single r => #[r]
  | .block types ctors recs => types ++ ctors ++ recs

/-- The challenge export's records, and the record that holds each name. -/
structure Challenge where
  records : Array Record := #[]
  byName : NameMap Record := {}

def Challenge.add (challenge : Challenge) (record : Record) : M Challenge := do
  let mut byName := challenge.byName
  for r in record.entries do
    if byName.contains r.name then reject s!"{r.name}: recorded twice"
    byName := byName.insert r.name record
  return { records := challenge.records.push record, byName }

/-- The constants named by `const` nodes and projections below an environment term.
`seen` holds subterms already walked; environment terms live as long as the run. -/
unsafe def walk (e : Expr) : StateM (Std.HashSet USize × Array Name) Unit := do
  let address := ptrAddrUnsafe e
  if (← get).1.contains address then return
  modify fun (seen, names) => (seen.insert address, names)
  match e with
  | .const n _ => modify fun (seen, names) => (seen, names.push n)
  | .app f a => walk f; walk a
  | .lam _ t b _ => walk t; walk b
  | .forallE _ t b _ => walk t; walk b
  | .letE _ t v b _ => walk t; walk v; walk b
  | .mdata _ inner => walk inner
  | .proj typeName _ x =>
    modify fun (seen, names) => (seen, names.push typeName)
    walk x
  | _ => return

unsafe def namesIn (exprs : Array Expr) : Array Name :=
  ((exprs.forM walk).run ({}, #[])).2.2

/-- Every constant that a constant compared whole leads to. It is read from the
environment, never from a comparison: a memo hit skips subterms. -/
unsafe def reachedFrom (c : ConstantInfo) : Array Name :=
  let value := (c.value? (allowOpaque := true)).toArray
  match c with
  | .inductInfo a => namesIn #[a.type] ++ a.all.toArray ++ a.ctors.toArray
  | .ctorInfo a => (namesIn #[a.type]).push a.induct
  | .recInfo a =>
    namesIn (#[c.type] ++ a.rules.toArray.map (·.rhs)) ++ a.all.toArray
      ++ a.rules.toArray.map (·.ctor)
  | _ => namesIn (#[c.type] ++ value)

/-- A pinned theorem: the challenge's proof is `sorry`, so only its statement counts. -/
unsafe def compareStatement (r : Entry) : M ConstantInfo := do
  let n := r.name
  let .thmDecl .. := r.body | reject s!"{n}: not a theorem in the challenge"
  let c ← lookup n
  let .thmInfo _ := c | reject s!"{n}: not a theorem in the solution"
  unless c.levelParams == r.levelParams do reject s!"{n}: universe parameters differ"
  checkExpr n "type" c.type r.type
  modify fun s => { s with declared := s.declared.insert n, compared := s.compared + 1 }
  return c

/-- Compare the record that declares `name`, a whole inductive block at once, and return
what to visit next. -/
unsafe def visit (challenge : Challenge) (pinned : NameSet) (name : Name) :
    M (Array Name) := do
  let some record := challenge.byName.find? name
    | reject s!"{name}: not in the challenge export"
  if pinned.contains name then
    let .single r := record | reject s!"{name}: not a theorem in the challenge"
    let c ← compareStatement r
    return namesIn #[c.type]
  compareRecord record
  record.entries.foldlM (init := #[]) fun next r => do
    return next ++ reachedFrom (← lookup r.name)

/-- The records no walk reached must be `sorryAx` alone: it stands for the proofs the
challenge omits. Anything else means the walk stopped early or the challenge has a shape
this checker does not know. -/
def unreachedCount (challenge : Challenge) : M Nat := do
  let declared := (← get).declared
  let unreached := (challenge.records.flatMap (·.entries)).filterMap fun r =>
    if declared.contains r.name then none else some r.name
  if let some other := unreached.find? (· != `sorryAx) then
    throwThe Fail (.noJudgment s!"{other}: unreached, and only sorryAx may be")
  unless unreached.size == 1 do
    throwThe Fail (.noJudgment "sorryAx is not the one unreached record")
  return unreached.size

/-- `statements` mode; returns the constants compared and the records unreached. -/
unsafe def statements (module : Name) (file : String) (pinned targets : List Name) :
    ExceptT Fail IO (Nat × Nat) := do
  if let some p := pinned.find? (!targets.contains ·) then
    throw (.noJudgment s!"{p}: a pinned theorem that is not a target")
  let pinnedSet : NameSet := pinned.foldl .insert {}
  withExport module file fun lines => do
    let collected ← IO.mkRef ({} : Challenge)
    forRecords lines fun record => do
      -- taken out of the ref, so that the push does not copy the array
      let sofar ← collected.modifyGet fun c => (c, {})
      collected.set (← sofar.add record)
    let challenge ← collected.get
    let mut todo := targets.toArray
    while !todo.isEmpty do
      let name := todo.back!
      todo := todo.pop
      unless (← get).declared.contains name do
        todo := todo ++ (← visit challenge pinnedSet name)
    let unreached ← unreachedCount challenge
    return ((← get).compared, unreached)

/-! ## `empty` -/

/-- The module's own `.olean` with the `.server` and `.private` parts that lie beside it. -/
def modulePartPaths (module : Name) : IO (Array System.FilePath) := do
  let olean ← findOLean module
  let parts ← #["server", "private"].filterM fun ext => (olean.addExtension ext).pathExists
  return #[olean] ++ parts.map olean.addExtension

/-- The most constants any part holds. A module-system file must have all three parts and
any other file only the first; another mix is no judgment. The parts are counted before
they are loaded together: a later part points into the earlier ones, so it must never be
loaded without them. Only the first part can be read alone, and it says which kind the
file is. -/
unsafe def constantsHeld (module : Name) : ExceptT Fail IO Nat := do
  initSearchPath (← findSysroot)
  let paths ← modulePartPaths module
  let (base, _) ← readModuleData (← findOLean module)
  let whole := if base.isModule then 3 else 1
  unless paths.size == whole do
    throw (.noJudgment s!"{paths.size} compiled parts, expected {whole}")
  let parts ← readModuleDataParts paths
  return parts.foldl (init := 0) fun most (data, _) =>
    max most (max data.constNames.size data.constants.size)

/-! ## `closure` -/

/-- The `.olean` of every module reachable from `root` by imports of any kind, `root`
included, sorted. Only a module's first part is read: Lean writes the same import list
into every part. A work list, not recursion: a closure holds tens of thousands. -/
def closurePaths (root : Name) : IO (Array String) := do
  initSearchPath (← findSysroot)
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
  let mut todo := #[root]
  let mut paths := #[]
  while !todo.isEmpty do
    let olean ← findOLean todo.back!
    todo := todo.pop
    paths := paths.push olean.toString
    let (data, _) ← readModuleData olean
    for i in data.imports do
      unless seen.contains i.module do
        seen := seen.insert i.module
        todo := todo.push i.module
  return paths.qsort (· < ·)

/-- Print the judgment's line. Flushed here, inside `judge`'s `try`, so that a line that
cannot be written ends in exit 2 and not in a success nobody can read. -/
def emit (line : String) (code : UInt32) : IO UInt32 := do
  let out ← IO.getStdout
  out.putStrLn line
  out.flush
  return code

/-- One output line stays one line whatever a name holds. -/
def printable (s : String) : String :=
  s.foldl (init := "") fun out c =>
    let n := c.toNat
    if n < 32 || (127 ≤ n && n < 160) || n == 0x2028 || n == 0x2029 then
      let hex := String.ofList (Nat.toDigits 16 n)
      out ++ "\\u" ++ String.ofList (List.replicate (4 - hex.length) '0') ++ hex
    else out.push c

def usage : String :=
  "usage: ExportCheck faithful <module> <export> <target>...\n" ++
  "       ExportCheck statements <module> <challenge export> <theorem,...> <target>...\n" ++
  "       ExportCheck empty <module>\n" ++
  "       ExportCheck closure <module>"

/-- Judge one command line. `pinned` is empty in `faithful` mode. -/
unsafe def judge (mode moduleArg : String) (pinned targets : List String)
    (act : Name → List Name → List Name → ExceptT Fail IO (Nat × Nat)) : IO UInt32 := do
  let label := printable s!"export-check: {mode} {moduleArg}"
  try
    let module := moduleArg.toName
    let pinned := pinned.map String.toName
    let targets := targets.map String.toName
    if module.isAnonymous || (pinned ++ targets).any Name.isAnonymous then
      IO.eprintln s!"{label}: no judgment: not a name among the arguments"
      return 2
    match ← (act module pinned targets).run with
    | .ok (n, u) => emit s!"{label}: {n} constants, {u} unreached" 0
    | .error (.refused reason) => emit s!"{label}: refused: {printable reason}" 1
    | .error (.noJudgment reason) =>
      IO.eprintln s!"{label}: no judgment: {printable reason}"
      return 2
  catch e =>
    IO.eprintln s!"{label}: no judgment: {printable e.toString}"
    return 2

/-- Judge `empty` for one module. -/
unsafe def judgeEmpty (moduleArg : String) : IO UInt32 := do
  let label := printable s!"export-check: empty {moduleArg}"
  try
    let module := moduleArg.toName
    if module.isAnonymous then
      IO.eprintln s!"{label}: no judgment: not a name among the arguments"
      return 2
    match ← (constantsHeld module).run with
    | .ok 0 => emit s!"{label}: 0 constants" 0
    | .ok n => emit s!"{label}: refused: {n} constants" 1
    | .error (.refused reason) => emit s!"{label}: refused: {printable reason}" 1
    | .error (.noJudgment reason) =>
      IO.eprintln s!"{label}: no judgment: {printable reason}"
      return 2
  catch e =>
    IO.eprintln s!"{label}: no judgment: {printable e.toString}"
    return 2

/-- List the closure of one module: the count line, then one path per line. -/
def listClosure (moduleArg : String) : IO UInt32 := do
  let label := printable s!"export-check: closure {moduleArg}"
  try
    let module := moduleArg.toName
    if module.isAnonymous then
      IO.eprintln s!"{label}: no judgment: not a name among the arguments"
      return 2
    let paths ← closurePaths module
    if let some path := paths.find? fun p => printable p != p then
      IO.eprintln s!"{label}: no judgment: a path is not one line: {printable path}"
      return 2
    let header := s!"{label}: {paths.size} modules"
    emit ("\n".intercalate (header :: paths.toList)) 0
  catch e =>
    IO.eprintln s!"{label}: no judgment: {printable e.toString}"
    return 2

end ExportCheck

open ExportCheck in
unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "faithful" :: moduleArg :: file :: target :: more =>
    judge "faithful" moduleArg [] (target :: more) fun module _ targets =>
      faithful module file targets
  | "statements" :: moduleArg :: file :: pinned :: target :: more =>
    judge "statements" moduleArg (pinned.splitOn ",") (target :: more)
      fun module pinned targets => statements module file pinned targets
  | ["empty", moduleArg] => judgeEmpty moduleArg
  | ["closure", moduleArg] => listClosure moduleArg
  | _ =>
    IO.eprintln usage
    return 2
