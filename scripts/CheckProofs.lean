/-
Proof-integrity checks for one module, run as
  lake env lean --run scripts/CheckProofs.lean --root <dir> --src <dir> <replay|axioms|syntax> <Module> [opts]
  lake env lean --run scripts/CheckProofs.lean --root <dir> --src <dir> challenge <Module> <name>...
  lake env lean --run scripts/CheckProofs.lean --root <dir> --src <dir> challenge-pre <Module> <name>...
  lake env lean --run scripts/CheckProofs.lean --root <dir> --src <dir> locate <Module> <theorem>
  lake env lean --run scripts/CheckProofs.lean --root <dir> --src <dir> signatures <Module> <target> [--budget <n>] <name>...

* `replay`: replays exactly `<Module>`'s constants through the kernel. An exact-name copy of
  `replayFromImports` from the toolchain's `LeanChecker.lean` (which looks modules up by prefix).
* `axioms`: every constant the module declares, private and `_`-prefixed included, may depend
  only on `propext` (from `Init.Core`), `Quot.sound` and `Classical.choice` (from `Init.Prelude`).
* `syntax`: parses the module's source with Lean's own frontend, so syntax the file defines is
  honoured, and rejects an `example`, an `axiom`, an `unsafe` declaration, a `prelude` header
  and `set_option debug.skipKernelTC`.

* `challenge`: a statement-fidelity challenge module (R17) may hold only theorems: its source
  uses an allow-list of commands, its constants an allow-list of theorems named by the caller
  (plus compiler-generated constants under them).

* `forbidden <Module> <name>...` (R5): imports `<Module>` at the private level, without enabling
  initializers, and refuses each constant `<Module>` declares whose type-and-value closure (theorem
  values read with `allowOpaque := true`, across modules) contains a listed name. A listed name
  absent from the environment is skipped.

* `forbidden-names <name> <Module> [<name> <Module>...]` (R6): refuses a name its module does not
  declare, so a renamed or missing constant cannot turn the ban into a silent no-op.

* `challenge-pre`: the first half of `challenge` (R19): imports, scope-applying parse, macro
  expansion and every refusal, from the source and the header environment alone. It needs no
  `.olean` of the challenge and elaborates none of the challenge's own commands (an imported module's
  initializers do run, as the header's imports are processed), so `fidelity.sh` runs it before
  anything is built.

* `candidate-pre <Module> [--target <theorem>] [--original <path>]` (R28): best-effort lint, not a
  security layer. It parses and macro-expands `<Module>` without elaborating any command (only
  `open`, `namespace`, `section` and `end` run) and refuses what is off two allow-lists (commands:
  declarations, scope commands, `variable`, `universe`, `set_option`, `attribute`, `lemma`, `.. in`;
  attributes: `simp`, `instance`, `ext`, ...), any code-running keyword by atom anywhere in the
  unexpanded tree (`run_tac`, `run_conv`, `by_elab`, `eval%`, `native_decide`, ...), a `--target`
  proof that is not a single term, a target whose modifiers, attributes, docstring or signature
  differ from `--original`'s, and a command sequence that differs from it. It does NOT stop code that
  runs at elaboration with no banned keyword (a Mathlib tactic's configuration is evaluated), and the
  header's imports are processed with initializers enabled, so an imported module's initializers run.
  Two things bound that: every sibling is pre-passed in import order (a sibling that declares a
  macro, an initializer or an attribute is refused before any importer is parsed), and the
  initializer scan below. bwrap bounds the rest.

* `locate <Module> <theorem>` (R13): where the worker splices a candidate. Parses `<Module>` like
  `candidate-pre` (no command elaborated) and prints `locate <theorem> <start> <end> <sorry|other>`,
  the UTF-8 byte range of the target's body term and whether it is `sorry` or `by sorry`, then
  `locate-line <theorem> <line>`, the line of its `theorem` or `lemma` keyword. A target declared
  0 or 2+ times, a non-`:=` value or a CRLF file is refused as `locate: <theorem>: <reason>`.

* `signatures <Module> <target> [--budget <n>] <name>...` (D3 R5): the worker's lookup. Elaborates
  `<Module>`'s text before `<target>`'s declaration (a `module` line blanked, `public section` read as
  `section`, `public`/`meta` imports read as `import`) and prints, per name, `KNOWN <name> -> <constant> :
  <type>`, `UNKNOWN <name>; nearest:` with up to 6 nearest constants, or nothing for a local name, then
  `signatures: done <n>`. A missing source or an error from the header or prefix is refused as
  `signatures: <module>: <reason>`. It runs after a failed build, so the target's `.olean` may be absent.

* the initializer scan: before `syntax`, `challenge`, `challenge-pre`, `candidate-pre`, `locate` and `signatures` enable
  initializers, the import closure is read (`readModuleDataParts`, which runs nothing) and a module
  whose `.olean` lies under `<root>/.lake/build/lib/lean` and carries a `regularInitAttr` or
  `builtinInitAttr` entry is refused, as `<mode>: <module>: imports <M>, which registers an
  initializer`. A build can install such an entry without any `initialize` in the source, and it
  would otherwise run inside the mode and forge its success line.

* `candidate <Module> <theorem> [<name> <module>]...` (R28): the verdict mode. Imports `<Module>`
  and the listed modules at the private level with initializers disabled and no extensions loaded
  (it never calls `enableInitializersExecution`), requires the target to be a theorem declared by
  `<Module>`, prints `candidate: type-hash <n>` (the hash of the `repr` of the target's type, which
  sees binder info, unlike `Expr.hash`), then refuses a target axiom outside the permitted three and
  any listed name in the target's own closure. Its axiom check is the real gate for native
  evaluation.

Exit status 1 on any finding or error, 0 otherwise.
-/
import Lean

open Lean Elab Frontend

/-! ### replay -/

unsafe def replayExact (module : Name) : IO Unit := do
  let mFile ← findOLean module
  unless (← mFile.pathExists) do
    throw <| IO.userError s!"object file '{mFile}' of module {module} does not exist"
  -- Load all module data parts (exported, server, private).
  let mut fnames := #[mFile]
  let sFile := OLeanLevel.server.adjustFileName mFile
  if (← sFile.pathExists) then
    fnames := fnames.push sFile
    let pFile := OLeanLevel.private.adjustFileName mFile
    if (← pFile.pathExists) then
      fnames := fnames.push pFile
  let parts ← readModuleDataParts fnames
  if h : parts.size = 0 then throw <| IO.userError "failed to read module data" else
  let (mod, _) := parts[0]
  let (_, s) ← importModulesCore mod.imports |>.run
  let env ← finalizeImport s mod.imports {} 0 false false (isModule := true)
  let mut newConstants := {}
  -- Constants of the last ("most private") part, which subsumes all prior ones.
  for name in parts[parts.size-1].1.constNames, ci in parts[parts.size-1].1.constants do
    newConstants := newConstants.insert name ci
  discard <| env.toKernelEnv.replay newConstants
  env.freeRegions

/-! ### axioms -/

namespace CheckProofs

/-- Copy of the toolchain's `Lean.CollectAxioms.State`. -/
structure State where
  /-- Cache mapping constants to their (sorted) axiom dependencies. -/
  seen   : NameMap (Array Name) := {}
  /-- Axioms accumulated for the current constant being processed. -/
  axioms : NameSet := {}

abbrev M := ReaderT Environment $ StateM State

def runM (env : Environment) (x : M α) : α :=
  x.run env |>.run' {}

def insertArray (s : NameSet) (axs : Array Name) : NameSet :=
  axs.foldl (init := s) fun acc ax => acc.insert ax

/-- Copy of the toolchain's `Lean.CollectAxioms.collect` with the pre-computed-axioms lookup
removed: every constant is walked from its body. The `ConstantInfo` match has no wildcard, so a
new variant fails to compile instead of being skipped. -/
partial def collect (c : Name) : M Unit := do
  let env ← read
  let s ← get
  if let some axs := s.seen.find? c then
    modify fun s => { s with axioms := insertArray s.axioms axs }
    return
  -- Recurse with a fresh accumulator; the sentinel stops inductive <-> constructor cycles.
  let savedAxioms := s.axioms
  modify fun s => { s with axioms := {}, seen := s.seen.insert c #[] }
  let collectExpr (e : Expr) : M Unit := e.getUsedConstants.forM collect
  match env.checked.get.find? c with
  | some (.axiomInfo v)  =>
      modify fun s => { s with axioms := s.axioms.insert c }
      collectExpr v.type
  | some (.defnInfo v)   => collectExpr v.type *> collectExpr v.value
  | some (.thmInfo v)    => collectExpr v.type *> collectExpr v.value
  | some (.opaqueInfo v) => collectExpr v.type *> collectExpr v.value
  | some (.quotInfo _)   => pure ()
  | some (.ctorInfo v)   => collectExpr v.type
  | some (.recInfo v)    => collectExpr v.type
  | some (.inductInfo v) => collectExpr v.type *> v.ctors.forM collect
  | none                 => pure ()
  let collected := (← get).axioms
  let result := collected.toArray.qsort Name.lt
  modify fun s => { s with
    seen   := s.seen.insert c result
    axioms := insertArray savedAxioms result
  }

/-- The module an axiom must come from to be permitted. -/
def permittedOrigin? (ax : Name) : Option Name :=
  if ax == ``propext then some `Init.Core
  else if ax == ``Quot.sound || ax == ``Classical.choice then some `Init.Prelude
  else none

/-- A permitted axiom must carry a permitted name *and* come from the module that owns it, so a
module that redeclares `propext` is not trusted. -/
def isPermitted (env : Environment) (ax : Name) : Bool :=
  match permittedOrigin? ax, env.getModuleIdxFor? ax with
  | some origin, some idx => env.header.moduleNames[idx.toNat]? == some origin
  | _, _ => false

end CheckProofs

unsafe def checkAxioms (module : Name) : IO UInt32 := do
  let env ← importModules #[{module}] {} (loadExts := false) (level := .private)
  let some idx := env.getModuleIdx? module
    | throw <| IO.userError s!"module {module} is not in its own environment"
  let some data := env.header.moduleData[idx.toNat]?
    | throw <| IO.userError s!"no module data for {module}"
  let names := data.constNames
  -- One shared state: a dependency's axioms are computed once for the whole module.
  let offences := CheckProofs.runM env do
    let mut out : Array (Name × Name) := #[]
    for n in names do
      CheckProofs.collect n
      let some axs := (← get).seen.find? n | panic! s!"'{n}' not in seen after collect"
      for a in axs do
        unless CheckProofs.isPermitted env a do
          out := out.push (n, a)
    return out
  for (n, a) in offences do
    IO.println s!"{n}: axiom {a} not permitted"
  IO.println s!"declarations {module} {names.size}"
  return if offences.isEmpty then 0 else 1

/-! ### syntax -/

/-- What a node forbids, if anything. `unsafe` is matched by node kind (the declaration modifier
and the term), not by atom: Aesop's `unsafe` rule phase is an atom of its own syntax and is not a
finding. `example` and `axiom` are command kinds, so an identifier or string spelled the same is
not a match; `prelude` is a keyword atom of the header. -/
def forbiddenWhat? (stx : Syntax) : Option String :=
  match stx with
  | .atom _ "prelude" => some "prelude"
  | .node _ k args =>
    if k == ``Lean.Parser.Command.example then some "example"
    else if k == ``Lean.Parser.Command.unsafe || k == ``Lean.Parser.Term.unsafe then some "unsafe"
    else if k == ``Lean.Parser.Command.axiom then some "axiom"
    else if k.eraseMacroScopes.getString! == "set_option" && args.any (·.getId == `debug.skipKernelTC)
    then some "set_option debug.skipKernelTC"
    else none
  | _ => none

/-- Findings under `stx`, each with its position; a node without one is kept and reported at
line 0 rather than dropped. -/
partial def forbiddenIn (stx : Syntax) (acc : Array (Option String.Pos.Raw × String)) :
    Array (Option String.Pos.Raw × String) :=
  let acc := match forbiddenWhat? stx with
    | some what => acc.push (stx.getPos?, what)
    | none => acc
  stx.getArgs.foldl (fun a c => forbiddenIn c a) acc

/-- Split one `<option>=<value>` argument. The value stays a string: `reparseOptions` types it
against the declared option, as `lean -D` does. -/
def parseOption (arg : String) : Except String (Name × String) :=
  match arg.splitOn "=" with
  | [key, value] =>
    if key.isEmpty || value.isEmpty then .error s!"malformed option '{arg}'"
    else .ok (key.toName, value)
  | _ => .error s!"malformed option '{arg}': expected <option>=<value>"

/-- A source file run through Lean's frontend: where it was, its commands, and whether an error
message (already printed) came out of the run. -/
structure Elaborated where
  path : System.FilePath
  inputCtx : Parser.InputContext
  commands : Array Syntax
  header : Syntax
  failed : Bool
  /-- The info trees the run collected, one or more per command. -/
  trees : PersistentArray InfoTree

/-- The line of a position; a node without one is reported at line 0 rather than dropped. -/
def Elaborated.lineOf (e : Elaborated) (pos : Option String.Pos.Raw) : Nat :=
  match pos with
  | some p => (e.inputCtx.fileMap.toPosition p).line
  | none => 0

/-- Elaborate `input`, the source of `<module>` read from `path`, with `raw` typed like `lean -D`,
printing every error message. `none` means the options were rejected (reported on stderr). -/
unsafe def elaborateInput (module : Name) (path : System.FilePath) (input : String)
    (raw : Options) : IO (Option Elaborated) := do
  let inputCtx := Parser.mkInputContext input path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  -- Imported syntax extensions are only live once initializers may run.
  enableInitializersExecution
  let (env, messages) ← processHeader header {} messages inputCtx (mainModule := module)
  -- Typed like `lean -D`, after the imports registered their options: an unknown name or an
  -- ill-typed value fails with Lean's own message.
  let opts ← try Lean.Language.Lean.reparseOptions raw catch e =>
    IO.eprintln s!"{e}"
    return none
  -- Info trees are what the challenge's `ran` check reads, so collection is switched on here
  -- rather than left to the default.
  let cmdState := { Command.mkState env messages opts with infoState := { enabled := true } }
  let s ← IO.processCommands inputCtx parserState cmdState
  let mut failed := false
  for m in s.commandState.messages.toList do
    if m.severity == .error then
      IO.println (← m.toString)
      failed := true
  return some { path, inputCtx, commands := s.commands, header, failed
                trees := s.commandState.infoState.trees }

/-- Parse and elaborate `<module>`'s source. -/
unsafe def elaborateSource (module : Name) (raw : Options) : IO (Option Elaborated) := do
  let path ← findLean (← getSrcSearchPath) module
  elaborateInput module path (← IO.FS.readFile path) raw

unsafe def checkSyntax (module : Name) (optArgs : List String) : IO UInt32 := do
  let mut raw : Options := {}
  for arg in optArgs do
    match parseOption arg with
    | .ok (k, v) => raw := raw.insert k (.ofString v)
    | .error msg =>
      IO.eprintln msg
      return 1
  let some e ← elaborateSource module raw | return 1
  let mut rc : UInt32 := if e.failed then 1 else 0
  let mut found := forbiddenIn e.header #[]
  for c in e.commands do
    found := forbiddenIn c found
  for (pos, what) in found do
    IO.println s!"{e.path}:{e.lineOf pos}: forbidden command {what}"
    rc := 1
  return rc

/-! ### challenge -/

/-- Is `s` the string `<pre><digits>`? -/
def isNumbered (pre s : String) : Bool :=
  s.startsWith pre && s.length > pre.length && (s.drop pre.length).all Char.isDigit

/-- Constants Lean generates under a theorem, which comparator compares transitively with it: a
matcher (`<thm>.match_1`, by the matcher extension), or a theorem or definition whose last name
component is `_proof_<n>`, `_auto_<n>` or `match_<n>`. Anything else under the prefix (a
hand-made `<thm>._d`, an axiom, an opaque, an inductive) is not compiler-generated. -/
def isGeneratedUnder (env : Environment) (thm n : Name) (ci : ConstantInfo) : Bool :=
  thm.isPrefixOf n && n != thm &&
    (Lean.Meta.isMatcherCore env n ||
      ((ci.isTheorem || ci.isDefinition) && n.isStr &&
        (isNumbered "_proof_" n.getString! || isNumbered "_auto_" n.getString! ||
          isNumbered "match_" n.getString!)))

def constKind : ConstantInfo → String
  | .axiomInfo _  => "axiom"
  | .defnInfo _   => "definition"
  | .thmInfo _    => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _   => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _   => "constructor"
  | .recInfo _    => "recursor"

/-- Syntax kinds that are metaprogramming, with the name a refusal reports. Each kind was found by
parsing a sample of the construct (`#eval`-style `#` commands are matched by their first atom
instead, below; quotations and `Qq` by kind shape):
`run_tac` is `Lean.Parser.Tactic.runTac`; `run_cmd`, `run_elab`, `run_meta` are `Lean.runCmd`,
`Lean.runElab`, `Lean.runMeta`; `by_elab` is `Lean.byElab`; `elab`, `elab_rules`, `macro`,
`macro_rules`, `syntax` are `Lean.Parser.Command.<same>`; `declare_syntax_cat` is
`Lean.Parser.Command.syntaxCat`; `notation` is `Lean.Parser.Command.notation`, and `infixl`,
`prefix` and the other mixfix forms are `Lean.Parser.Command.mixfix`. -/
def metaKinds : List (Name × String) := [
  (`Lean.Parser.Tactic.runTac, "run_tac"), (`Lean.runCmd, "run_cmd"),
  (`Lean.runElab, "run_elab"), (`Lean.runMeta, "run_meta"), (`Lean.byElab, "by_elab"),
  (`Lean.Parser.Command.elab, "elab"), (`Lean.Parser.Command.elab_rules, "elab_rules"),
  (`Lean.Parser.Command.macro, "macro"), (`Lean.Parser.Command.macro_rules, "macro_rules"),
  (`Lean.Parser.Command.syntax, "syntax"), (`Lean.Parser.Command.syntaxCat, "declare_syntax_cat"),
  (`Lean.Parser.Command.notation, "notation"), (`Lean.Parser.Command.mixfix, "notation")]

/-- Term elaborators that evaluate code, by syntax kind; refused in a challenge like the R17
kinds. `Mathlib.Meta.eval_expr` is Mathlib's `eval%` (it ran IO and froze the value; the kind was
found by dumping the parse of a sample against built Mathlib); `Lean.includeStr` is core's
`include_str`, which reads a file named by an evaluated path. Mathlib is not in the test
fixture, so the suite declares a stand-in syntax of this kind name. Add a kind here when a
reviewed library term elaborator is found to run code. -/
def codeEvaluatingTermKinds : List (Name × String) :=
  [(`Mathlib.Meta.eval_expr, "eval%"), (`Lean.includeStr, "include_str")]

/-- The metaprogramming a node is, if any. A `#` command is a node whose first atom is `#` and a
letter (`#eval`, `#check`, `#print`, `#guard_msgs`, ...). `#[` is a term and stays allowed;
`#v[` (a `Vector` literal) also starts `#` and a letter, so it is refused too (fail closed).
A quotation is any kind whose last component ends in `quot` (probed: `Term.quot`,
`Term.precheckedQuot`, `Term.dynamicQuot`, `Tactic.quot`, `Command.quot`). A `Qq` quotation or
`Qq` macro is any kind under the `Qq` root namespace; Qq is not in the core-only test fixture, so
that rule is read from Qq's source, not probed. -/
def metaWhat? (stx : Syntax) : Option String :=
  match stx with
  | .node _ k args =>
    let k := k.eraseMacroScopes
    match (metaKinds ++ codeEvaluatingTermKinds).lookup k with
    | some what => some what
    | none =>
      if k.getRoot == `Qq then some "Qq quotation"
      else if k.isStr && k.getString!.toLower.endsWith "quot" then some "quotation"
      else match args[0]? with
        | some (Syntax.atom _ a) =>
          if a.startsWith "#" && (a.drop 1).front.isAlpha then some a else none
        | _ => none
  | _ => none

/-- Metaprogramming under `stx`, each with its position. A found node is not descended into. -/
partial def metaIn (stx : Syntax) (acc : Array (Option String.Pos.Raw × String)) :
    Array (Option String.Pos.Raw × String) :=
  match metaWhat? stx with
  | some what => acc.push (stx.getPos?, what)
  | none => stx.getArgs.foldl (fun a c => metaIn c a) acc

/-- Positions in a `declModifiers` node: 0 doc comment, 1 attributes, 2 visibility (`private`),
3 `protected`, 4 `meta` or `noncomputable`, 5 `unsafe`, 6 `partial` or `nonrec`. A challenge
theorem may fill 0, 2 and 3. -/
def attributesIdx : Nat := 1
def firstDisallowedModifierIdx : Nat := 4

/-- The name a refused command is reported under; `none` for a command a challenge may hold:
`/-! -/`, `namespace`, `section`, `end`, `open` (not `open ... in`), the end-of-input marker and
a `theorem` with at most a doc comment, `private` and `protected`. -/
def challengeRefusal? (stx : Syntax) : Option String :=
  let k := stx.getKind.eraseMacroScopes
  if k == ``Lean.Parser.Command.declaration then
    let mods := stx[0]
    let decl := stx[1]
    if decl.getKind != ``Lean.Parser.Command.theorem then
      match decl.getKind.getString! with
      | "definition" => some "def"
      | s => some s
    else if !mods[attributesIdx].getArgs.isEmpty then some "theorem with attributes"
    else if (mods.getArgs.extract firstDisallowedModifierIdx mods.getNumArgs).any
        (!·.getArgs.isEmpty) then
      some "theorem with modifiers"
    else none
  else if k.getPrefix == `Lean.Parser.Command &&
      ["moduleDoc", "namespace", "section", "end", "open", "eoi"].contains k.getString! then none
  else some k.getString!

/-- Findings of the syntax pass: every command a challenge may not hold. -/
def commandFindings (e : Elaborated) : Array String :=
  e.commands.filterMap fun c => (challengeRefusal? c).map fun kind =>
    s!"check-proofs: {e.path}:{e.lineOf c.getPos?}: {kind} command is not allowed in a challenge"

/-- Findings of the constant pass over the module's own constants, and how many of the given
theorems were declared. -/
def constantFindings (env : Environment) (constNames : Array Name) (names : List Name) :
    Array String × Nat := Id.run do
  let mut out : Array String := #[]
  let mut declared : NameSet := {}
  for n in constNames do
    let some ci := env.find? n
      | out := out.push s!"check-proofs: {n} not found in its own environment"
        continue
    if isPrivateName n then
      out := out.push s!"check-proofs: {n} is private"
    else if names.any (isGeneratedUnder env · n ci) then
      continue
    else if ci.isTheorem then
      if names.contains n then declared := declared.insert n
      else out := out.push s!"check-proofs: {n} is a theorem but not in theorem_names"
    else
      out := out.push s!"check-proofs: {n} is a {constKind ci}, not a theorem"
  for n in names do
    unless declared.contains n do
      out := out.push s!"check-proofs: {n} is in theorem_names but not declared"
  return (out, declared.size)

/-- Extensions whose entries a faithful challenge may add, by user-facing name (a private
extension's mangled prefix is stripped). Every other persistent extension holding an entry for
the module is a refusal: an instance, notation, macro, simp lemma, attribute or initializer added
from inside a statement (for example by `run_tac`) lands in one. Each entry below is written by
elaborating an allowed theorem, not by anything the author can add. -/
def allowedExtensions : List Name := [
  -- source position of every declaration
  `Lean.declRangeExt,
  -- doc comments of declarations and of the module
  `Lean.docStringExt, `Lean.moduleDocExt,
  -- the namespaces of the declared names, and `protected` (allowed on a theorem; it changes name
  -- resolution only)
  `Lean.namespacesExt, `Lean.protectedExt,
  -- the matcher a `match` in a statement creates, with the attributes Lean gives it
  `Lean.Meta.Match.Extension.extension, `reducibilityCore, `Lean.Compiler.inlineAttrs,
  -- bookkeeping Lean writes for every module: axioms used (`sorry` in a challenge), package,
  -- imported modules used, deprecation marker
  `Lean.exportedAxiomsExt, `Lean.modPkgExt, `Lean.extraModUses, `Lean.deprecatedModuleExt]

/-- The constants named by an allowed extension's entries, read by its entry type; an extension
whose entries name no constant reads as empty. Entries of `declRangeExt`, `docStringExt`,
`reducibilityCore` and `inlineAttrs` are `(Name × _)`, of `protectedExt` a `Name`, of the matcher
extension a `Match.Extension.Entry` (name first). Not readable, so unchecked: `moduleDocExt`
(module docs), `namespacesExt` (namespaces, not constants), `exportedAxiomsExt` (axioms the
module uses, `sorryAx` among them), `modPkgExt`, `extraModUses` and `deprecatedModuleExt`
(package, imported modules, deprecation marker). -/
unsafe def namedConstants (ext : Name) (entries : Array EnvExtensionEntry) : Array Name :=
  if [`Lean.declRangeExt, `Lean.docStringExt, `reducibilityCore,
      `Lean.Compiler.inlineAttrs].contains ext then
    entries.map fun e => (unsafeCast e : Name × Unit).1
  else if ext == `Lean.protectedExt then
    entries.map fun e => (unsafeCast e : Name)
  else if ext == `Lean.Meta.Match.Extension.extension then
    entries.map fun e => (unsafeCast e : Lean.Meta.Match.Extension.Entry).name
  else #[]

/-- Findings of the extension pass: every persistent environment extension, off the allow-list,
that holds an entry for the module, and every allowed one whose entries name a constant the
module does not declare. -/
unsafe def extensionFindings (env : Environment) (idx : ModuleIdx) (module : Name)
    (declared : NameSet) : IO (Array String) := do
  let mut out : Array String := #[]
  for ext in (← persistentEnvExtensionsRef.get) do
    let entries := ext.getModuleEntries env idx
    let name := privateToUserName ext.name
    if entries.isEmpty then continue
    if !allowedExtensions.contains name ||
        (namedConstants name entries).any (!declared.contains ·) then
      out := out.push s!"check-proofs: {module} adds {ext.name} entries"
  return out

/-- Roots a challenge may import from: the toolchain and Mathlib. A project module is not here, so
a macro or elaborator the project defines cannot reach a challenge through an import. -/
def allowedImportRoots : List Name := [`Init, `Std, `Lean, `Mathlib]

/-- Findings of the import pass, read from Lean's parsed header: every import (the implicit `Init`
included) whose root is not allowed. -/
def importFindings (path : System.FilePath) (header : HeaderSyntax) : Array String :=
  (Elab.headerToImports header).filterMap fun i =>
    if allowedImportRoots.contains i.module.getRoot then none
    else some s!"check-proofs: {path}: challenge imports {i.module}; only Init, Std, Lean and Mathlib may be imported"

/-- Does `stx` hold any atom or identifier? An empty optional node does not. -/
partial def hasContent (stx : Syntax) : Bool :=
  match stx with
  | .atom .. | .ident .. => true
  | .node _ _ args => args.any hasContent
  | .missing => false

/-- Is `k` a syntax kind that holds tactics or termination arguments? By kind prefix, not a list:
every tactic is under `Lean.Parser.Tactic` (`tacticSeq` included) and `termination_by` and
`decreasing_by` are under `Lean.Parser.Termination`. Outside those prefixes: `by` (`byTactic`,
and `byTactic'` as a declaration body) and the tactic auto-parameter `(h : P := by tac)`
(`binderTactic`). Found by dumping the parse of each form. -/
def isTacticKind (k : Name) : Bool :=
  (`Lean.Parser.Tactic).isPrefixOf k || (`Lean.Parser.Termination).isPrefixOf k ||
    [``Lean.Parser.Term.byTactic, ``Lean.Parser.Term.byTactic',
      ``Lean.Parser.Term.binderTactic].contains k

/-- Every tactic block under `stx` (outermost only): code the challenge's author wrote that runs
during elaboration. A node of a termination kind counts only when it holds a token, since the
empty `Termination.suffix` is on every declaration. -/
partial def tacticIn (stx : Syntax) (acc : Array (Option String.Pos.Raw)) :
    Array (Option String.Pos.Raw) :=
  if isTacticKind stx.getKind && hasContent stx then acc.push stx.getPos?
  else stx.getArgs.foldl (fun a c => tacticIn c a) acc

/-- `n` and each of its prefixes, longest first, ending with the anonymous name. -/
def namePrefixes : Name → List Name
  | .anonymous => [.anonymous]
  | n@(.str p _) => n :: namePrefixes p
  | n@(.num p _) => n :: namePrefixes p

/-- Is `stx` the body a challenge theorem may have: `sorry`, or `@<name>` where `<name>` resolves
(from the namespace the theorem is in, outward) to a theorem declared earlier in the challenge? -/
def bodyAllowed (declared : NameSet) (ns : Name) (stx : Syntax) : Bool :=
  if stx.getKind == ``Lean.Parser.Term.sorry then true
  else if stx.getKind == ``Lean.Parser.Term.explicit then
    match stx[1] with
    | .ident _ _ id _ =>
      (namePrefixes ns).any fun p => declared.contains (p ++ id)
    | _ => false
  else false

/-- The body of a theorem's `declVal`, if it has the simple form with no `termination_by`,
`decreasing_by` or `where`: the body term, else none. -/
def simpleBody? (val : Syntax) : Option Syntax :=
  if val.getKind == ``Lean.Parser.Command.declValSimple && !hasContent val[2] &&
      !hasContent val[3] then some val[1] else none

/-- Expand the macros under `stx` except inside tactic syntax, which is refused whole: expanding a
tactic macro can recurse for ever (`trivial` is defined in terms of itself) and its expansion is
never read. Core's `expandMacros` stops at `by` only, so a tactic auto-parameter is expanded. -/
partial def expandOutsideTactics (stx : Syntax) : MacroM Syntax :=
  withRef stx do
    match stx with
    | .node info k args =>
      if isTacticKind k then return stx
      else match (← expandMacro? stx) with
        | some stxNew => expandOutsideTactics stxNew
        | none => return .node info k (← Macro.withIncRecDepth stx <| args.mapM expandOutsideTactics)
    | stx => return stx

/-- The fully qualified name a declaration `id` gets in `scope`: `_root_` escapes the namespace. -/
def declFullName (scope : Command.Scope) (id : Name) : Name :=
  if (`_root_).isPrefixOf id then id.replacePrefix `_root_ .anonymous
  else scope.currNamespace ++ id

/-- What the pre-pass found: its findings, and the commands it parsed. -/
structure PrePass where
  findings : Array String
  elaborated : Elaborated

/-- The scope commands, which elaborate no declaration and which later commands' parsing depends
on (`open Nat` activates Nat's scoped notation). -/
def isScopeCommand (stx : Syntax) : Bool :=
  [``Lean.Parser.Command.open, ``Lean.Parser.Command.namespace, ``Lean.Parser.Command.section,
    ``Lean.Parser.Command.end].contains stx.getKind

/-- Parse `input` as `<module>` one command at a time, elaborating none: `step` sees each command
with the scope it was parsed under and the value it threads, and applies a scope command itself
(`elabCommandAtFrontend`). The header's imports are processed with initializers enabled, as the
parse of a module that uses imported syntax needs, so an imported module's initializers run here;
nothing in `<module>` itself is run. Returns the threaded value, the commands (the end-of-input
marker included), the header and every error message. -/
unsafe def parseWithoutElab {σ : Type} (module : Name) (path : System.FilePath) (input : String)
    (init : σ) (step : Parser.InputContext → Syntax → Command.Scope → σ → FrontendM σ) :
    IO (σ × Array Syntax × Syntax × Array String) := do
  let inputCtx := Parser.mkInputContext input path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  enableInitializersExecution
  let (env, messages) ← processHeader header {} messages inputCtx (mainModule := module)
  let st : Frontend.State := { commandState := Command.mkState env messages {}, parserState,
                               cmdPos := 0 }
  let loop : FrontendM σ := do
    let mut acc := init
    repeat
      updateCmdPos
      let cmdState ← getCommandState
      let scope := cmdState.scopes.head!
      let pmctx := { env := cmdState.env, options := scope.opts,
                     currNamespace := scope.currNamespace, openDecls := scope.openDecls }
      let (cmd, ps, msgs) := Parser.parseCommand inputCtx pmctx (← getParserState) cmdState.messages
      modify fun s => { s with commands := s.commands.push cmd }
      setParserState ps
      setMessages msgs
      if Parser.isTerminalCommand cmd then break
      acc ← step inputCtx cmd scope acc
    return acc
  let (acc, s) ← (loop.run { inputCtx }).run st
  let mut errors : Array String := #[]
  for m in s.commandState.messages.toList do
    if m.severity == .error then errors := errors.push (← m.toString)
  return (acc, s.commands, header, errors)

/-- One command of a challenge's pre-pass: the findings so far and the theorems declared so far,
updated by this command. Refuses any R17 metaprogramming or code-evaluating term kind, a command a
challenge may not hold, a theorem body other than `sorry` or `@<earlier theorem>`, and any `by`
block, on the expanded syntax of each theorem. -/
unsafe def challengeStep (path : System.FilePath) (inputCtx : Parser.InputContext)
    (cmd : Syntax) (scope : Command.Scope) (acc : Array String × NameSet) :
    FrontendM (Array String × NameSet) := do
  let (out, declared) := acc
  let mut out := out
  let lineAt (pos : Option String.Pos.Raw) : String :=
    s!"{path}:{(inputCtx.fileMap.toPosition (pos.getD 0)).line}"
  let refused := (challengeRefusal? cmd).isSome
  for (pos, what) in metaIn cmd #[] do
    out := out.push s!"check-proofs: {lineAt pos}: {what} is not allowed in a challenge"
  if refused || !(metaIn cmd #[]).isEmpty then return (out, declared)
  if isScopeCommand cmd then
    elabCommandAtFrontend cmd
    return (out, declared)
  -- The allow-list leaves only a module doc comment, `eoi` and theorems; read theorems only.
  unless cmd.getKind == ``Lean.Parser.Command.declaration do return (out, declared)
  -- A theorem: expand the macros of its signature and value (not the command itself, which
  -- turns a dotted name into `namespace`/`end`). tactic syntax is refused whatever it holds, so
  -- `expandOutsideTactics` never expands inside it.
  let decl := cmd[1]
  let result ← try
      pure (Except.ok (← runCommandElabM (liftMacroM do
        return (← expandOutsideTactics decl[2], ← expandOutsideTactics decl[3]))))
    catch e => pure (Except.error s!"{e}")
  let (sig, val) ← match result with
    | .ok pair => pure pair
    | .error msg =>
      out := out.push s!"check-proofs: {lineAt cmd.getPos?}: macro expansion failed: {msg}"
      return (out, declared)
  for part in [sig, val] do
    for (pos, what) in metaIn part #[] do
      out := out.push s!"check-proofs: {lineAt pos}: {what} is not allowed in a challenge"
    for pos in tacticIn part #[] do
      out := out.push s!"check-proofs: {lineAt pos}: tactic blocks are not allowed in a challenge"
  let ns := scope.currNamespace
  match simpleBody? val with
  | some body =>
    unless bodyAllowed declared ns body do
      out := out.push s!"check-proofs: {lineAt val.getPos?}: a challenge theorem's proof must be sorry"
  | none =>
    out := out.push s!"check-proofs: {lineAt val.getPos?}: a challenge theorem's proof must be sorry"
  let id := decl[1][0].getId
  let full := declFullName scope id
  return (out, declared.insert full)

/-- The pre-pass of a challenge, run before anything elaborates: parse each command in order,
applying `open`, `namespace`, `section` and `end` so scoped notation parses as it will elaborate,
and fully expand its macros (expansion has no IO); see `challengeStep` for what it refuses. A
parse, scope or expansion error is a finding. -/
unsafe def prePass (module : Name) (path : System.FilePath) (input : String) : IO PrePass := do
  let ((out, _), commands, header, errors) ←
    parseWithoutElab module path input (#[], ({} : NameSet)) (challengeStep path)
  return { findings := out ++ errors,
           elaborated := { path, inputCtx := Parser.mkInputContext input path.toString, commands,
                           header, failed := false, trees := {} } }

/-- Elaborators that run code the challenge's author supplied, by the `elaborator` name an info
node records. Each was found by elaborating a sample and dumping the names:
`run_tac` -> `Lean.Elab.Tactic.evalRunTac`; `run_cmd`, `run_elab`, `run_meta` as commands ->
`Lean.Elab.Command.elabRunCmd`, `elabRunElab`, `elabRunMeta`; `by_elab` (and the term form of
`run_elab`) -> `Lean.Elab.Term.elabRunElab`; `#eval` -> `Lean.Elab.Command.elabEval`;
`native_decide` -> `Lean.Elab.Tactic.evalNativeDecide` (read from the toolchain source, not
probed: it compiles and runs the proposition). `decide +native` is elaborated by `evalDecide` and
records no name of its own, so only the pre-pass's refusal of `by` stops it. A macro or notation that
expands to one of these leaves the same node, however the source spelled it. -/
def codeRunningElaborators : List Name := [
  `Lean.Elab.Tactic.evalRunTac, `Lean.Elab.Term.elabRunElab, `Lean.Elab.Command.elabRunCmd,
  `Lean.Elab.Command.elabRunElab, `Lean.Elab.Command.elabRunMeta, `Lean.Elab.Command.elabEval,
  `Lean.Elab.Tactic.evalNativeDecide]

/-- The elaborator and syntax of an info node that records one. Other node kinds (macro
expansions, options, field and completion info) elaborate nothing. -/
def elaboratorOf? : Info → Option (Name × Syntax)
  | .ofTacticInfo i  => some (i.elaborator, i.stx)
  | .ofTermInfo i    => some (i.elaborator, i.stx)
  | .ofCommandInfo i => some (i.elaborator, i.stx)
  | _                => none

/-- Findings of the `ran` pass: every info node a code-running elaborator handled. -/
def ranFindings (e : Elaborated) : Array String :=
  e.trees.foldl (init := #[]) fun acc t =>
    t.foldInfo (init := acc) fun _ info acc =>
      match elaboratorOf? info with
      | some (n, stx) =>
        if codeRunningElaborators.contains n then
          acc.push s!"check-proofs: {e.path}:{e.lineOf stx.getPos?}: {n} ran in a challenge"
        else acc
      | none => acc

/-- R19's pre-elaboration checks, shared by `challenge-pre` and `challenge`: the arguments, the
parsed header's imports, then the pre-pass. It reads the source and the header environment only,
so it needs no `.olean` of the challenge and elaborates none of the challenge's own commands. Prints its findings; the result
is the parsed names when every check passed. -/
unsafe def challengePre (module : Name) (wanted : List String) : IO (Option (List Name)) := do
  if wanted.isEmpty then
    IO.println "check-proofs: challenge needs at least one theorem name"
    return none
  let names := wanted.map String.toName
  let mut bad := false
  for (arg, n) in wanted.zip names do
    if n.isAnonymous then
      IO.println s!"check-proofs: {arg} is not a Lean name"
      bad := true
  if bad then return none
  -- Nothing the author wrote elaborates before these checks: imports are read from the parsed
  -- header, then the pre-pass parses and expands every command without elaborating it.
  let path ← findLean (← getSrcSearchPath) module
  let input ← IO.FS.readFile path
  let (header, _, _) ← Parser.parseHeader (Parser.mkInputContext input path.toString)
  let importFound := importFindings path header
  importFound.forM IO.println
  if !importFound.isEmpty then return none
  let pre ← prePass module path input
  pre.findings.forM IO.println
  let findings := commandFindings pre.elaborated
  findings.forM IO.println
  if !pre.findings.isEmpty || !findings.isEmpty then return none
  return some names

unsafe def checkChallenge (module : Name) (wanted : List String) : IO UInt32 := do
  let some names ← challengePre module wanted | return 1
  let path ← findLean (← getSrcSearchPath) module
  let input ← IO.FS.readFile path
  let some e ← elaborateInput module path input {} | return 1
  let ranFound := ranFindings e
  ranFound.forM IO.println
  if e.failed || !ranFound.isEmpty then return 1
  -- Private level, so a private constant is visible to be refused; extensions are loaded because
  -- `isMatcherCore` and the extension pass read them. Importing clears the initializer flag, so
  -- the second import sets it again.
  enableInitializersExecution
  let env ← importModules #[{module}] {} (loadExts := true) (level := .private)
  let some idx := env.getModuleIdx? module
    | throw <| IO.userError s!"module {module} is not in its own environment"
  let some data := env.header.moduleData[idx.toNat]?
    | throw <| IO.userError s!"no module data for {module}"
  let (constFindings, declared) := constantFindings env data.constNames names
  let extFindings ← extensionFindings env idx module
    (data.constNames.foldl (·.insert ·) {})
  (constFindings ++ extFindings).forM IO.println
  if constFindings.isEmpty && extFindings.isEmpty then
    IO.println s!"challenge {module} {declared} theorems"
    return 0
  return 1

/-! ### forbidden -/

namespace CheckProofs

/-- Constants an expression mentions directly. -/
def referencedBy (info : ConstantInfo) : Array Name :=
  let fromType := info.type.getUsedConstants
  let fromValue := match info.value? (allowOpaque := true) with
    | some v => v.getUsedConstants
    | none => #[]
  -- A constructor or recursor has no value; an inductive reaches its constructors, as `collect` does.
  let fromCtors := match info with
    | .inductInfo v => v.ctors.toArray
    | _ => #[]
  fromType ++ fromValue ++ fromCtors

/-- The listed names reachable from `root` through types and values, the root excluded. A walk that
finds none proves every constant it visited reaches none (each one's closure lies inside the
walk's), so those go into `clean` and later walks skip them; this stays exact on the cycles between
an inductive and its constructors. -/
partial def reachedFrom (env : Environment) (listed : NameSet) (clean : NameSet) (root : Name) :
    Array Name × NameSet := Id.run do
  let mut visited : NameSet := NameSet.empty.insert root
  let mut stack : Array Name := #[root]
  let mut hits : Array Name := #[]
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    let some info := env.checked.get.find? n | continue
    for c in referencedBy info do
      if visited.contains c then continue
      visited := visited.insert c
      -- A listed name is a hit before it is a cache entry: a clean walk of a listed constant
      -- declared in this module must not hide a later citation of it.
      if listed.contains c then
        hits := hits.push c
      else if !clean.contains c then
        stack := stack.push c
  -- A listed root is never merged: its closure may cycle back to it (an inductive and its
  -- constructor), so "visited reaches none" holds only for a root that is not itself listed.
  let clean := if hits.isEmpty && !listed.contains root then
      visited.toList.foldl (fun acc n => if listed.contains n then acc else acc.insert n) clean
    else clean
  return (hits.qsort Name.lt, clean)

end CheckProofs

unsafe def checkForbidden (module : Name) (names : List String) : IO UInt32 := do
  if names.isEmpty then
    IO.println "check-proofs: forbidden needs at least one name"
    return 1
  -- No `enableInitializersExecution`: nothing the imported modules declare runs here.
  let env ← importModules #[{module}] {} (loadExts := false) (level := .private)
  let some idx := env.getModuleIdx? module
    | throw <| IO.userError s!"module {module} is not in its own environment"
  let some data := env.header.moduleData[idx.toNat]?
    | throw <| IO.userError s!"no module data for {module}"
  -- A listed name that is not in the environment cannot be reached, so it is dropped here.
  let listed := names.foldl (init := (NameSet.empty : NameSet)) fun acc n =>
    let name := n.toName
    if env.contains name then acc.insert name else acc
  let mut clean : NameSet := {}
  let mut found := false
  for declared in data.constNames do
    let (hits, clean') := CheckProofs.reachedFrom env listed clean declared
    clean := clean'
    for hit in hits do
      IO.println s!"forbidden: {declared} reaches {hit}"
      found := true
  return if found then 1 else 0

/-- `<name> <module>` pairs from a flat argument list; `who` names the mode in the error. -/
def pairUp (who : String) : List String → Except String (List (String × String))
  | [] => .ok []
  | [_] => .error s!"{who} takes <name> <module> pairs"
  | n :: m :: rest => (pairUp who rest).map ((n, m) :: ·)

/-- Split module names (duplicates dropped) into those with a built `.olean` and those without. A
root the search path does not know and a known root with no such file are both "without". -/
def partitionModules (modules : List String) : IO (List String × List String) := do
  let mut found : List String := []
  let mut missing : List String := []
  for module in modules.eraseDups do
    let ok ← try pure (← (← findOLean module.toName).pathExists) catch _ => pure false
    if ok then found := found ++ [module] else missing := missing ++ [module]
  return (found, missing)

/-- `forbidden-names`: each `(name, module)` pair must be declared by its module. A module that
does not exist is reported and left out; the rest are imported in one call, so one environment is
alive however many modules the list names. -/
unsafe def checkForbiddenNames (args : List String) : IO UInt32 := do
  let pairList ← match pairUp "forbidden-names" args with
    | .ok l => pure l
    | .error msg => IO.println s!"check-proofs: {msg}"; return 1
  if pairList.isEmpty then
    IO.println "check-proofs: forbidden-names needs at least one <name> <module> pair"
    return 1
  let (found, missing) ← partitionModules (pairList.map (·.2))
  for module in missing do
    IO.println s!"forbidden: unknown module {module}"
  let env ← importModules (found.toArray.map ({ module := ·.toName })) {} (loadExts := false)
  let mut bad := !missing.isEmpty
  for (name, module) in pairList do
    if missing.contains module then continue
    let declaredHere := match env.getModuleIdx? module.toName, env.getModuleIdxFor? name.toName with
      | some a, some b => a == b
      | _, _ => false
    unless declaredHere do
      IO.println s!"forbidden: unknown constant {name} in {module}"
      bad := true
  return if bad then 1 else 0

/-! ### candidate-pre and candidate -/

/-- Command kinds a proof module may hold, besides the declarations in `allowedDeclKinds`. Found by
parsing a sample of each: `noncomputable section` and `public section` are `Command.section`, and
`set_option .. in` and `open .. in` are `Command.in`, whose two commands are each checked. A
`lemma` is Mathlib's, whose parsed kind is plain `lemma` (it expands to a `theorem`); the core-only
suite declares a stand-in syntax of that kind. Anything
else is refused, `mutual` and `deriving instance` among it. -/
def allowedCommandKinds : List Name := [
  ``Lean.Parser.Command.namespace, ``Lean.Parser.Command.section, ``Lean.Parser.Command.end,
  ``Lean.Parser.Command.open, ``Lean.Parser.Command.variable, ``Lean.Parser.Command.universe,
  ``Lean.Parser.Command.set_option, ``Lean.Parser.Command.attribute,
  ``Lean.Parser.Command.moduleDoc, ``Lean.Parser.Command.eoi, `lemma]

/-- The declaration kinds a proof module may hold: `class` is a `structure` and `class inductive`
a `classInductive`. `axiom` and `example` are not here. -/
def allowedDeclKinds : List Name := [
  ``Lean.Parser.Command.theorem, ``Lean.Parser.Command.definition, ``Lean.Parser.Command.abbrev,
  ``Lean.Parser.Command.instance, ``Lean.Parser.Command.structure,
  ``Lean.Parser.Command.inductive, ``Lean.Parser.Command.classInductive,
  ``Lean.Parser.Command.opaque]

/-- Attributes a proof module may apply, by the name an `attrInstance` opens with (the identifier
of an `Attr.simple`, or the keyword atom of `simp`, `instance`, `ext`, `specialize`, `class`,
`default_instance` and `deprecated`; found by dumping the parse of each form). Every other
attribute is refused, `init`, `tactic`, `delab`, `app_unexpander`, `implemented_by`, `extern`,
`export`, `norm_num` and `positivity` among them: each registers code or changes what runs. -/
def allowedAttributes : List String := [
  "simp", "reducible", "irreducible", "semireducible", "instance", "ext", "inline", "noinline",
  "always_inline", "macro_inline", "specialize", "nolint", "class", "default_instance",
  "deprecated", "match_pattern", "inherit_doc"]

/-- Keywords that run code, refused wherever they appear in the unexpanded tree, tactic blocks
included: the tactic macros are never expanded (that can recurse for ever), so a library macro that
expands to one of these (Mathlib's `run_conv` is `run_tac`) is caught by its own keyword. -/
def codeRunningAtoms : List String := [
  "run_tac", "run_conv", "run_cmd", "run_elab", "run_meta", "by_elab", "eval%", "native_decide"]

/-- Identifiers that reach native evaluation: `native` is the config item of `decide +native` and
`(config := { native := true })`, and `ofReduceBool` and `reduceBool` are the axiom and primitive
behind `native_decide`. An over-refusal of any identifier spelled so. `candidate`'s axiom check is the
real gate for native evaluation; this only refuses early. -/
def codeRunningIdents : List String := [
  "native", "Lean.ofReduceBool", "Lean.reduceBool", "ofReduceBool", "reduceBool"]

/-- The first keyword or identifier of a node, to name a refused command. -/
partial def firstAtom? (stx : Syntax) : Option String :=
  match stx with
  | .atom _ a => some a.trimAscii.toString
  | .ident _ _ id _ => some id.toString
  | .node _ _ args => args.findSome? firstAtom?
  | .missing => none

/-- The name of the attribute an `attrInstance` applies, when it opens with an identifier or a
keyword; `none` when it opens with a node (Mathlib's `@[stacks 0001]`, a `choice`), which the
caller refuses. -/
def attributeName? (stx : Syntax) : Option String :=
  match stx[1].getArgs[0]? with
  | some (Syntax.ident _ _ id _) => some id.toString
  | some (Syntax.atom _ a) => some a
  | _ => none

/-- The refusal an attribute instance draws: a name off the allow-list, or, failing closed, an
attribute whose name cannot be read. -/
def attrRefusal? (stx : Syntax) : Option String :=
  if stx.getKind != ``Lean.Parser.Term.attrInstance then none
  else match attributeName? stx with
    | some a => if allowedAttributes.contains a then none else some s!"@[{a}]"
    | none => some s!"attribute of kind {stx[1].getKind}"

/-- Strip `.. in` wrappers: the command they run last. -/
partial def unwrapIn (cmd : Syntax) : Syntax :=
  if cmd.getKind == ``Lean.Parser.Command.in then unwrapIn cmd[2] else cmd

/-- The refusal a command draws from the allow-lists, if any, named by its first keyword. A
declaration is judged by its kind, and the two commands of `.. in` each by their own. -/
partial def commandRefusal? (stx : Syntax) : Option String :=
  let k := stx.getKind.eraseMacroScopes
  if k == ``Lean.Parser.Command.declaration then
    if allowedDeclKinds.contains stx[1].getKind then none
    else some ((firstAtom? stx[1]).getD stx[1].getKind.toString)
  else if k == ``Lean.Parser.Command.in then
    -- `.. in` expands in Lean to a scope command run around the inner one, which the pre-pass does
    -- not model, so a scope command under it would desynchronise the pre-pass from the build.
    if [``Lean.Parser.Command.namespace, ``Lean.Parser.Command.section,
        ``Lean.Parser.Command.end].contains (unwrapIn stx).getKind then
      some s!"{(firstAtom? (unwrapIn stx)).getD "scope command"} under `in`"
    else (commandRefusal? stx[0]).orElse fun _ => commandRefusal? stx[2]
  else if allowedCommandKinds.contains k then none
  else some ((firstAtom? stx).getD k.toString)

/-- What a node is, if it is refused in a candidate: the `unsafe`, `axiom`, `example`,
`prelude` and `debug.skipKernelTC` forms `syntax` mode refuses, R17's metaprogramming kinds, a
`initialize` command, an attribute off the allow-list and a code-running keyword. -/
def candidateWhat? (stx : Syntax) : Option String :=
  match forbiddenWhat? stx with
  | some what => some what
  | none =>
    match metaWhat? stx with
    | some what => some what
    | none =>
      if stx.getKind.eraseMacroScopes == ``Lean.Parser.Command.initialize then
        some ((stx.getArgs.find? (·.getKind == ``Lean.Parser.Command.initializeKeyword)
          |>.bind firstAtom?).getD "initialize")
      else match stx with
        | .atom _ a => if codeRunningAtoms.contains a.trimAscii.toString then some a.trimAscii.toString else none
        | .ident _ _ id _ => if codeRunningIdents.contains id.toString then some id.toString else none
        | _ => attrRefusal? stx

/-- Refused nodes under `stx`, each with its position. A found node is not descended into. -/
partial def candidateMetaIn (stx : Syntax) (acc : Array (Option String.Pos.Raw × String)) :
    Array (Option String.Pos.Raw × String) :=
  match candidateWhat? stx with
  | some what => acc.push (stx.getPos?, what)
  | none => stx.getArgs.foldl (fun a c => candidateMetaIn c a) acc

/-- The parts of a command whose macros are expanded: the modifiers and declaration of a
declaration (not the declaration node itself), both commands of `.. in`, the arguments of any
other command. -/
partial def commandParts (cmd : Syntax) : Array Syntax :=
  let k := cmd.getKind.eraseMacroScopes
  if k == ``Lean.Parser.Command.declaration then cmd[0].getArgs ++ cmd[1].getArgs
  else if k == ``Lean.Parser.Command.in then commandParts cmd[0] ++ commandParts cmd[2]
  else cmd.getArgs

/-- What parsing a candidate found: refusals (each `<constant or module>: <reason>`), the commands
and header it parsed, the index of the target's command, and the target's text around its body
(modifiers, attributes, docstring and signature before it, anything after it). -/
structure CandidateParse where
  findings : Array String
  commands : Array Syntax
  header : Syntax
  targetIdx : Option Nat
  targetFrame : Option (String × String)

/-- The source text of a command or header; empty for a node without a position (`eoi`). -/
def sourceText (input : String) (stx : Syntax) : String :=
  match stx.getPos?, stx.getTailPos? with
  | some a, some b => String.Pos.Raw.extract input a b
  | _, _ => ""

/-- The text of `cmd` before and after `body`. -/
def frameAround (input : String) (cmd body : Syntax) : Option (String × String) :=
  match cmd.getPos?, body.getPos?, body.getTailPos?, cmd.getTailPos? with
  | some c0, some b0, some b1, some c1 =>
    some (String.Pos.Raw.extract input c0 b0, String.Pos.Raw.extract input b1 c1)
  | _, _, _, _ => none

/-- The state `candidateStep` threads: refusals, the target's command index and frame. -/
structure CandidateAcc where
  out : Array String := #[]
  targetIdx : Option Nat := none
  targetFrame : Option (String × String) := none

/-- The name and value (`declId`, `declVal`) of a theorem command. A `theorem` is a declaration
node; a `lemma` is its own command, its keyword, name, signature and value in a group (found by
dumping the parse of the stand-in). -/
def theoremParts? (inner : Syntax) : Option (Syntax × Syntax) :=
  if inner.getKind == ``Lean.Parser.Command.declaration &&
      inner[1].getKind == ``Lean.Parser.Command.theorem then some (inner[1][1], inner[1][3])
  else if inner.getKind.eraseMacroScopes == `lemma then some (inner[1][1], inner[1][3])
  else none

/-- One command of a candidate's parse. Refuses, with the line, a node `candidateWhat?` names, a
command off the allow-list, and (for the theorem named `target`) a body that is not a single term.
The raw tree is scanned first and the macro-expanded parts second, outside tactic syntax. -/
unsafe def candidateStep (module : Name) (input : String) (target : Option Name)
    (inputCtx : Parser.InputContext) (cmd : Syntax) (scope : Command.Scope) (acc : CandidateAcc) :
    FrontendM CandidateAcc := do
  let mut acc := acc
  let lineAt (pos : Option String.Pos.Raw) : Nat :=
    (inputCtx.fileMap.toPosition (pos.getD 0)).line
  let refuse (what : String) (pos : Option String.Pos.Raw) : String :=
    s!"{module}: {what} is not allowed (line {lineAt pos})"
  -- A command that did not parse is reported by its parse error.
  if cmd.isMissing then return acc
  let own := candidateMetaIn cmd #[]
  for (pos, what) in own do acc := { acc with out := acc.out.push (refuse what pos) }
  if !own.isEmpty then return acc
  if let some what := commandRefusal? cmd then
    return { acc with out := acc.out.push (refuse what cmd.getPos?) }
  if isScopeCommand cmd then
    elabCommandAtFrontend cmd
    return acc
  -- The command itself is not expanded (that turns a dotted name into `namespace`/`end`); its
  -- parts are, so a library macro that expands to metaprogramming shows.
  let result ← try
      pure (Except.ok (← runCommandElabM (liftMacroM ((commandParts cmd).mapM expandOutsideTactics))))
    catch e => pure (Except.error s!"{e}")
  match result with
  | .error msg =>
    let line := lineAt cmd.getPos?
    return { acc with out := acc.out.push s!"{module}: macro expansion failed (line {line}): {msg}" }
  | .ok parts =>
    for part in parts do
      for (pos, what) in candidateMetaIn part #[] do
        acc := { acc with out := acc.out.push (refuse what pos) }
  if let some (declId, declVal) := theoremParts? (unwrapIn cmd) then
    let id := declId[0].getId
    let full := declFullName scope id
    if some full == target then
      if acc.targetIdx.isSome then
        acc := { acc with out := acc.out.push s!"{full}: declared more than once" }
      else
        acc := { acc with targetIdx := some ((← get).commands.size - 1) }
      match simpleBody? declVal with
      | some body => acc := { acc with targetFrame := frameAround input cmd body }
      | none =>
        let msg := s!"{full}: proof is not a single term (line {lineAt declVal.getPos?})"
        acc := { acc with out := acc.out.push msg }
  return acc

/-- Parse `input` as `<module>` without elaborating a command (see `parseWithoutElab`; only the
scope commands run). `target` names the theorem whose body must be a single term. -/
unsafe def candidateParse (module : Name) (path : System.FilePath) (input : String)
    (target : Option Name) : IO CandidateParse := do
  let (acc, commands, header, errors) ←
    parseWithoutElab module path input {} (candidateStep module input target)
  let mut findings := acc.out
  for (_, what) in candidateMetaIn header #[] do
    findings := findings.push s!"{module}: {what} is not allowed (header)"
  for e in errors do
    findings := findings.push s!"{module}: {e.trimAscii.toString.replace "\n" " "}"
  return { findings, commands, header, targetIdx := acc.targetIdx, targetFrame := acc.targetFrame }

/-- A command's kind; a `declaration` is told apart by what it declares (`theorem`, `definition`). -/
def commandKind (c : Syntax) : Name :=
  if c.getKind == ``Lean.Parser.Command.declaration then c[1].getKind else c.getKind

/-- Findings of the sequence comparison: the candidate's header, command count, command kinds,
every non-target command's text and the target's text around its body against the original's. -/
def sequenceFindings (module : Name) (target : Option Name) (input origInput : String)
    (cand orig : CandidateParse) : Array String := Id.run do
  let mut out : Array String := #[]
  if sourceText input cand.header != sourceText origInput orig.header then
    out := out.push s!"{module}: imports differ from the original"
  if cand.targetIdx != orig.targetIdx then
    out := out.push s!"{module}: the target is not at the original's position"
  if cand.targetFrame != orig.targetFrame then
    out := out.push s!"{target.getD module}: modifiers, attributes, docstring or signature differ from the original"
  if cand.commands.size != orig.commands.size then
    out := out.push s!"{module}: command sequence differs from the original: \
      {cand.commands.size} commands, the original has {orig.commands.size}"
    return out
  for i in [0:cand.commands.size] do
    let c := cand.commands[i]!
    let o := orig.commands[i]!
    if commandKind c != commandKind o then
      out := out.push s!"{module}: command {i + 1} is a {commandKind c}, the original has a {commandKind o}"
    else if some i != cand.targetIdx && sourceText input c != sourceText origInput o then
      out := out.push s!"{module}: command {i + 1} differs from the original"
  return out

/-- `--target <theorem>` and `--original <path>`, each at most once, in either order. -/
def parseCandidatePreArgs : List String → Option String → Option String →
    Except String (Option String × Option String)
  | [], t, o => .ok (t, o)
  | "--target" :: v :: rest, none, o => parseCandidatePreArgs rest (some v) o
  | "--original" :: v :: rest, t, none => parseCandidatePreArgs rest t (some v)
  | a :: _, _, _ => .error s!"unknown or repeated argument '{a}'"

unsafe def checkCandidatePre (module : Name) (args : List String) : IO UInt32 := do
  let (target?, original?) ← match parseCandidatePreArgs args none none with
    | .ok r => pure r
    | .error msg => IO.println s!"candidate-pre: {module}: {msg}"; return 1
  let target := target?.map String.toName
  let path ← findLean (← getSrcSearchPath) module
  let input ← IO.FS.readFile path
  let cand ← candidateParse module path input target
  let mut findings := cand.findings
  if let some t := target then
    if cand.targetIdx.isNone then
      findings := findings.push s!"{t}: target theorem not found in {module}"
  if let some orig := original? then
    let origInput ← try IO.FS.readFile orig catch e =>
      IO.println s!"candidate-pre: {module}: cannot read the original {orig}: {e}"
      return 1
    let origParse ← candidateParse module orig origInput target
    findings := findings ++ sequenceFindings module target input origInput cand origParse
  findings.forM fun f => IO.println s!"candidate-pre: {f}"
  if findings.isEmpty then
    IO.println s!"candidate-pre {module} ok"
    return 0
  return 1

/-! ### locate -/

/-- Where a target theorem's body is: the UTF-8 byte range of the body term, whether that term is
`sorry` or `by sorry`, and the line the declaration (from its `theorem` or `lemma` keyword) starts on. -/
structure Located where
  start : Nat
  stop : Nat
  isSorry : Bool
  line : Nat

/-- Is `body` the term `sorry`, or `by` followed by exactly one tactic, `sorry`? Anything else,
`by (sorry)` and `by skip; sorry` among it, is not. -/
def isSorryBody (body : Syntax) : Bool :=
  if body.getKind == ``Lean.Parser.Term.sorry then true
  else if body.getKind == ``Lean.Parser.Term.byTactic then
    let seq := body[1]
    if seq[0].getKind == ``Lean.Parser.Tactic.tacticSeq1Indented then
      let items := seq[0][0].getArgs.filter fun a => !a.isAtom
      items.size == 1 && items[0]!.getKind == ``Lean.Parser.Tactic.tacticSorry
    else false
  else false

/-- One command of a `locate` parse: every command declaring `target` adds its location, or `none`
when its value is not a `:= term` (a pattern-matching `| ..` value). The target is matched as
`candidateStep` matches it, by namespace and `_root_`. -/
unsafe def locateStep (target : Name) (inputCtx : Parser.InputContext) (cmd : Syntax)
    (scope : Command.Scope) (found : Array (Option Located)) :
    FrontendM (Array (Option Located)) := do
  if cmd.isMissing then return found
  if isScopeCommand cmd then
    elabCommandAtFrontend cmd
    return found
  let inner := unwrapIn cmd
  let some (declId, declVal) := theoremParts? inner | return found
  let full := declFullName scope declId[0].getId
  if full != target then return found
  let located? : Option Located :=
    if declVal.getKind != ``Lean.Parser.Command.declValSimple then none
    else match declVal[1].getPos?, declVal[1].getTailPos?, inner[1].getPos? with
      | some a, some b, some c =>
        some { start := a.byteIdx, stop := b.byteIdx, isSorry := isSorryBody declVal[1],
               line := (inputCtx.fileMap.toPosition c).line }
      | _, _, _ => none
  return found.push located?

/-- `locate <module> <theorem>`: parse the module without elaborating a command, as `candidate-pre`
does, and print where `<theorem>`'s body is. Prints `locate <theorem> <start> <end> <sorry|other>`
(UTF-8 byte offsets into the file, the body term from its first to its last token, so a comment
after it is outside) and `locate-line <theorem> <line>`; exits 1 with `locate: <theorem>: <reason>`
when the theorem is not declared exactly once with a `:= term` value. Nothing of the file is
evaluated, and only the parse and the scope commands run. -/
unsafe def checkLocate (module : Name) (args : List String) : IO UInt32 := do
  let [theoremArg] := args
    | IO.println s!"locate: {module}: needs exactly one <theorem> argument"; return 1
  let path ← findLean (← getSrcSearchPath) module
  let input ← IO.FS.readFile path
  -- Lean reads `\r\n` as `\n`, so its offsets would not be offsets into this file.
  if (input.splitOn "\r\n").length > 1 then
    IO.println s!"locate: {theoremArg}: the file has CRLF line endings"
    return 1
  let (found, _, _, _) ← parseWithoutElab module path input #[] (locateStep theoremArg.toName)
  match found with
  | #[some l] =>
    IO.println s!"locate {theoremArg} {l.start} {l.stop} {if l.isSorry then "sorry" else "other"}"
    IO.println s!"locate-line {theoremArg} {l.line}"
    return 0
  | #[none] =>
    IO.println s!"locate: {theoremArg}: the value is not a `:=` term"
    return 1
  | #[] =>
    IO.println s!"locate: {theoremArg}: not declared"
    return 1
  | _ =>
    IO.println s!"locate: {theoremArg}: declared more than once"
    return 1

/-! ### signatures -/

/-- Levenshtein distance between two strings. -/
def editDistance (a b : String) : Nat := Id.run do
  let a := a.toList.toArray
  let b := b.toList.toArray
  let mut prev : Array Nat := (List.range (b.size + 1)).toArray
  for i in [0:a.size] do
    let mut cur : Array Nat := #[i + 1]
    for j in [0:b.size] do
      let c := if a[i]! == b[j]! then prev[j]! else prev[j]! + 1
      cur := cur.push (min c (min (prev[j + 1]! + 1) (cur[j]! + 1)))
    prev := cur
  return prev[b.size]!

/-- One command of the `signatures` parse: the byte offset of the first command declaring `target`
(its docstring and attributes are part of the command), matched as `locateStep` matches it. -/
unsafe def firstDeclStep (target : Name) (_inputCtx : Parser.InputContext) (cmd : Syntax)
    (scope : Command.Scope) (found : Option Nat) : FrontendM (Option Nat) := do
  if cmd.isMissing then return found
  if isScopeCommand cmd then
    elabCommandAtFrontend cmd
    return found
  if found.isSome then return found
  let some (declId, _) := theoremParts? (unwrapIn cmd) | return found
  if declFullName scope declId[0].getId != target then return found
  return cmd.getPos?.map (·.byteIdx)

/-- The module text before the target, readable without a `module` header. The `module` line is
blanked, `public section` is read as `section` (blanking it would leave its `end` unmatched), and
`public import`, `public meta import` and `meta import` are read as `import` (R5; measured: the
header as written gives a smaller environment than the one the build saw). No line is removed, so
a message's line is a line of the file. -/
def signaturesPrefix (text : String) : String :=
  let fix := fun (l : String) =>
    let t := l.trimAscii.toString
    if t == "module" then ""
    else if t == "public section" then "section"
    else
      match ["public meta import ", "public import ", "meta import "].find? (fun p => t.startsWith p) with
      | some p => "import " ++ t.replace p ""
      | none => l
  "\n".intercalate ((text.splitOn "\n").map fix)

open Meta in
/-- Does `e`, or `e` unfolded one definition step at a time, have a head constant `C` with a
constant `C.<f>`, or, when `f` is a numeral `k`, a structure `C` with at least `k` fields? -/
def headHasField (env : Environment) (e : Expr) (f : String) : Nat → MetaM Bool
  | 0 => pure false
  | fuel + 1 => do
    let some C := e.getAppFn.constName? | return false
    if env.contains (Name.str C f) then return true
    if let some k := f.toNat? then
      if isStructure env C && k ≥ 1 && (getStructureFields env C).size ≥ k then return true
    match ← unfoldDefinition? e with
    | some e' => headHasField env e' f fuel
    | none => return false

open Meta in
/-- The constant `full` names in the current scope (`namespace` and `open` applied): a constant
itself, or a constant `P` with one trailing field `s` that `P`'s conclusion has. The conclusion is
taken after `P`'s syntactic `∀` binders, without reduction (a reducing telescope turns `1 ≠ 0` into
`False`). A numeric last component is a `.num` name component that `resolveGlobalName` never splits
off, so its prefix is resolved directly. -/
def resolveSignature (full : Name) : MetaM (Option Name) := do
  let env ← getEnv
  let mut cs ← (try resolveGlobalName full catch _ => pure [])
  let numeric : Option (Name × String) := match full with
    | .num p k => some (p, toString k)
    | .str p t => if t.toNat?.isSome then some (p, t) else none
    | _ => none
  if let some (p, k) := numeric then
    let ps ← (try resolveGlobalName p catch _ => pure [])
    cs := cs ++ (ps.filter (·.2.isEmpty)).map fun (c, _) => (c, [k])
  for (c, fs) in cs do
    unless env.contains c do continue
    match fs with
    | [] => return some c
    | [f] =>
      let ok ← forallTelescope (← getConstInfo c).type fun _ concl =>
        headHasField env concl f 64
      if ok then return some c
    | _ => pure ()
  return none

/-- What one name argument of `signatures` came to. -/
inductive SigOutcome where
  | line (text : String)
  | search (shown : String) (full : Name)
  | nothing

open Meta in
/-- The lines `signatures` prints for `items` (a name, and whether the build reported it unknown),
before its `done` line. One walk of the environment collects the candidates of every name that is
to be searched; the names are then ranked in argument order against a budget of `budget`
edit-distance comparisons. -/
def signatureLines (items : Array (String × Bool)) (budget : Nat) : MetaM (Array String) := do
  let env ← getEnv
  -- Default options, whatever the module's `set_option` commands set (R5).
  let sig (n : Name) : MetaM String := withOptions (fun _ => {}) do
    return s!"{n} : {← ppExpr (← getConstInfo n).type}"
  let mut outcomes : Array SigOutcome := #[]
  let mut wanted : NameSet := {}
  for (s, bang) in items do
    let full := s.toName
    match ← resolveSignature full with
    | some c => outcomes := outcomes.push (.line s!"KNOWN {s} -> {← sig c}")
    | none =>
      let first := (full.components.head?).getD Name.anonymous
      if bang || env.contains first || env.isNamespace first then
        wanted := wanted.insert full.getPrefix
        outcomes := outcomes.push (.search s full)
      else outcomes := outcomes.push .nothing
  let cands : NameMap (Array Name) :=
    if wanted.isEmpty then {}
    else env.constants.fold (init := {}) fun acc n _ =>
      if !n.isInternalDetail && wanted.contains n.getPrefix then
        acc.insert n.getPrefix ((acc.getD n.getPrefix #[]).push n)
      else acc
  let mut remaining := budget
  let mut out : Array String := #[]
  for o in outcomes do
    match o with
    | .nothing => pure ()
    | .line text => out := out.push text
    | .search shown full =>
      let cs := cands.getD full.getPrefix #[]
      if cs.size > remaining then
        out := out.push s!"UNKNOWN {shown}; nearest: (not searched)"
      else
        remaining := remaining - cs.size
        let last := ((full.components.getLast?).map (·.toString)).getD ""
        let ranked := (cs.map fun c => (editDistance last c.componentsRev.head!.toString, c)).qsort
          fun x y => x.1 < y.1 || (x.1 == y.1 && x.2.toString < y.2.toString)
        out := out.push s!"UNKNOWN {shown}; nearest:"
        for (_, c) in ranked.extract 0 6 do out := out.push (← sig c)
  return out

/-- `signatures <module> <target> [--budget <n>] <name>...` (R5): print the signatures of the
names a proof attempt used, resolved in the module's text before `<target>`. The whole file is
parsed, to find where the target starts, but only the text before it is elaborated. -/
unsafe def checkSignatures (module : Name) (args : List String) : IO UInt32 := do
  let target :: rest := args
    | IO.println s!"signatures: {module}: needs a <target> argument"; return 1
  let mut budget := 200000
  let mut nameArgs := rest
  if let "--budget" :: tl := rest then
    let n :: tl' := tl
      | IO.println s!"signatures: {module}: bad budget: --budget needs a number"; return 1
    let some b := n.toNat?
      | IO.println s!"signatures: {module}: bad budget '{n}'"; return 1
    budget := b
    nameArgs := tl'
  let path ← findLean (← getSrcSearchPath) module
  -- Lean reads `\r\n` as `\n`, so its offsets are offsets into this text.
  let input := (← IO.FS.readFile path).replace "\r\n" "\n"
  let (start?, _, _, _) ← parseWithoutElab module path input none (firstDeclStep target.toName)
  let some start := start?
    | IO.println s!"signatures: {module}: {target} is not declared"; return 1
  let text := signaturesPrefix (String.Pos.Raw.extract input ⟨0⟩ ⟨start⟩)
  let inputCtx := Parser.mkInputContext text path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  enableInitializersExecution
  let (env, messages) ← processHeader header {} messages inputCtx (mainModule := module)
  let s ← IO.processCommands inputCtx parserState (Command.mkState env messages {})
  -- The header's messages are read from `messages` itself: a failed import leaves no command to
  -- carry them into the final state.
  for m in messages.toList ++ s.commandState.messages.toList do
    if m.severity == .error then
      let reason := (← m.data.toString).trimAscii.toString.replace "\n" " "
      IO.println s!"signatures: {module}: {m.pos.line}: {reason}"
      return 1
  let items : Array (String × Bool) := nameArgs.toArray.map fun a =>
    if a.startsWith "!" then (String.intercalate "!" ((a.splitOn "!").drop 1), true) else (a, false)
  let (lines, _) ← ((runCommandElabM (Command.liftTermElabM (signatureLines items budget))).run
    { inputCtx }).run s
  lines.forM IO.println
  IO.println s!"signatures: done {items.size}"
  return 0

/-- A fingerprint of a type that sees binder info, names and universe levels, which `Expr.hash`
does not: the hash of the type's `Repr`. -/
def typeFingerprint (type : Expr) : UInt64 :=
  hash (toString (repr type))

unsafe def checkCandidate (module : Name) (args : List String) : IO UInt32 := do
  let theoremArg :: pairArgs := args
    | IO.println s!"candidate: {module}: needs a <theorem> argument"; return 1
  let pairList ← match pairUp "candidate" pairArgs with
    | .ok l => pure l
    | .error msg => IO.println s!"candidate: {module}: {msg}"; return 1
  -- Every listed module must be importable: a missing one would turn its names into no-ops.
  let (found, missing) ← partitionModules ((pairList.map (·.2)).filter (· != module.toString))
  for m in missing do IO.println s!"candidate: {m}: unknown module"
  if !missing.isEmpty then return 1
  -- No `enableInitializersExecution`, and no extension loading: nothing the imported modules
  -- declare runs here.
  let env ← try
      importModules (#[{ module : Import }] ++ found.toArray.map ({ module := ·.toName })) {}
        (loadExts := false) (level := .private)
    catch e =>
      IO.println s!"candidate: {module}: {e}"
      return 1
  let target := theoremArg.toName
  let some idx := env.getModuleIdx? module
    | throw <| IO.userError s!"module {module} is not in its own environment"
  let some info := env.checked.get.find? target
    | IO.println s!"candidate: {theoremArg}: not found"; return 1
  if env.getModuleIdxFor? target != some idx then
    IO.println s!"candidate: {theoremArg}: not declared by {module}"
    return 1
  unless info.isTheorem do
    IO.println s!"candidate: {theoremArg}: is a {constKind info}, not a theorem"
    return 1
  IO.println s!"candidate: type-hash {typeFingerprint info.type}"
  let mut refused := false
  let axioms := CheckProofs.runM env do
    CheckProofs.collect target
    return ((← get).seen.find? target).getD #[]
  for a in axioms do
    unless CheckProofs.isPermitted env a do
      IO.println s!"candidate: {theoremArg}: axiom {a} not permitted"
      refused := true
  let listed := pairList.foldl (init := (NameSet.empty : NameSet)) fun acc (n, _) =>
    let name := n.toName
    if env.contains name then acc.insert name else acc
  let (hits, _) := CheckProofs.reachedFrom env listed {} target
  for hit in hits do
    IO.println s!"candidate: {theoremArg}: reaches {hit}"
    refused := true
  if refused then return 1
  IO.println s!"candidate {theoremArg} ok"
  return 0

/-- Is `file` under `dir`, comparing canonical paths (symlinks resolved on both sides)? A path
that cannot be resolved is not inside. -/
def isUnder (dir file : System.FilePath) : IO Bool := do
  try
    let d ← IO.FS.realPath dir
    let f ← IO.FS.realPath file
    return d.components.isPrefixOf f.components
  catch _ => return false

/-! ### initializer scan -/

/-- Extensions that store an initializer: `initialize` and `[init]` entries (`regularInitAttr`) and
the toolchain's own `builtinInitAttr`. A module whose `.olean` has an entry in either runs code
whenever a later mode imports it with initializers enabled. -/
def initializerExtensions : List Name := [`Lean.regularInitAttr, `Lean.builtinInitAttr]

/-- Does the module at `olean` (all its parts: exported, server, private) register an initializer?
`readModuleDataParts` reads the file and runs nothing. -/
unsafe def registersInitializer (olean : System.FilePath) : IO Bool := do
  let mut files := #[olean]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let f := level.adjustFileName olean
    if (← f.pathExists) then files := files.push f
  let parts ← readModuleDataParts files
  return parts.any fun (data, _) =>
    data.entries.any fun (ext, entries) => initializerExtensions.contains ext && !entries.isEmpty

/-- The first module in the import closure of `imports` whose `.olean` lies under `libDir` (a
module of the project or of a request, not of the toolchain or a package) and registers an
initializer. A project module cannot be imported by a package, so the walk descends through project
modules only. An import with no `.olean` is skipped: the import itself fails later, running
nothing. -/
unsafe def initializerImport (libDir : System.FilePath) (imports : List Name) :
    IO (Option Name) := do
  let mut todo := imports
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let m := todo.head!
    todo := todo.tail
    if seen.contains m then continue
    seen := seen.insert m
    let olean? ← try pure (some (← findOLean m)) catch _ => pure none
    let some olean := olean? | continue
    unless (← olean.pathExists) && (← isUnder libDir olean) do continue
    if (← registersInitializer olean) then return some m
    let parts ← readModuleDataParts #[olean]
    for (data, _) in parts do
      todo := todo ++ (data.imports.toList.map (·.module))
  return none

/-- Refuse, before any mode that enables initializers, a module whose import closure carries a
request- or project-built `.olean` that registers an initializer. A build can install one (a Mathlib
tactic configuration evaluates code at elaboration), and it would then run, with that code's
stdout and exit status, inside the mode. Prints `<mode>: <module>: imports <M>, which registers an
initializer` and returns true when it refuses. -/
unsafe def refusesInitializerImport (root : String) (mode : String) (module : Name)
    (imports : List Name) : IO Bool := do
  let libDir := System.FilePath.mk root / ".lake" / "build" / "lib" / "lean"
  match ← initializerImport libDir imports with
  | some m =>
    IO.println s!"{mode}: {module}: imports {m}, which registers an initializer"
    return true
  | none => return false

/-- Lake puts required packages before the root package on `LEAN_PATH`, so a lookup by module
name can resolve to a package's module of the same name. Bind the module to the project by path
instead: its `.olean` must lie under `<root>/.lake/build/lib/lean/` and, for the source modes, its
source under `<src>/`. `syntax`, `locate`, `signatures` and the `-pre` modes read source only, so a module with no `.olean`
(not built, or built beside an unbuilt sibling) is still parsed; any `.olean` that does exist must
be the project's. The candidate modes, `locate` and `signatures` print each refusal as `<mode>: <module>: <reason>` on stdout
(R28); the others keep their `check-proofs:` line on stderr. -/
def requireInProject (root src : String) (mode : String) (module : Name) : IO Bool := do
  let isCandidate := mode == "candidate" || mode == "candidate-pre" || mode == "locate" ||
    mode == "signatures"
  let say (reason : String) : IO Unit :=
    if isCandidate then IO.println s!"{mode}: {module}: {reason}"
    else IO.eprintln s!"check-proofs: {module} {reason}"
  let optional := mode == "syntax" || mode == "challenge-pre" || mode == "candidate-pre" ||
    mode == "locate" || mode == "signatures"
  let found ← try pure (Except.ok (← findOLean module)) catch e => pure (Except.error s!"{e}")
  let olean? : Option System.FilePath ← match found with
    | .ok p => if optional && !(← p.pathExists) then pure none else pure (some p)
    | .error msg =>
      if optional then pure none
      else if isCandidate then
        say msg
        return false
      else throw <| IO.userError msg
  if let some olean := olean? then
    if isCandidate && !(← olean.pathExists) then
      say s!"object file {olean} does not exist (the module is not built)"
      return false
    unless (← isUnder (System.FilePath.mk root / ".lake" / "build" / "lib" / "lean") olean) do
      say s!"resolves outside the project: {olean}"
      return false
  if mode == "syntax" || mode == "challenge" || mode == "challenge-pre" ||
      mode == "candidate-pre" || mode == "locate" || mode == "signatures" then
    let source? ← try pure (Except.ok (← findLean (← getSrcSearchPath) module))
      catch e => pure (Except.error s!"{e}")
    match source? with
    | .error msg =>
      if isCandidate then
        say msg
        return false
      else throw <| IO.userError msg
    | .ok source =>
      if isCandidate && !(← source.pathExists) then
        say s!"source file {source} does not exist"
        return false
      unless (← isUnder (System.FilePath.mk src) source) do
        say s!"resolves outside the project: {source}"
        return false
  return true

def usage : String :=
  "usage: CheckProofs.lean --root <dir> --src <dir> <replay|axioms|syntax|challenge|challenge-pre|forbidden|forbidden-names|candidate-pre|candidate|locate|signatures> <Module> [<option>=<value> ...|<name> ...]"

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let "--root" :: root :: "--src" :: src :: mode :: module :: rest := args
    | IO.eprintln usage; return 1
  let mod := module.toName
  if mode != "syntax" && mode != "challenge" && mode != "challenge-pre" && mode != "forbidden"
      && mode != "forbidden-names" && mode != "candidate-pre" && mode != "candidate"
      && mode != "locate" && mode != "signatures" && !rest.isEmpty then
    throw <| IO.userError s!"mode '{mode}' takes no options"
  unless ["replay", "axioms", "syntax", "challenge", "challenge-pre", "forbidden",
      "forbidden-names", "candidate-pre", "candidate", "locate", "signatures"].contains mode do
    throw <| IO.userError s!"unknown mode '{mode}'"
  -- `forbidden-names` names a constant and library modules, none of them the project's.
  if mode == "forbidden-names" then
    return ← checkForbiddenNames (module :: rest)
  unless (← requireInProject root src mode mod) do
    return 1
  -- Every mode that enables initializers first refuses an import closure that registers one.
  if ["syntax", "challenge", "challenge-pre", "candidate-pre", "locate", "signatures"].contains
      mode then
    let path ← findLean (← getSrcSearchPath) mod
    let (header, _, _) ← Parser.parseHeader
      (Parser.mkInputContext (← IO.FS.readFile path) path.toString)
    if ← refusesInitializerImport root mode mod ((Elab.headerToImports header).toList.map (·.module)) then
      return 1
  match mode with
  | "replay" =>
    try
      replayExact mod
      IO.println s!"replayed {mod}"
      return 0
    catch e =>
      IO.eprintln s!"replay failed: {e}"
      return 1
  | "axioms" => checkAxioms mod
  | "forbidden" => checkForbidden mod rest
  | "candidate-pre" => checkCandidatePre mod rest
  | "candidate" => checkCandidate mod rest
  | "locate" => checkLocate mod rest
  | "signatures" => checkSignatures mod rest
  | "challenge" => checkChallenge mod rest
  | "challenge-pre" =>
    match ← challengePre mod rest with
    | some _ =>
      IO.println s!"challenge-pre {mod} ok"
      return 0
    | none => return 1
  | _ => checkSyntax mod rest
