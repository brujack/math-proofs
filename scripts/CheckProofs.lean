/-
Proof-integrity checks for one module, run as
  lake env lean --run scripts/CheckProofs.lean --root <dir> --src <dir> <replay|axioms|syntax> <Module> [opts]
  lake env lean --run scripts/CheckProofs.lean --root <dir> --src <dir> challenge <Module> <name>...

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

unsafe def checkSyntax (module : Name) (optArgs : List String) : IO UInt32 := do
  let mut raw : Options := {}
  for arg in optArgs do
    match parseOption arg with
    | .ok (k, v) => raw := raw.insert k (.ofString v)
    | .error msg =>
      IO.eprintln msg
      return 1
  let path ← findLean (← getSrcSearchPath) module
  let input ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext input path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  -- Imported syntax extensions are only live once initializers may run.
  enableInitializersExecution
  let (env, messages) ← processHeader header {} messages inputCtx (mainModule := module)
  -- Typed like `lean -D`, after the imports registered their options: an unknown name or an
  -- ill-typed value fails with Lean's own message.
  let opts ← try Lean.Language.Lean.reparseOptions raw catch e =>
    IO.eprintln s!"{e}"
    return 1
  let s ← IO.processCommands inputCtx parserState (Command.mkState env messages opts)
  let mut rc : UInt32 := 0
  for m in s.commandState.messages.toList do
    if m.severity == .error then
      IO.println (← m.toString)
      rc := 1
  let mut found := forbiddenIn header #[]
  for c in s.commands do
    found := forbiddenIn c found
  for (pos, what) in found do
    let line := match pos with
      | some p => (inputCtx.fileMap.toPosition p).line
      | none => 0
    IO.println s!"{path}:{line}: forbidden command {what}"
    rc := 1
  return rc

/-! ### challenge -/

/-- Constants Lean generates under a theorem: a component starting with `_` below it
(`<thm>._proof_1`, `<thm>._auto_1`) or a matcher (`<thm>.match_1`). Comparator compares them
transitively with the theorem. -/
def isGeneratedUnder (env : Environment) (thm n : Name) : Bool :=
  thm.isPrefixOf n && n != thm &&
    (((n.components.drop thm.getNumParts).any fun c => c.isStr && c.getString!.startsWith "_") ||
      Lean.Meta.isMatcherCore env n)

def constKind : ConstantInfo → String
  | .axiomInfo _  => "axiom"
  | .defnInfo _   => "definition"
  | .thmInfo _    => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _   => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _   => "constructor"
  | .recInfo _    => "recursor"

/-- The name a refused command is reported under; `none` for a command a challenge may hold:
`/-! -/`, `namespace`, `section`, `end`, `open` (not `open ... in`), the end-of-input marker and a `theorem` with at most
a doc comment and a visibility modifier. -/
def challengeRefusal? (stx : Syntax) : Option String :=
  let k := stx.getKind.eraseMacroScopes
  if k == ``Lean.Parser.Command.declaration then
    let mods := stx[0]
    let decl := stx[1]
    if decl.getKind != ``Lean.Parser.Command.theorem then
      match decl.getKind.getString! with
      | "definition" => some "def"
      | s => some s
    else if !mods[1].getArgs.isEmpty then some "theorem with attributes"
    else if (mods.getArgs.extract 3 mods.getNumArgs).any (!·.getArgs.isEmpty) then
      some "theorem with modifiers"
    else none
  else if k.getPrefix == `Lean.Parser.Command &&
      ["moduleDoc", "namespace", "section", "end", "open", "eoi"].contains k.getString! then none
  else some k.getString!

unsafe def checkChallenge (module : Name) (wanted : List String) : IO UInt32 := do
  let path ← findLean (← getSrcSearchPath) module
  let input ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext input path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  enableInitializersExecution
  let (env, messages) ← processHeader header {} messages inputCtx (mainModule := module)
  let s ← IO.processCommands inputCtx parserState (Command.mkState env messages {})
  let mut rc : UInt32 := 0
  for m in s.commandState.messages.toList do
    if m.severity == .error then
      IO.println (← m.toString)
      rc := 1
  for c in s.commands do
    if let some kind := challengeRefusal? c then
      let line := match c.getPos? with
        | some p => (inputCtx.fileMap.toPosition p).line
        | none => 0
      IO.println s!"check-proofs: {path}:{line}: {kind} command is not allowed in a challenge"
      rc := 1
  if rc != 0 then return rc
  -- Private level, so a private constant is visible to be refused; extensions are loaded because
  -- `isMatcherCore` reads the matcher extension. Importing clears the initializer flag, so the
  -- second import sets it again.
  enableInitializersExecution
  let lenv ← importModules #[{module}] {} (loadExts := true) (level := .private)
  let some idx := lenv.getModuleIdx? module
    | throw <| IO.userError s!"module {module} is not in its own environment"
  let some data := lenv.header.moduleData[idx.toNat]?
    | throw <| IO.userError s!"no module data for {module}"
  let names := wanted.map String.toName
  let mut declared : NameSet := {}
  for n in data.constNames do
    if isPrivateName n then
      IO.println s!"check-proofs: {n} is private"
      rc := 1
    else if names.any (isGeneratedUnder lenv · n) then
      continue
    else match lenv.find? n with
      | some (.thmInfo _) =>
        if names.contains n then declared := declared.insert n
        else
          IO.println s!"check-proofs: {n} is a theorem but not in theorem_names"
          rc := 1
      | some ci =>
        IO.println s!"check-proofs: {n} is a {constKind ci}, not a theorem"
        rc := 1
      | none => throw <| IO.userError s!"constant {n} of {module} not found"
  for n in names do
    unless declared.contains n do
      IO.println s!"check-proofs: {n} is in theorem_names but not declared"
      rc := 1
  if rc == 0 then IO.println s!"challenge {module} {declared.size} theorems"
  return rc

/-- Is `file` under `dir`, comparing canonical paths (symlinks resolved on both sides)? A path
that cannot be resolved is not inside. -/
def isUnder (dir file : System.FilePath) : IO Bool := do
  try
    let d ← IO.FS.realPath dir
    let f ← IO.FS.realPath file
    return d.components.isPrefixOf f.components
  catch _ => return false

/-- Lake puts required packages before the root package on `LEAN_PATH`, so a lookup by module
name can resolve to a package's module of the same name. Bind the module to the project by path
instead: its `.olean` must lie under `<root>/.lake/build/lib/lean/` and, for `syntax`, its source
under `<src>/`. -/
def requireInProject (root src : String) (mode : String) (module : Name) : IO Bool := do
  -- `syntax` reads source only, so a module whose build failed (no `.olean`) is still parsed;
  -- any `.olean` that does resolve must be the project's.
  let olean? ← if mode == "syntax" then
      try pure (some (← findOLean module)) catch _ => pure none
    else pure (some (← findOLean module))
  if let some olean := olean? then
    unless (← isUnder (System.FilePath.mk root / ".lake" / "build" / "lib" / "lean") olean) do
      IO.eprintln s!"check-proofs: {module} resolves outside the project: {olean}"
      return false
  if mode == "syntax" || mode == "challenge" then
    let source ← findLean (← getSrcSearchPath) module
    unless (← isUnder (System.FilePath.mk src) source) do
      IO.eprintln s!"check-proofs: {module} resolves outside the project: {source}"
      return false
  return true

def usage : String :=
  "usage: CheckProofs.lean --root <dir> --src <dir> <replay|axioms|syntax|challenge> <Module> [<option>=<value> ...|<name> ...]"

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let "--root" :: root :: "--src" :: src :: mode :: module :: rest := args
    | IO.eprintln usage; return 1
  let mod := module.toName
  if mode != "syntax" && mode != "challenge" && !rest.isEmpty then
    throw <| IO.userError s!"mode '{mode}' takes no options"
  unless ["replay", "axioms", "syntax", "challenge"].contains mode do
    throw <| IO.userError s!"unknown mode '{mode}'"
  unless (← requireInProject root src mode mod) do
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
  | "challenge" => checkChallenge mod rest
  | _ => checkSyntax mod rest
