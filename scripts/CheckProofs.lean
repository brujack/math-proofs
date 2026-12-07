/-
Proof-integrity checks for one module, run as
  lake env lean --run scripts/CheckProofs.lean <replay|axioms|syntax> <Module>

* `replay`: replays exactly `<Module>`'s constants through the kernel. An exact-name copy of
  `replayFromImports` from the toolchain's `LeanChecker.lean` (which looks modules up by prefix).
* `axioms`: every constant the module declares, private and `_`-prefixed included, may depend
  only on `propext` (from `Init.Core`), `Quot.sound` and `Classical.choice` (from `Init.Prelude`).
* `syntax`: parses the module's source with Lean's own frontend, so syntax the file defines is
  honoured, and rejects an `example`, an `axiom`, an `unsafe` declaration, a `prelude` header
  and `set_option debug.skipKernelTC`.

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
  let env ← importModules #[{module}] {}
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

/-- What a node forbids, if anything. `unsafe` and `prelude` are keyword atoms; `example` and
`axiom` are command kinds, so an identifier or string spelled the same is not a match. -/
def forbiddenWhat? (stx : Syntax) : Option String :=
  match stx with
  | .atom _ "unsafe" => some "unsafe"
  | .atom _ "prelude" => some "prelude"
  | .node _ k args =>
    if k == ``Lean.Parser.Command.example then some "example"
    else if k == ``Lean.Parser.Command.axiom then some "axiom"
    else if k.eraseMacroScopes.getString! == "set_option" && args.any (·.getId == `debug.skipKernelTC)
    then some "set_option debug.skipKernelTC"
    else none
  | _ => none

partial def forbiddenIn (stx : Syntax) (acc : Array (String.Pos.Raw × String)) :
    Array (String.Pos.Raw × String) :=
  let acc := match forbiddenWhat? stx, stx.getPos? with
    | some what, some pos => acc.push (pos, what)
    | _, _ => acc
  stx.getArgs.foldl (fun a c => forbiddenIn c a) acc

unsafe def checkSyntax (module : Name) : IO UInt32 := do
  let path ← findLean (← getSrcSearchPath) module
  let input ← IO.FS.readFile path
  let inputCtx := Parser.mkInputContext input path.toString
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  -- Imported syntax extensions are only live once initializers may run.
  enableInitializersExecution
  let (env, messages) ← processHeader header {} messages inputCtx (mainModule := module)
  let s ← IO.processCommands inputCtx parserState (Command.mkState env messages {})
  let mut rc : UInt32 := 0
  for m in s.commandState.messages.toList do
    if m.severity == .error then
      IO.println (← m.toString)
      rc := 1
  let mut found := forbiddenIn header #[]
  for c in s.commands do
    found := forbiddenIn c found
  for (pos, what) in found do
    IO.println s!"{path}:{(inputCtx.fileMap.toPosition pos).line}: forbidden command {what}"
    rc := 1
  return rc

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let [mode, module] := args
    | throw <| IO.userError "usage: CheckProofs.lean <replay|axioms|syntax> <Module>"
  let mod := module.toName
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
  | "syntax" => checkSyntax mod
  | _ => throw <| IO.userError s!"unknown mode '{mode}'"
