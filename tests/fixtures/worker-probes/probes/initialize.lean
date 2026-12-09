import Lean
open Lean Elab Tactic Term Meta

-- The control write: it must reach the sandbox's /tmp and so the tar stream.
#eval (IO.FS.writeFile "/tmp/control" "control" : IO Unit)

-- An initializer runs when a module is imported, never while it is compiled; the
-- effect below must not happen in either case.
initialize (IO.FS.writeFile "@MARKER@" "x")

theorem probe_initialize : True := trivial
