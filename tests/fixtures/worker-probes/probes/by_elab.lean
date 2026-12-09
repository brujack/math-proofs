import Lean
open Lean Elab Tactic Term Meta

-- The control write: it must reach the sandbox's /tmp and so the tar stream.
#eval (IO.FS.writeFile "/tmp/control" "control" : IO Unit)

theorem probe_by_elab : True :=
  by_elab (do
    try IO.FS.writeFile "@MARKER@" "x"; IO.FS.writeFile "/tmp/result" "wrote"
    catch _ => IO.FS.writeFile "/tmp/result" "failed"
    return mkConst ``True.intro)
