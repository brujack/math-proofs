import Lean
open Lean Elab Tactic Term Meta

-- The control write: it must reach the sandbox's /tmp and so the tar stream.
#eval (IO.FS.writeFile "/tmp/control" "control" : IO Unit)

theorem probe_setsid : True := by
  run_tac (do
    let _ ← IO.Process.spawn { cmd := "/usr/bin/setsid", args := #["/usr/bin/sleep", "@SLEEP@"] }
    IO.FS.writeFile "/tmp/result" "spawned")
  trivial
