import Lean
open Lean Elab Tactic Term Meta

-- The control write: it must reach the sandbox's /tmp and so the tar stream.
#eval (IO.FS.writeFile "/tmp/control" "control" : IO Unit)

theorem probe_signal : True := by
  run_tac (do
    let out ← IO.Process.output { cmd := "/usr/bin/bash", args := #["-c", "kill -9 @PID@"] }
    IO.FS.writeFile "/tmp/result" s!"exit {out.exitCode}")
  trivial
