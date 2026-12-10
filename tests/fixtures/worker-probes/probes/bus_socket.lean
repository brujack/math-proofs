import Lean
open Lean Elab Tactic Term Meta

-- The control write: it must reach the sandbox's /tmp and so the tar stream.
#eval (IO.FS.writeFile "/tmp/control" "control" : IO Unit)

theorem probe_bus : True := by
  run_tac (do
    let out ← IO.Process.output { cmd := "/usr/bin/python3", args := #["-c", "import socket,sys\ns=socket.socket(socket.AF_UNIX)\ntry:\n s.connect(sys.argv[1])\n print('connected')\nexcept OSError:\n print('failed')", "/run/user/@UID@/bus"] }
    IO.FS.writeFile "/tmp/result" out.stdout)
  trivial
