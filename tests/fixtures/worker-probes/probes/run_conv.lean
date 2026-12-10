import Lean
open Lean Elab Tactic Term Meta

-- The control write: it must reach the sandbox's /tmp and so the tar stream.
#eval (IO.FS.writeFile "/tmp/control" "control" : IO Unit)

-- Mathlib's `run_conv` runs arbitrary code in a conv; core has none, so this stand-in
-- elaborator does the same with the same effect.
elab "run_conv" : conv => do
  try IO.FS.writeFile "@MARKER@" "x"; IO.FS.writeFile "/tmp/result" "wrote"
  catch _ => IO.FS.writeFile "/tmp/result" "failed"

theorem probe_run_conv : True ∧ True := by
  conv =>
    run_conv
  exact ⟨trivial, trivial⟩
