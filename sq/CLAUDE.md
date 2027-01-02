# sq — Claude Code Instructions

The two programs that list the squares of at most ten digits, in Lean 4: the loop, the end of the list, the 64-bit words of Rust, and the text of the file. Read the repo-root `CLAUDE.md` first; its rigor rules apply here.

- `challenge/SqChallenge.lean`, `comparator.json` and `forbidden.json` are operator-reviewed. Never edit them to make a gate pass.
- Every proof body arrives through `worker_client.py prove sq <theorem> --engine opus --apply`; never write one by hand (spec 2027-01-01-sq-design).
- `Sq/Basic.lean` holds the proofs. Its text outside the proof bodies is the spec's `skeleton.lean.txt`, and `verify_prove_journal.py` needs it to be what the engine was sent. Add helper statements only, and import modules under `Mathlib.` by name, never `Mathlib`, `Mathlib.Tactic` or the Archive.
- `forbidden.json` bans nothing: Mathlib has none of the headlines.
- Do not let Lean work out the list for ten digits. `Sq.text_lines` and `Sq.size_formula` are there so that 99,999 lines need not be written: rewrite with them while the last root is still a square root, and put in 99999 after that.
- `Sq.run`, `Sq.last_line`, `Sq.three_ways` and `Sq.the_file` are about Python's loop. Rust gets them through `Sq.words`, up to 19 digits, and `Sq.the_file_rust` says it for the file.
- Sanity checks are named `theorem`s, never `example`s.
- Gates: `make fidelity LIB=Sq`, `make check-proofs LIB=Sq`.
