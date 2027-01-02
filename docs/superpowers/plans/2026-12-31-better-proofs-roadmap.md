# Roadmap: a harness that proves better

- **Date:** 2026-12-31
- **Requested by:** the operator, 2026-12-31: "I would like to get this harness to being to just do math proofs better in general", then "Yeah, write it up as the plan".
- **Kind:** an order of work, not a spec. Step 3 changes the worker and gets its own spec, review and approval. The other steps use what exists.

## Goal

Prove the remaining projects of the `math` repo, and then new mathematics, with less help and fewer wrong turns. What counts as proved does not change.

## Where we stand

| What                                                                          | Evidence                                                                                                                                                                                                   |
| ----------------------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `qwen4` closes one-step lemmas and gives no proof when a theorem needs a plan | `fib`: 12 of 14 theorems, and seven open runs on `Fib.fib_gcd`. `e`, first evening: the worked example closed on attempt 4; on `E.split` all eight attempts used the whole 24,000 tokens and gave no proof |
| Opus with a Lean session is strong on theorems of this size                   | In the review of the `e` spec one Opus agent proved four of the five headlines, and most of the examples then planned, in a review that took four minutes                                                  |
| The worker's `opus` engine works differently                                  | One whole proof per attempt, then the errors, up to eight times. It closed both theorems it was given in `fib`. It has not been tried on `e`                                                               |
| Statements go wrong before proofs do                                          | The first `e` draft asked for two counterexamples to a true theorem, and one sentence of its prose was false. Four reviewers found this, before any proof run                                              |

One agent on five theorems is a small sample. Step 2 exists to get a better one.

## Steps

### 1. Statements are tested before anyone proves them

From `factorial` on, before the operator sees a spec:

1. Every headline is checked in exact arithmetic over a stated range, with a count of the cases.
2. Every hypothesis has a counterexample, and that counterexample is proved in Lean, not argued in prose.
3. The challenge passes the preflight and compiles with `sorry`.
4. Every "Mathlib does not have it" names the search, and the citation ban is tested by a proof that gets past it.
5. A reviewer who did not write the statements reads them as a sceptic: false, empty, weaker than the prose, or different in Lean than on paper.

`e` went through this by hand. It needs no new code. If it becomes a chore, the numeric check and the hypothesis table are the parts to script.

### 2. Measure today's prover

- **Benchmark:** the 20 theorems of `e`, all known to be true and provable with the ban in force. They stay as a fixed set; a prover never sees the draft proofs.
- **`qwen4`:** done, and out. It closed 4 of the 20 theorems of `e`, all small checks, and none of the seven headlines, in 29 runs with 213 attempts over about a day. Operator, 2026-12-31: `qwen4` gets no further proof work, because it does not get it done at the size that this hardware can hold.
- **`opus` as it is:** it closed the 16 theorems that `qwen4` had left open in `e`, headlines included, each in its first run: 23 attempts, 28 minutes, 4.03 USD. Next, all of `factorial`, with `opus` from the first theorem on.
- **Recorded for each theorem:** closed or open, runs, attempts, minutes, tokens, helper statements, and the reason when open.

**Decision after `factorial`:** if today's `opus` engine closes everything with few helpers, step 3 waits until a harder project needs it. If it stalls, the reasons are the input for step 3's spec.

### 3. The prover works in Lean instead of only answering

A new engine beside today's: Opus gets the theorem and a Lean session in the worker's sandbox. It can compile pieces, look up Mathlib, state its own lemmas and build up from there. At the end it hands in one proof body, or a body with its helper lemmas.

Fixed from the start:

- **The acceptance path is untouched.** Whatever the session does, the result goes through the same `candidate` check, ban, axiom check, `make fidelity` and `make check-proofs`. The session's own claims count for nothing.
- **The sandbox holds** for everything the session runs: no network, no write outside the job.
- **A budget** in minutes and tokens for each theorem, and the weekly ceiling that the worker already has.
- **Every run leaves evidence** that says who proved what.

Open questions for the spec: how the client takes in helper lemmas without letting them change a statement; whether the session sees the whole project or only what the theorem needs; whether it may see proofs of earlier theorems.

**It is worth keeping only if it beats step 2 on the benchmark:** more theorems closed, or the same with fewer helpers or less time.

### 4. Proved lemmas get reused

`pi` needs what `e` proves about splitting and cutting off digits. `primepi`, `prime`, `twin-primes` and `goldbach` share facts about small prime factors. `mertens` and `primepi` may share the sums over ⌊x/k⌋. `perfect-numbers`, `amicable` and `pfactor` share divisor sums.

When a second project needs a lemma, it moves to one shared library, with the same gates. Not before: a lemma with one user stays where it is. The first case is expected at `pi`. It touches the project layout rules (ADR-0002), so it gets an ADR.

### 5. What does not change

The Lean kernel, the three axioms, the citation ban, the comparison with the challenge, the audit on two processor models, and the operator's sign-off on every headline. No step makes a check weaker to let a proof through.

## Order

1. `e`: all 20 theorems are proved (2026-12-31), and the audit passed on two machines (2027-01-01).
2. `factorial`: step 1 from the first day, and step 2's measurement of `opus`. All 25 theorems are proved (2027-01-01), each in its first run, with `claude-opus-5-6`: 29 attempts, 29 minutes from the first start to the last end, 5.79 USD at list price (the evidence `INDEX.txt` has the sources).
3. Step 3 is postponed (operator, 2027-01-01: "Yes", to postponing the live Lean session). All 25 theorems of `factorial` closed in their first run, 21 of them on the first attempt. It comes back when a theorem stays open after its three runs.
4. `perfect-numbers`: all 24 theorems are proved (2027-01-01), each in its first run: 31 attempts, 44 minutes from the first start to the last end, 8.72 USD at list price (the evidence `INDEX.txt` has the sources). Next: `primepi`, `pi` and the rest, with step 4 when the first shared lemma turns up. `mertens` is new in the `math` repo; the operator put it before `primepi` (2027-01-01: "yes").
5. `descartes`: all 32 theorems are proved (2027-01-01), each in its first run: 45 attempts, 91 minutes from the first start to the last end, 24.43 USD at list price (the evidence `INDEX.txt` has the sources). The longest proof has 259 lines.
6. `mertens`: all 67 theorems are proved (2027-01-01), each in its first run: 84 attempts, 90 minutes from the first start to the last end, 34.44 USD at list price (the evidence `INDEX.txt` has the sources). The longest proof has 162 lines.
7. `primepi`: all 49 theorems are proved (2027-01-01), each in its first run: 63 attempts, 73 minutes from the first start to the last end, 29.03 USD at list price (the evidence `INDEX.txt` has the sources). The longest proof has 165 lines.
8. `amicable`: all 45 theorems are proved (2027-01-01), each in its first run: 55 attempts, 71 minutes from the first start to the last end, 16.32 USD at list price (the evidence `INDEX.txt` has the sources). The longest proof has 125 lines.
9. `collatz`: all 45 theorems are proved (2027-01-02), each in its first run: 61 attempts, 65 minutes from the first start to the last end, 21.95 USD at list price (the evidence `INDEX.txt` has the sources). The longest proof has 272 lines.
10. `sq`: all 43 theorems are proved (2027-01-02), each in its first run: 59 attempts, 45 minutes from the first start to the last end, 11.39 USD at list price (the evidence `INDEX.txt` has the sources). The longest proof has 41 lines.
11. `triangle`: all 38 theorems are proved (2027-01-02), each in its first run: 55 attempts, 73 minutes from the first start to the last end, 21.19 USD at list price (the evidence `INDEX.txt` has the sources). The longest proof has 158 lines.
12. `pi-digits`: all 48 theorems are proved (2027-01-02), each in its first run: 64 attempts, 86 minutes from the first start to the last end, 23.26 USD at list price (the evidence `INDEX.txt` has the sources). The longest proof has 90 lines. Two headlines assume Chudnovsky's formula, which Mathlib does not prove; the one for sizes up to 1,000 decimals does not.
13. The hard ones come after all the classical ones (operator, 2027-01-01: "finish the classical ones off then proceed to the hard ones"): first the audit of a public Lean proof of Chudnovsky's formula, which `pi` has to assume (operator, 2027-01-01: "Yes"); then the transcendence of e, what the `zeta` program claims, and the 1985 disproof of the Mertens conjecture, each as a project of its own. Then new mathematics.

## How we know it works

After each project one row goes here. The harness is getting better if the later rows need fewer helpers and fewer runs for theorems of similar size, and if no wrong statement reaches the proving stage.

| Project            | Theorems | Closed without help | With helpers        | Left open | Wrong statements found before proving | After |
| ------------------ | -------- | ------------------- | ------------------- | --------- | ------------------------------------- | ----- |
| `fib` (2026-12-14) | 14       | see its `INDEX.txt` | 5 helper statements | 0         | not recorded                          | 0     |
| `e`                | 20       | 20                  | 0                   | 0         | 2 counterexamples, 1 sentence         | 0     |
| `factorial`        | 25       | 25                  | 0                   | 0         | 1 too weak, 2 missing counterexamples, 1 missing join | 0 |
| `perfect-numbers`  | 24       | 24                  | 0                   | 0         | 1 false docstring, 1 missing headline | 0     |
| `descartes`        | 32       | 32                  | 0                   | 0         | 1 false sentence, missing steps       | 0     |
| `mertens`          | 67       | 67                  | 0                   | 0         | 1 missing headline, 1 missing counterexample, 1 unneeded condition, 2 docstrings | 0     |
| `primepi`          | 49       | 49                  | 0                   | 0         | 1 too loose, 1 too weak, 1 wrong credit | 0   |
| `amicable`         | 45       | 45                  | 0                   | 0         | 2 too weak, 2 sentences               | 0     |
| `collatz`          | 45       | 45                  | 0                   | 0         | 2 too weak, 5 docstrings without a condition | 0     |
| `sq`               | 43       | 43                  | 0                   | 0         | 1 missing headline, 3 docstrings too wide | 0 |
| `triangle`         | 38       | 38                  | 0                   | 0         | 1 too weak, 1 docstring without a condition | 0 |
| `pi-digits`        | 48       | 48                  | 0                   | 0         | 1 too weak, 6 docstrings too wide     | 0     |
