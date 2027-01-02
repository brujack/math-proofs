# pfactor: two programs take a number apart into primes, and where "prime" is a proof

- **Date:** 2027-01-01
- **Status:** Approved
- **Approved:** 2027-01-02, operator: "And approved", to the question "do you approve both the `pfactor` and `clique` specs as revised, accept how their review findings were handled, and want me to queue their proofs on the worker after `goldbach`?"
- **Requested by:** the operator, 2027-01-01: "yes", to the design with the headlines `Pfactor.trial`, `Pfactor.factorize`, `Pfactor.primes_pass`, `Pfactor.rho`, `Pfactor.facts` and `Pfactor.cole`. `Pfactor.composite_right` came in after the review.

**"Prime" is proved only below 100,003²; from there on, a printed number has passed the strong Baillie-PSW test and has no prime divisor up to 100,000.**

## Problem

The `math` repo's `pfactor` project has two programs, in Python and in Rust, that write a whole number as a product of primes: `360 = 2^3 × 3^2 × 5`. They work in the same steps and print the same lines.

First they divide by every prime up to 100,000. What is left is called prime when it is below 100,003² = 10,000,600,009. From there on the strong Baillie-PSW test decides. What fails it is split: as a perfect power, by Pollard's rho with Brent's rounds, or by elliptic curves. Each part goes through the test again. A part that nothing splits is parked, and at the end it is printed as "composite, unfactored".

The project's pages give the idea of each method and prove the rule behind the limit. The tests compare results. Three questions stay open. Is the answer right whichever way the parts are split and parked, with every exponent right and no number twice? Is a part that is called composite really composite? And does rho overlook a divisor when it takes one gcd for 100 steps? This project answers all three.

It also says where the word "prime" is a proof. Nobody has a proof that only primes pass the strong Baillie-PSW test. Pomerance gave an argument in 1984, which is not a proof, that composite numbers which pass should exist, and many of them. No such number is known. Jan Feitsma listed the 118,968,378 composite numbers below 2^64 that pass Fermat's rule with base 2. Jeff Gilchrist (24 October 2009) and Charles Greathouse (11 July 2011) found none among them that passes the whole test, and Baillie, Fiori and Wagstaff say the same in 2021 for the Lucas half in its usual form. All of them used Feitsma's list, and Thomas Nicely's page about the test says that there has been no completely independent check. That is a long computer search by others. It cannot be proved here, and no theorem uses it. The `math` pages do not mention it.

The test is by Robert Baillie, Carl Pomerance, John Selfridge and Samuel Wagstaff: Baillie and Wagstaff joined the two halves in *Lucas pseudoprimes* (1980), and Pomerance, Selfridge and Wagstaff studied numbers that pass with base 2 in *The pseudoprimes to 25 · 10^9* (1980). The walk called rho is by John Pollard (1975), and its rounds are by Richard Brent (1980).

That the code carries out these methods stays a matter of the tests.

It follows the [roadmap](../plans/2026-12-31-better-proofs-roadmap.md).

Checked against the pinned Mathlib: it has no theorem about a program that takes numbers apart. It has no Baillie-PSW test, no strong Lucas test with the sequences `U` and `V`, and no rho. It has another test named after Lucas, which needs the prime factors of `p - 1` and which the proof of Cole's two primes uses, the Lucas-Lehmer test, and Fermat pseudoprimes. It also has Fermat's rule, Euler's criterion for squares, and the rules for the number and the sum of the divisors and for Euler's function of a product. The proofs may use all of these. So nothing is banned, and the challenge has no converse.

**Earlier formal proofs**, searched on 1 January 2027: on the web with two questions ("Isabelle Archive of Formal Proofs probabilistic primality test Miller-Rabin Fermat Solovay-Strassen Pollard rho factorization formalization" and "formal verification Baillie-PSW primality test strong Lucas test Lean 4 Coq Rocq Isabelle"); on GitHub among repositories in Lean with "miller rabin", "primality", "pollard", "factorization", "pratt certificate" and, in any language, "baillie"; in GitHub's index of files in Lean, Isabelle and Coq with "MillerRabin", "pollard", "StrongLucas", "BailliePSW", "baillie", "strong_lucas" and "brent rho"; and in the GitHub mirror of the Archive of Formal Proofs. The statements were read at the named commits. Nothing was compiled, and no code was copied.

| Where | Commit | What it has | How it differs |
| ----- | ------ | ----------- | -------------- |
| [mizar/PseudoPrimeLean](https://github.com/mizar/PseudoPrimeLean), Lean 4 | `4d2eba4f73` | **every prime passes a Baillie-PSW test** with the strong Lucas half, search for `D` included (`bailliePSW_spec_unconditional`) | its search waits for the symbol -1 and does not stop at 0. It is about a test and not about a program that takes numbers apart. Its one other branch has pieces of the Lucas test, but not this theorem |
| [Vilin97/PrimeFactorLean](https://github.com/Vilin97/PrimeFactorLean), Lean 4 | `d26f6a704b` | **a program that takes numbers apart in 17 ways, with a proof that the answer is a list of primes whose product is the number** (`factor_total_correct`); a collision in a batch of Brent's rho shows in the gcd (`brent_collision_divides_gcd`) | it is a new program, written for its proof. It proves each factor prime with a certificate, so it has no probable primes and no unfinished answers. Of its six other branches four are older states, and two change only programs and measurements |
| [mit-pdos/perennial](https://github.com/mit-pdos/perennial), Lean 4 | `4e3b8c8bf8` | the function `ProbablyPrime` of the Go library, with its code; every prime passes its Lucas half (`lucas_pass`) | the "extra strong" form of the Lucas test, with other parameters. Of its 114 branches only the main one, `lean`, has these files |
| [mhogrefe/azurite](https://github.com/mhogrefe/azurite), Lean 4 | `99789653db` | every prime passes the strong test to any base, and the plain Lucas test with the same search for `D` (`isLucasProbablePrime_of_prime`) | the plain and not the strong Lucas test. It has a program for Brent's rho, and no theorem about it was found. Its two other branches are older states |
| [leanprover/hex-primality](https://github.com/leanprover/hex-primality), Lean 4 | `879799b615` | what its rho returns is a true divisor (`rhoFactor?_spec`) | nothing on what rho may overlook, and no Lucas test for probable primes. It has one branch |
| [Probabilistic_Prime_Tests](https://www.isa-afp.org/entries/Probabilistic_Prime_Tests.html), Isabelle, by Daniel Stüwe and Manuel Eberl, 2019 | the published entry | the tests of Fermat, Miller and Rabin, and Solovay and Strassen | no Lucas test |
| [TortoiseHare](https://www.isa-afp.org/entries/TortoiseHare.html), Isabelle, by Peter Gammie, 2015 | the published entry | the ways of Floyd and of Brent to find a circle in a walk | no gcd, no batches and no divisor |
| [thery/coqprime](https://github.com/thery/coqprime), Coq | `ab9aea8e0a` | certificates that a number is prime, and the Lucas-Lehmer test | no probable primes and no rho, in none of its nine branches |
| [gp508/Pollard](https://github.com/gp508/Pollard), Isabelle | `8f0b3af375` | what a simple rho returns divides the number | no batches. It has one branch |

So two things that are proved here have been proved before in other forms: that every prime passes a Baillie-PSW test, and that a program's answer multiplies back to the number. In none of these sources did the search find the rest: an answer whose parts only passed a test, with parked and settled parts and exact exponents; that the first gcd other than 1 comes from its own batch with nothing overlooked before it; or anything about these two programs. A search can miss things, so no text says that this is the first proof.

## Design

### 1. The project

A project `pfactor`, library `Pfactor`, laid out like `descartes`. All imports are named modules, settled before the first prove run. `pfactor/forbidden.json` is `{"forbidden": {}}`. It bans nothing, because no constant of Mathlib is one of the headlines. The nearest are `Nat.Coprime.card_divisors_mul`, `Nat.Coprime.sum_divisors_mul` and `Nat.totient_mul`, which give one step of the first three parts of `Pfactor.facts`. They stay allowed.

### 2. How the programs are written down

`/` between whole numbers rounds down, `%` is the remainder, `∣` means "divides", and a list of pairs `(p, e)` stands for the product of the powers `p ^ e`. `.1` and `.2` are the two halves of a pair. In whole numbers a subtraction stops at 0.

What a program does is a condition of its theorem. A loop is a function with a rule, or a row of states with a rule from one to the next.

- **Dividing out.** `R v w` is what is left of `w` after dividing by `v` as often as it goes, and `E v w` is how often that was.
- **Trial division.** `P ps m` is the pair that `trial_divide` returns when the primes `ps` are still to be tried and `m` is left: the recorded factors and the rest. `P` is the Python loop. `P'` in `Pfactor.trial_rust` is the Rust loop, which asks its questions in another order.
- **The first loop of `factorize`.** `F t`, `W t` and `K t` are the recorded factors, the waiting parts and the parked parts after `t` steps. The next part stands first in `W t`; the programs keep it last. A step accepts the part, splits it into any two numbers above 1, or parks it. `T` is the test for parts from `100003 ^ 2` on. Any `T` is allowed.
- **Settling the parked parts.** This is the function `_settle` in Python and `settle` in Rust. First each recorded number is divided out of all parked parts: `G i` and `H i` are the factors and the parts after `i` of them. Then the first parked part that is accepted is taken off, again and again: `B t` and `C t`. `O` and `Z` are the printed factors and the unfactored parts, sorted.
- **The test.** `jacobiSym D p` is the Jacobi symbol. For a prime `p` it is 1 when `D` leaves the remainder of a square modulo `p`, -1 when it does not, and 0 when `p` divides `D`. For other odd `p` it is a product of such symbols, and it can be worked out without knowing any factor. `U` and `V` are the two Lucas sequences, given by their rule from one member to the next. `D`, `Q` and the members of `U` and `V` are whole numbers that can be negative; `(p : ℤ) ∣ U s` says that `p` divides such a number.
- **Rho.** `Y i` is the walk, `d j i` the difference number `i` of round `j`, and `a j k` the collected product after `k` differences of that round. Batch `b` ends after `100 * (b + 1)` differences, or at the end of the round.

### 3. The headline theorems

```lean
theorem Pfactor.trial (R E : ℕ → ℕ → ℕ)
    (hR : ∀ v w, 1 < v → 0 < w → R v w = if v ∣ w then R v (w / v) else w)
    (hE : ∀ v w, 1 < v → 0 < w → E v w = if v ∣ w then E v (w / v) + 1 else 0)
    (P : List ℕ → ℕ → List (ℕ × ℕ) × ℕ) (hP₀ : ∀ m, P [] m = ([], m))
    (hP : ∀ p ps m, P (p :: ps) m =
      if R p m < p * p then
        ((if 0 < E p m then [(p, E p m)] else []) ++ (if 1 < R p m then [(R p m, 1)] else []), 1)
      else ((if 0 < E p m then [(p, E p m)] else []) ++ (P ps (R p m)).1, (P ps (R p m)).2))
    (n : ℕ) (hn : 0 < n) (A : List (ℕ × ℕ)) (c : ℕ)
    (h : P ((List.range 100001).filter Nat.Prime) n = (A, c)) :
    (A.map fun f ↦ f.1 ^ f.2).prod * c = n ∧
    (∀ f ∈ A, f.1.Prime ∧ 1 ≤ f.2 ∧ f.1 < 100003 ^ 2) ∧ (A.map Prod.fst).Pairwise (· < ·) ∧
    (c = 1 ∨ 99991 ^ 2 < c ∧ (∀ f ∈ A, f.1 ≤ 100000) ∧
      ∀ q, q.Prime → q ∣ c → 100000 < q)

theorem Pfactor.factorize (T : ℕ → Prop) (R E : ℕ → ℕ → ℕ)
    (hR : ∀ v w, 1 < v → 0 < w → R v w = if v ∣ w then R v (w / v) else w)
    (hE : ∀ v w, 1 < v → 0 < w → E v w = if v ∣ w then E v (w / v) + 1 else 0)
    (n c : ℕ) (A : List (ℕ × ℕ)) (hn : (A.map fun f ↦ f.1 ^ f.2).prod * c = n)
    (hA : ∀ f ∈ A, f.1.Prime ∧ 1 ≤ f.2 ∧ f.1 < 100003 ^ 2) (hA' : (A.map Prod.fst).Pairwise (· < ·))
    (hc : c = 1 ∨ (∀ f ∈ A, f.1 ≤ 100000) ∧ ∀ q, q.Prime → q ∣ c → 100000 < q)
    (N : ℕ) (F : ℕ → List (ℕ × ℕ)) (W K : ℕ → List ℕ)
    (h₀ : F 0 = A ∧ W 0 = (if 1 < c then [c] else []) ∧ K 0 = [])
    (hs : ∀ t < N, ∃ v rest, W t = v :: rest ∧
      ((v < 100003 ^ 2 ∨ T v) ∧ F (t + 1) = F t ++ [(v, 1 + (rest.map (E v)).sum)] ∧
          W (t + 1) = (rest.map (R v)).filter (· ≠ 1) ∧ K (t + 1) = K t ∨
        ¬ (v < 100003 ^ 2 ∨ T v) ∧ F (t + 1) = F t ∧
          ((∃ a b, 1 < a ∧ 1 < b ∧ a * b = v ∧ W (t + 1) = a :: b :: rest ∧ K (t + 1) = K t) ∨
            W (t + 1) = rest ∧ K (t + 1) = K t ++ [v])))
    (hN : W N = [])
    (G : ℕ → List (ℕ × ℕ)) (H : ℕ → List ℕ) (hg₀ : G 0 = F N ∧ H 0 = K N)
    (hg : ∀ i < (F N).length, ∃ l p e r, G i = l ++ (p, e) :: r ∧ l.length = i ∧
      G (i + 1) = l ++ (p, e + ((H i).map (E p)).sum) :: r ∧ H (i + 1) = (H i).map (R p))
    (M : ℕ) (B : ℕ → List (ℕ × ℕ)) (C : ℕ → List ℕ)
    (hb₀ : B 0 = G (F N).length ∧ C 0 = (H (F N).length).filter (· ≠ 1))
    (hb : ∀ t < M, ∃ l v r, C t = l ++ v :: r ∧ (∀ x ∈ l, ¬ (x < 100003 ^ 2 ∨ T x)) ∧
      (v < 100003 ^ 2 ∨ T v) ∧ B (t + 1) = B t ++ [(v, 1 + ((l ++ r).map (E v)).sum)] ∧
      C (t + 1) = ((l ++ r).map (R v)).filter (· ≠ 1))
    (hM : ∀ x ∈ C M, ¬ (x < 100003 ^ 2 ∨ T x))
    (O : List (ℕ × ℕ)) (Z : List ℕ) (hO : O.Perm (B M) ∧ (O.map Prod.fst).Pairwise (· ≤ ·))
    (hZ : Z.Perm (C M)) :
    (O.map fun f ↦ f.1 ^ f.2).prod * Z.prod = n ∧
    (O.map Prod.fst).Pairwise (· < ·) ∧
    (∀ f ∈ O, 1 ≤ f.2 ∧ (f.1 < 100003 ^ 2 ∧ f.1.Prime ∨
      100003 ^ 2 ≤ f.1 ∧ T f.1 ∧ ∀ q, q.Prime → q ∣ f.1 → 100000 < q)) ∧
    (∀ f ∈ O, f.1 ≤ 100000 → f.2 = n.factorization f.1) ∧
    ((∀ f ∈ O, f.1.Prime) → ∀ f ∈ O, f.2 = n.factorization f.1) ∧
    ((∀ p, p.Prime → 100003 ^ 2 ≤ p → T p) → ∀ u ∈ Z, ¬ u.Prime) ∧
    ∀ u ∈ Z, 100003 ^ 2 ≤ u ∧ ¬ T u ∧ (∀ q, q.Prime → q ∣ u → 100000 < q) ∧
      ∀ f ∈ O, ¬ f.1 ∣ u

theorem Pfactor.primes_pass (p : ℕ) (hp : p.Prime) (h : 19 ≤ p) :
    (∀ r s, p - 1 = 2 ^ r * s → s % 2 = 1 →
      2 ^ s % p = 1 ∨ ∃ t < r, 2 ^ (2 ^ t * s) % p = p - 1) ∧
    ∃ i, 2 * i + 5 < p ∧ (∀ j < i, jacobiSym ((-1) ^ j * (2 * j + 5)) p = 1) ∧
      jacobiSym ((-1) ^ i * (2 * i + 5)) p = -1 ∧
      ∀ (Q : ℤ) (U V : ℕ → ℤ), Q = (1 - (-1) ^ i * (2 * i + 5)) / 4 → U 0 = 0 → U 1 = 1 →
        (∀ k, U (k + 2) = U (k + 1) - Q * U k) → V 0 = 2 → V 1 = 1 →
        (∀ k, V (k + 2) = V (k + 1) - Q * V k) → ∀ r s, p + 1 = 2 ^ r * s → s % 2 = 1 →
          (p : ℤ) ∣ U s ∨ ∃ t < r, (p : ℤ) ∣ V (2 ^ t * s)

theorem Pfactor.composite_right (T : ℕ → Prop)
    (hT : ∀ p, T p ↔ ((∀ r s, p - 1 = 2 ^ r * s → s % 2 = 1 →
      2 ^ s % p = 1 ∨ ∃ t < r, 2 ^ (2 ^ t * s) % p = p - 1) ∧
    ∃ i, 2 * i + 5 < p ∧ (∀ j < i, jacobiSym ((-1) ^ j * (2 * j + 5)) p = 1) ∧
      jacobiSym ((-1) ^ i * (2 * i + 5)) p = -1 ∧
      ∀ (Q : ℤ) (U V : ℕ → ℤ), Q = (1 - (-1) ^ i * (2 * i + 5)) / 4 → U 0 = 0 → U 1 = 1 →
        (∀ k, U (k + 2) = U (k + 1) - Q * U k) → V 0 = 2 → V 1 = 1 →
        (∀ k, V (k + 2) = V (k + 1) - Q * V k) → ∀ r s, p + 1 = 2 ^ r * s → s % 2 = 1 →
          (p : ℤ) ∣ U s ∨ ∃ t < r, (p : ℤ) ∣ V (2 ^ t * s))) :
    ∀ p, p.Prime → 100003 ^ 2 ≤ p → T p

theorem Pfactor.rho (m c : ℕ) (hm : 1 < m) (Y : ℕ → ℕ)
    (hY : ∀ i, Y (i + 1) = (Y i * Y i + c) % m) (d : ℕ → ℕ → ℕ)
    (hd : ∀ j i, d j i = ((Y (2 * 2 ^ j - 2) : ℤ) - Y (3 * 2 ^ j - 2 + i)).natAbs)
    (a : ℕ → ℕ → ℕ) (h₀ : a 0 0 = 1) (ha : ∀ j k, a j (k + 1) = a j k * d j (k + 1) % m)
    (ha' : ∀ j, a (j + 1) 0 = a j (2 ^ j)) (j b : ℕ)
    (hb : ∀ j' b', 100 * b' < 2 ^ j' → (j' < j ∨ j' = j ∧ b' < b) →
      Nat.gcd (a j' (min (100 * (b' + 1)) (2 ^ j'))) m = 1)
    (hs : Nat.gcd (a j (min (100 * (b + 1)) (2 ^ j))) m ≠ 1) :
    ∃ i, 100 * b < i ∧ i ≤ min (100 * (b + 1)) (2 ^ j) ∧ 1 < Nat.gcd (d j i) m ∧
      (∀ j' i', 1 ≤ i' → i' ≤ 2 ^ j' → (j' < j ∨ j' = j ∧ i' < i) → Nat.gcd (d j' i') m = 1) ∧
      (∀ p, p.Prime → p ∣ m → ∀ j' < j, 2 ^ j' < p) ∧
      ∀ g, g = (if Nat.gcd (a j (min (100 * (b + 1)) (2 ^ j))) m = m then Nat.gcd (d j i) m
        else Nat.gcd (a j (min (100 * (b + 1)) (2 ^ j))) m) →
        g ∣ m ∧ 1 < g ∧ (g = m ∨ 1 < m / g ∧ ¬ m.Prime)

theorem Pfactor.facts (O : List (ℕ × ℕ)) (hO : ∀ f ∈ O, f.1.Prime ∧ 1 ≤ f.2)
    (hO' : (O.map Prod.fst).Nodup) (n : ℕ) (hn : (O.map fun f ↦ f.1 ^ f.2).prod = n)
    (S : List ℕ) (hS : S.Pairwise (· ≤ ·))
    (hS' : S.Perm (O.foldl (fun S f ↦
      S.flatMap fun d ↦ (List.range (f.2 + 1)).map fun k ↦ d * f.1 ^ k) [1])) :
    (O.map fun f ↦ f.2 + 1).prod = n.divisors.card ∧
    (O.map fun f ↦ (f.1 ^ (f.2 + 1) - 1) / (f.1 - 1)).prod = ∑ d ∈ n.divisors, d ∧
    (O.map fun f ↦ f.1 ^ (f.2 - 1) * (f.1 - 1)).prod = n.totient ∧
    S.Pairwise (· < ·) ∧ ∀ d, d ∈ S ↔ d ∣ n

theorem Pfactor.cole : 2 ^ 67 - 1 = 193707721 * 761838257287 ∧ Nat.Prime 193707721 ∧
    Nat.Prime 761838257287 ∧ 2 ^ 67 - 1 = 147573952589676412927 ∧
    (2 ^ 67 - 1).primeFactorsList = [193707721, 761838257287]
```

In words:

- **`Pfactor.trial`**: for every number above 0, the Python function `trial_divide` records primes below 100,003² in rising order, each once, with exponents of at least 1. Their powers times the rest are the number. The rest is 1, or it is above 99,991² and has no prime divisor up to 100,000. `Pfactor.trial_rust` says that the Rust loop gives the same pair.
- **`Pfactor.factorize`**: whichever way the parts are split and parked, the printed powers times the unfactored parts are the number, and the printed numbers rise, so none comes twice. Each printed number is below 100,003² and prime, or it is at least 100,003², passed the test `T` and has no prime divisor up to 100,000. The exponent of each printed number up to 100,000 is exact, whatever `T` accepts. If all printed numbers are prime, every exponent is exact, in an unfinished answer as well. If `T` passes every prime from 100,003² on, no unfactored part is prime. Both programs follow these steps.
- **`Pfactor.primes_pass`**: every prime from 19 on passes the strong Baillie-PSW test, with the search for its number `D`.
- **`Pfactor.composite_right`**: with this test as `T`, the condition in `Pfactor.factorize` holds: every prime from 100,003² on passes. So a part that is printed as composite is composite.
- **`Pfactor.rho`**: in one walk, the first gcd other than 1 comes from a difference in that very batch, and no earlier difference shared a divisor with the number. So nothing was overlooked, and the walk back ends inside the batch. The result divides the number. It is the number itself, which counts as a failure, or a true split. That there is such a gcd, when nothing limits the number of steps, is `Pfactor.rho_ends`: for a prime `p` that divides the number it comes at the latest in the first round with at least `p` differences.
- **`Pfactor.facts`**: for a list of different primes with exponents from 1 on, the three products behind `--facts` are the number of divisors, their sum and Euler's function, and the sorted list of divisors holds every divisor exactly once.
- **`Pfactor.cole`**: 2^67 − 1 is 193,707,721 · 761,838,257,287, both are primes, and they are all its prime factors. The programs accept the second one only because it passes the test. Here it is proved.

### 4. What they do not say

- **That a printed number from 100,003² on is prime.** `Pfactor.factorize` says of such a number only that it passed the test `T` and has no prime divisor up to 100,000. The docstring opens with that sentence. `Pfactor.test_alone` shows that half of the test is not enough: 100,057 · 700,393 has no prime divisor up to 100,000 and passes with base 2.
- **That `--facts` and the list are right for every answer.** `Pfactor.facts` speaks of primes. Both programs print τ, σ, φ and the list of divisors also when a number from 100,003² on only passed the test. Then they are right only if that number is prime. The list is printed only when it has at most 1000 members, and for a finished answer; otherwise a note or the number of divisors stands there. For an unfinished answer `--facts` prints a note too.
- **That the code carries out these steps.** This was read in `pfactor.py` and in `trial.rs`, `prime.rs`, `pipeline.rs` and `rho.rs`, and tested with `check.py.txt`. It is not proved.
- **That the libraries work out this test.** Python calls gmpy2, and Rust calls GMP. This was read in the sources of gmpy2 2.3.2 and GMP 6.3.0, and the test as the theorem writes it agreed with the real gmpy2 on 17,457 numbers, and with GMP's function and the Rust function `classify` on 2,466. That is a test and no proof. Both libraries reach `U` and `V` by doubling, which is not proved. Two corners differ: gmpy2 stops with an error when its search for `D` reaches 1,000,000, and GMP has a limit of its own, above which it answers "prime" without the Lucas part. No number is known to get there.
- **Elliptic curves.** A curve's result `g` is a gcd with the part, and both programs use it only when it is above 1 and below the part. So a wrong curve cannot cause a wrong split. This was read in the code. That a curve finds anything, and its two stages, are not covered.
- **How fast anything is found.** That a walk or a curve is lucky is not provable here. The budget of 2^20 steps is not in `Pfactor.rho`. Python takes the steps of a batch off the budget before it makes them, and Rust one at a time; both give up with no result.
- **That an answer is complete.** An unfinished answer meets the theorem too.
- **The sieve and the root.** That each program's own list holds exactly the primes up to 100,000 is not proved here, and neither is the integer root.
- **The word size.** The numbers that are taken apart have unlimited size in both programs, and so have the exponents in Python. The Rust program keeps an exponent in 32 bits. The theorems have no such limit. An exponent above 4,294,967,295 needs a number of more than 500 megabytes. The Rust program also multiplies two primes up to 100,000, and that fits in 64 bits.
- **The lines of `--gcd` and `--lcm`.** Both programs compare them with Euclid's algorithm at each run and refuse to print a line that differs.
- **The class of `--facts`** ("abundant", "perfect", "deficient"), the tree, the trace, the text of the output, the worker processes, running time and memory.

The project README will have a list "Not covered" with these points.

### 5. Conditions and their counterexamples

| Condition | Without it | Theorem |
| --------- | ---------- | ------- |
| `hn` in `Pfactor.trial` | for 0 the rules fix nothing: some functions meet them and give no factors and the rest 1 | `Pfactor.trial_zero` |
| the list of all primes in `Pfactor.trial` | without 3, the number 9 is recorded as a prime | `Pfactor.trial_needs_all` |
| `hA` in `Pfactor.factorize`, prime | with 4 recorded at the start, 4 is printed | `Pfactor.factorize_needs` |
| `hA` in `Pfactor.factorize`, exponent | the exponent 0 is printed | `Pfactor.factorize_needs` |
| `hA` in `Pfactor.factorize`, below 100,003² | with 761,838,257,287 recorded at the start and a test that refuses it, it is printed all the same | `Pfactor.factorize_needs` |
| `hA'` in `Pfactor.factorize` | the prime 2 is printed twice | `Pfactor.factorize_needs` |
| `hc` in `Pfactor.factorize`, no prime divisor up to 100,000 | with the rest 15, 15 is accepted and printed | `Pfactor.factorize_needs` |
| `hc` in `Pfactor.factorize`, recorded numbers up to 100,000 | with 100,003 recorded and the rest 100,003, it is printed twice | `Pfactor.factorize_needs` |
| `hp` in `Pfactor.primes_pass` | 100,003 · 100,019 fails with base 2 | `Pfactor.test_alone` |
| `h` in `Pfactor.primes_pass` | for the prime 11 the search finds no `D` below 11 | `Pfactor.small_primes_differ` |
| `hm` in `Pfactor.rho` | for `m = 0` a run has the gcd 24, which is no split | `Pfactor.rho_needs` |
| `hb` in `Pfactor.rho` | for 8,051 the third round has a gcd other than 1, but the second had 97 already | `Pfactor.rho_needs` |
| `hs` in `Pfactor.rho` | for 8,051 the first batch has the gcd 1 and no divisor | `Pfactor.rho_needs` |
| `hO` in `Pfactor.facts`, prime and exponent | 4 taken for a prime: 2 divisors and not 3; 3 with the exponent 0: 2 and not 1 | `Pfactor.facts_needs` |
| `hO'` in `Pfactor.facts` | 2 listed twice: 4 divisors and not 3 | `Pfactor.facts_needs` |

`Pfactor.cole` has no condition, and the one of `Pfactor.composite_right` says what `T` is. For `m = 1` every gcd is 1, so `hs` cannot hold and `Pfactor.rho` says nothing; the conditions for `m = 1` are not met by any run. The limit 19 in `Pfactor.primes_pass` is enough, and nobody claims that it is the smallest possible. `hn` in `Pfactor.factorize` and in `Pfactor.facts` only gives the product a name.

All other conditions of the headlines say what the program does: the rules of `R`, `E`, `D`, `Y`, `d` and `a`, the steps `h₀`, `hs`, `hg₀`, `hg`, `hb₀` and `hb` of the run, that its loops have come to their ends (`hN`, `hM`), and that the output is sorted (`hO`, `hZ`, `hS`, `hS'`). They have no counterexample, because another rule would be another program. The first loop does come to its end: `Pfactor.steps`.

**Such rules could contradict each other, and then a theorem would be true and say nothing.** No gate notices that. So for each of them a theorem with the same conditions shows that there is a case:

| Conditions of | Met by | Theorem |
| ------------- | ------ | ------- |
| `R` and `E` | functions for all numbers, and their values for 360 | `Pfactor.loops_exist` |
| `Pfactor.trial`, `Pfactor.trial_from`, `Pfactor.trial_rust` | functions with all six rules; Cole's number, with no factor recorded; 360 | `Pfactor.trial_exists`, `Pfactor.trial_cole`, `Pfactor.trial_360` |
| `Pfactor.factorize`, `Pfactor.first_loop`, `Pfactor.steps` | the whole run for 2^67 − 1, in three steps | `Pfactor.run_cole` |
| the same, `Pfactor.settle_divide` and `Pfactor.settle_last` | a whole run for a number with 32 digits, with two parked parts, one settled and one left | `Pfactor.run_parked` |
| `Pfactor.lucas_formulas`, `Pfactor.strong_lucas`, `Pfactor.primes_pass` | sequences for every `Q` | `Pfactor.lucas_exists` |
| `Pfactor.rho` and its steps | functions for every `m`, `c` and start; for 2^67 − 1 the run that finds 193,707,721 in batch 14 of round 12, after 13,786 steps | `Pfactor.rho_exists`, `Pfactor.rho_cole` |
| `Pfactor.facts` | the list of 360 | `Pfactor.facts_360` |

In the two whole runs the test is the exact one, "is prime", which passes every prime. In [conditions.lean.txt](2027-01-01-pfactor/conditions.lean.txt) this is done for all 46 theorems that have conditions. `met_<name>` is the theorem with the conclusion `False`, denied, and proved with a case, most of them of the programs' sizes. At the end Lean itself compares each one with its theorem. With one condition changed it stops with an error. So no theorem is empty. `applied_factorize`, `applied_rho` and `applied_facts` apply three headlines to such cases and say what comes out. `applied_composite` puts `Pfactor.factorize` and `Pfactor.composite_right` together: with the written-out test as `T`, which refuses 10,002,200,057, a run parks this number, and the two theorems say that it is not prime. So the two fit, and a change to only one of them would show. The external reviewer wrote it.

The side theorems' other counterexamples are `Pfactor.zero_hangs` for `0 < w` in the rules of `R` and `E`, `Pfactor.small_part_sharp` for both conditions of `Pfactor.small_part`, and `Pfactor.power_needs` for `hr` in `Pfactor.power_found`. The conditions of the other steps have none of their own, since no headline carries them.

### 6. Why it works

**Below 100,003².** Trial division records a last part only when it is below the square of the prime just tried, so below 99,991². A number that is not prime has a prime divisor whose square is at most the number. After trial division that divisor would be at least 100,003, the next prime.

**Any split will do.** A split keeps the product. An accepted part is divided out of all other parts at once, so it divides none of them later, and no divisor of them either. So it cannot come again. A parked part misses this, and `_settle` makes up for it.

**The loop ends.** Give each waiting part twice the number of its prime factors, less 1. Every step lowers the sum by at least 1.

**Primes pass with base 2.** `2 ^ (p - 1)` leaves the remainder 1, and modulo a prime only 1 and −1 have the square 1. So on the way from `2 ^ s` by squaring, the first 1 follows a −1, or it stands at the beginning.

**Primes pass the Lucas test.** `D` is no square modulo `p`. Take a field in which `p` is 0 and `D` has a square root `s`. Euler's criterion gives `s ^ p = -s`. So raising to the power `p` exchanges `a = (1 + s) / 2` and `b = (1 - s) / 2`, and `a ^ (p + 1) = b ^ (p + 1)`. Now the argument with the squares works for `a / b`. `U` is 0 where the powers of `a` and `b` are equal, and `V` is 0 where they are opposite.

**The search for `D` ends.** Suppose that all of 5, −7, 9, −11, ... below `p` were squares modulo `p`. If `p` leaves 1 by 4, then −1 is a square, and every number from 1 to `p - 1` would be one. If `p` leaves 3 by 4, then `p - 10` makes 2 a non-square, and `p - 14` makes it a square.

**"Composite" is right.** A prime passes the test, so what fails it is no prime.

**Rho overlooks nothing.** A product shares no divisor with `m` when none of its factors does. So the gcd of the collected product is above 1 exactly when one of the differences shares a divisor.

**Rho's search ends.** Modulo a prime `p` that divides `m`, the walk is in its circle after at most `p` steps, and the circle has at most `p` numbers. So in a round with at least `p` differences one of them is between two numbers that are equal modulo `p`.

### 7. How the proofs are made

Every proof body comes from the worker, with `worker_client.py prove pfactor <theorem> --engine opus --apply`.

1. PR1 starts with [skeleton.lean.txt](2027-01-01-pfactor/skeleton.lean.txt) (sha256 `58e96d5e40ca358d958445ec45a5d8309681705182c2727cb37ea8874e4a6f3a`) as `pfactor/Pfactor/Basic.lean`: the imports, all 66 statements in order, their docstrings, and an open body for each. After the first run only helper statements are added.
2. The theorems are proved in file order, where everything that a theorem needs is above it. Each gets up to three runs of `opus`, with at most four attempts a run.
3. A theorem that is still open after three runs stops the campaign, with a report to the operator. Then helper statements go in above it, and each helper and the theorem get up to three runs again. The README names the helpers.

The draft has 2,404 lines and no helpers. These are its longest proofs, in lines of the body:

| Theorem | Lines |
| ------- | ----- |
| `Pfactor.factorize` | 78 |
| `Pfactor.trial_from` | 69 |
| `Pfactor.rho_cole` | 68 |
| `Pfactor.factorize_needs` | 67 |
| `Pfactor.steps` | 66 |
| `Pfactor.facts` | 62 |
| `Pfactor.first_loop` | 60 |
| `Pfactor.run_parked` | 60 |
| `Pfactor.search_one` | 60 |
| `Pfactor.settle_divide` | 58 |
| `Pfactor.rho` | 54 |

All others take 45 lines or less. Of the other headlines `Pfactor.trial` takes 20, `Pfactor.primes_pass` 8, `Pfactor.composite_right` 1 and `Pfactor.cole` 15. Two proofs were split since the design. `Pfactor.trial_from` had 93 lines and has 69, with `Pfactor.trial_join` above it. `Pfactor.two_roots`, which needs a larger field, had 61 and has 25, with `Pfactor.symbol_minus_one`, `Pfactor.root_turns` and `Pfactor.halves` above it. The longest proof that the worker closed for `perfect-numbers` has 327 lines.

The likeliest to stay open are `Pfactor.rho_cole`, which carries the numbers of thirteen rounds through the rules, `Pfactor.run_parked`, which has to write every state of a run down, and `Pfactor.steps`, which needs the right measure. Its docstring names the measure. One reviewer proved these three, `Pfactor.search_one` and `Pfactor.factorize` from the skeleton alone.

The calculations stand at the end, from `Pfactor.primes_long` on. `Pfactor.cole_rounds` and `Pfactor.cole_last_round` are closed by `decide +kernel` alone, without an option. The others are not:

- **`Pfactor.primes_long` and `Pfactor.cole`** need Mathlib's tactic `primality`, which takes a primitive root and the prime factors for each prime in turn. Both docstrings have the complete list, in the order that the tactic wants.
- **`Pfactor.test_alone`** has powers with exponents above 500 million, which the kernel does not calculate as they stand. `Pfactor.pow_bits`, just above it, turns each into a short calculation on the binary digits of the exponent.

The pinned Mathlib has given new names to some lemmas that proofs often use, and the old names give a warning, which fails the build: `if_true`, `if_false`, `if_pos`, `if_neg`, `ite_cond_eq_true` and `ite_cond_eq_false`. The head of the skeleton lists the new ones, so the engine sees them.

Lean takes 14 seconds for the draft on `claude`, and 10 without this last part. The worker checks the whole file in each attempt, in three stages with one limit of 300 seconds: build, replay and syntax. With every proof in place and the worker's own code and sandbox, one check of the last theorem took 81 seconds.

Complete proofs exist already, written by Claude (Opus 5.6) to be sure that the statements are true: [draft.lean.txt](2027-01-01-pfactor/draft.lean.txt) (sha256 `81a5804cbd71df19daaa4e0c4cec4da59e57313d2e680ce31bee32756f138d50`). The worker is not sent them.

`docs/superpowers/specs/2027-01-01-pfactor/` keeps every run in the layout that `scripts/verify_prove_journal.py` reads, with that script's output.

`Pfactor.small_factor` is also in `prime`, as `PrimeList.small_factor`, and in another form in `twin-primes`. Each project stands alone.

### 8. Two pull requests, then the audit

1. **PR1:** the proofs, the challenge, the README, the workflow. The operator's review of the challenge is the sign-off.
2. **PR2:** the audit family `audits/pfactor/` with the text of its page in `site.json`, which the operator signs off too. Then runs on `claude` and workstation, their records, and the page.

## Verification

Done already, with the `math` repo at its commit `cdca9c34`:

- [check.py.txt](2027-01-01-pfactor/check.py.txt) builds the functions of section 2 from the conditions of the headlines and compares them with the real programs. It takes the path of a `math` checkout, reads `pfactor.py` with `git show`, and builds the real Rust program, unchanged, in a temporary directory. It needs `cargo` with the crates in its local store, and a Python that has gmpy2: `/home/bruce/git-repos/personal/math/.venv/bin/python3` on `claude`. The Python program runs with a small stand-in for gmpy2, whose test is the one of `Pfactor.primes_pass`. It took 47 seconds inside `agent-box`, and [check-output.txt](2027-01-01-pfactor/check-output.txt) is its output, with `failures: 0`. It asks for the exact number of cases of each of its 77 kinds. With a Python that lacks gmpy2 it fails on purpose, because it would then measure less.
  - **Trial division.** The Python function agrees with the rules, and so does the Rust order, for 3,157 numbers, and the conclusion of `Pfactor.trial` holds, primes and exponents included.
  - **The whole answer.** 816 runs of the Python function `factorize`, in which the script decides what is split and what is parked: finished and unfinished answers, perfect powers, and parked parts that are settled later. The conclusion of `Pfactor.factorize` holds in each. In two more runs a test that accepts a composite number leads to the second kind of printed number, once beside small primes, whose exponents are exact.
  - **The test.** All 2,255 primes from 19 to 20,000 pass, and no odd composite number below 20,000 does. The test of `Pfactor.primes_pass` gives the same answer as the real gmpy2 for 17,457 numbers. GMP's function that Rust calls, `is_probably_prime(24)`, and the Rust function `classify`, both called in the real crate, agree with it on 2,466 numbers from 100,003² on: 863 primes, 63 composite numbers that pass with base 2, 40 that pass the Lucas half, and 1,500 random odd numbers up to 10^24.
  - **Rho.** The Python function agrees for 7,494 pairs of `m` and `c` and for four large numbers, 1,449 walks back among them. For Cole's number it makes 13,786 steps.
  - **Facts.** The three numbers and the list for 1,499 numbers.
  - **Rust.** 2,710 output lines are the same as in Python.
  - **Wrong programs.** Nine wrong variants are caught: a list without 3, `n - 1` in place of `n + 1` in the Lucas test, which refuses all 2,255 primes, another kept number in rho, divisions that are not counted, a prime that is not divided out of the other parts, a test that refuses a prime, no settling, a wrong exponent of a small prime beside a composite number, and an exponent in place of the exponent plus 1, which counts the divisors wrongly for all 398 numbers from 2 to 399.
- In a scratch clone, the draft as the library and the seven statements as the challenge pass `make fidelity`, `make build` and `make check-proofs`: 283 declarations, no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. `scripts/check_project_readmes.py` passes there too. `inputs.sh.txt` finds 25 imports, all modules under Mathlib by name, and the seven entries of the challenge equal to the skeleton. `conditions.lean.txt` compiles there and reports 46 theorems with conditions, each matched, and 20 without. With one number in one condition changed it stops with an error.
- Four kernels read the compiled draft on `claude`. Lean's own takes it in `make check-proofs`. lean4lean (revision `23fd0341`), which the audit's check C10 uses, replayed the whole library in 17 seconds (283 declarations). On an export of all 66 theorems and everything under them, nanoda took 10 seconds and con-ron 18. All accept. The audit's limit is 3,600 seconds for a module.

Found in `math`, both on the reference page of `pfactor`, `REFERENCE.md`, and confirmed by the session that works on that repo:

- **"The output labels it `bpsw` rather than proven."** It does not. Without `--trace` nothing is said, and 2^127 − 1 gets "(prime)". With `--trace` the words "Baillie–PSW" stand only beside a number that was never split. For 761,838,257,287, which only passed the test, the line is "found by Pollard rho (c = 1)".
- **The printed primes of an unfinished answer are called "proven primes".** From 100,003² on they are not. The project's README says it rightly: "very strong evidence and not a proof".

Both sentences still stand on `master` of `math` at `aee201a1`. `math#411`, which is the commit `cdca9c34`, corrected such sentences on the pages of other projects and did not change `REFERENCE.md` of `pfactor`. Of this project it changed only `pfactor-rs/install_deps.sh`, and the code is the same as at `27163c3e`, where it was read.

Neither program gave a wrong result.

Still to do:

- the same gates and `make test` on PR1, and the audit on two processor models. An agent runs `make fidelity` outside `agent-box`, with the guard's stated reason, because its `bwrap` cannot run inside another one;
- the shell script `inputs.sh.txt`. It is written and used above, and comes with PR1, because a script does not go straight to master.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `Pfactor` with `srcDir = "pfactor"` and `globs = ["Pfactor.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `PfactorChallenge` with `srcDir = "pfactor/challenge"`, not in `defaultTargets`.
- **R2.** `[PR1]` `pfactor/challenge/PfactorChallenge.lean` declares exactly the seven theorems `Pfactor.trial`, `Pfactor.factorize`, `Pfactor.primes_pass`, `Pfactor.composite_right`, `Pfactor.rho`, `Pfactor.facts` and `Pfactor.cole` with the statements and the docstrings that they have in `docs/superpowers/specs/2027-01-01-pfactor/skeleton.lean.txt`, and `pfactor/comparator.json` lists those seven in `theorem_names`.
- **R3.** `[PR1]` `pfactor/forbidden.json` is `{"forbidden": {}}`.
- **R4.** `[PR1]` The library `Pfactor` proves the seven theorems `Pfactor.trial`, `Pfactor.factorize`, `Pfactor.primes_pass`, `Pfactor.composite_right`, `Pfactor.rho`, `Pfactor.facts` and `Pfactor.cole`, with the statements copied verbatim from the challenge.
- **R5.** `[PR1]` The library `Pfactor` proves the ten counterexamples `Pfactor.trial_zero`, `Pfactor.trial_needs_all`, `Pfactor.zero_hangs`, `Pfactor.small_part_sharp`, `Pfactor.factorize_needs`, `Pfactor.power_needs`, `Pfactor.small_primes_differ`, `Pfactor.test_alone`, `Pfactor.rho_needs` and `Pfactor.facts_needs` with the statements they have in `docs/superpowers/specs/2027-01-01-pfactor/skeleton.lean.txt`.
- **R6.** `[PR1]` The library `Pfactor` proves the twelve theorems `Pfactor.loops_exist`, `Pfactor.trial_exists`, `Pfactor.trial_360`, `Pfactor.trial_cole`, `Pfactor.run_cole`, `Pfactor.run_parked`, `Pfactor.lucas_exists`, `Pfactor.rho_exists`, `Pfactor.cole_rounds`, `Pfactor.cole_last_round`, `Pfactor.rho_cole` and `Pfactor.facts_360`, which show that functions and runs with the conditions of the other theorems exist, with the statements they have in `docs/superpowers/specs/2027-01-01-pfactor/skeleton.lean.txt`.
- **R7.** `[PR1]` The library `Pfactor` proves the thirty-seven theorems `Pfactor.divide_out`, `Pfactor.small_factor`, `Pfactor.trial_step`, `Pfactor.trial_join`, `Pfactor.trial_from`, `Pfactor.next_prime`, `Pfactor.last_prime`, `Pfactor.small_part`, `Pfactor.trial_rust`, `Pfactor.take`, `Pfactor.first_loop`, `Pfactor.steps`, `Pfactor.settle_divide`, `Pfactor.settle_last`, `Pfactor.exponent`, `Pfactor.small_exact`, `Pfactor.power_found`, `Pfactor.minus_one`, `Pfactor.strong_two`, `Pfactor.search_three`, `Pfactor.search_one`, `Pfactor.search`, `Pfactor.lucas_formulas`, `Pfactor.symbol_minus_one`, `Pfactor.root_turns`, `Pfactor.halves`, `Pfactor.two_roots`, `Pfactor.strong_lucas`, `Pfactor.gathered`, `Pfactor.rounds`, `Pfactor.rho_walk`, `Pfactor.rho_collect`, `Pfactor.rho_meets`, `Pfactor.rho_ends`, `Pfactor.divisors_step`, `Pfactor.primes_long` and `Pfactor.pow_bits` with the statements they have in `docs/superpowers/specs/2027-01-01-pfactor/skeleton.lean.txt`.
- **R8.** `[PR1]` `pfactor/README.md` follows the project README standard, links the `math` repo's `pfactor` project, says before its first section that "prime" is proved only below 100,003² and that from there on a printed number has passed the strong Baillie-PSW test and has no prime divisor up to 100,000, reports that computer searches by others, all with Feitsma's list, found no exception below 2^64, and that no theorem uses it, reports Pomerance's argument of 1984 that exceptions should exist, names the authors of the test (Baillie, Pomerance, Selfridge, Wagstaff) and of rho (Pollard, Brent) with references, gives the result of the search for earlier formal proofs, `PseudoPrimeLean` and `PrimeFactorLean` among them, and does not say that this is the first proof, says that the three numbers of `--facts` and the list of divisors are right only if the printed numbers from 100,003² on are prime, and that the list is printed only with at most 1000 members and for a finished answer, says that these are not covered: that the programs' code carries out the steps, that gmpy2 and GMP work out the test as the theorem writes it, elliptic curves, how fast a divisor is found, rho's budget of 2^20 steps, whether an answer is complete, the sieve up to 100,000, the integer root, the lines of `--gcd` and `--lcm`, the tree, the trace, the text of the output, the worker processes, the 32 bits of an exponent in Rust, running time and memory, says that Mathlib has none of the seven headlines, and has a table that names for each headline the engine whose body it is, and its helper statements.
- **R9.** `[PR1]` `pfactor/CLAUDE.md` says that a proof body gets into the project only through `worker_client.py prove pfactor <theorem> --engine opus --apply`, and that "prime" is proved only below 100,003².
- **R10.** `[PR1]` The root README's `## Proofs` table lists `pfactor`, `.github/workflows/pfactor.yml` is the output of `scripts/render_project_files.py --write`, and the number of projects that `tests/test_check_project_readmes.py` expects for this repo is one higher than before PR1.
- **R11.** `[PR1]` `docs/superpowers/specs/2027-01-01-pfactor/` holds for every `prove` run on `pfactor` the files `<theorem>-<n>.json`, `<theorem>-<n>.stderr` and `<theorem>-<n>.module.lean.txt` and a line in `runs.txt`, the runner as `run.sh.txt`, an `INDEX.txt`, and the output of `scripts/verify_prove_journal.py`, which exits 0. A command in the same directory shows that the library is `skeleton.lean.txt` with the logged proofs put in, and with nothing else but named helper statements.
- **R12.** `[PR1]` `docs/superpowers/specs/2027-01-01-pfactor/conditions.lean.txt` has for every theorem of `Pfactor` with conditions a theorem `met_<name>`, which denies the same conditions with the conclusion `False`, and `lake env lean` accepts the file against the library of the PR1 head and reports 46 theorems with conditions, each matched, and 20 without. Its `applied_composite` joins `Pfactor.factorize` and `Pfactor.composite_right` on a number that the written-out test refuses. The count grows by the named helper statements if there are any.
- **R13.** `[PR1]` `pfactor/Pfactor/Basic.lean` and `pfactor/challenge/PfactorChallenge.lean` import modules under `Mathlib.` only and by name, never `Mathlib`, `Mathlib.Tactic` or anything of `Archive`, and `bash docs/superpowers/specs/2027-01-01-pfactor/inputs.sh.txt`, a script that PR1 adds, shows it and that the challenge's seven entries equal those of `skeleton.lean.txt`.
- **R14.** `[PR1]` `docs/superpowers/specs/2027-01-01-pfactor/` holds `check.py.txt`, which reads the programs at commit `cdca9c34` of the `math` repo, and `check-output.txt`, the output of `python3 check.py.txt <math checkout>`, run with a Python that has gmpy2 (on `claude`, `/home/bruce/git-repos/personal/math/.venv/bin/python3`), which ends with `failures: 0`. Without gmpy2 the script fails on purpose.
- **R15.** `[PR1]` The table in `docs/superpowers/plans/2026-12-31-better-proofs-roadmap.md` has a row for `pfactor`.
- **R16.** `[PR2]` `audits/pfactor/` holds the audit inputs of the family `pfactor` and its `site.json`, which says in its opening lines that "prime" is proved only below 100,003² and that from there on a printed number has passed the strong Baillie-PSW test and has no prime divisor up to 100,000, says who wrote the proofs, says that the three numbers of `--facts` and the list of divisors are right only if the printed numbers from 100,003² on are prime, and says that it is read and tested, not proved, that the programs' code carries out the steps and that gmpy2 and GMP work out the test. The root README's `## Audits` table lists the family.
- **V1.** `make test` passes on the PR1 head.
- **V2.** The audit of `pfactor` passes on `claude` and on workstation, and its page is on the audit site.
- **N1.** No theorem, README, page or docstring claims that the programs' code is proved, that a number from 100,003² on is prime because it passed the test, that the three numbers of `--facts` are right for such a number in any case, that the search up to 2^64 was checked here, that this is the first formal proof of anything, that a divisor is found, or anything about running time and memory.
- **N2.** No new axiom, and no change to a gate, to the worker, to `scripts/verify_prove_journal.py` or to the pinned Mathlib.

## Multi-Lens Review

Reviewed at commit: `70006af59c594ff60faee49e6b2593f8474a9ed5` (67 statements)

### Goal-Fit

Finding: no theorem is false, and no conditions contradict each other. (1) The second question of the Problem, whether a composite part is really composite, was answered by no theorem: `T` in `Pfactor.factorize` and the test in `Pfactor.primes_pass` were never joined. (2) "Without a budget the search always ends" was said by no theorem, because `hs` in `Pfactor.rho` assumes the hit. (3) The docstring of `Pfactor.facts` spoke of the list under each answer, but both programs leave it out above 1000 divisors and for unfinished answers; and `--facts` prints its numbers also for an answer with a part that only passed the test. (4) The exponents of the primes up to 100,000 are exact for any `T`, and the spec did not say it. (5) `Pfactor.walk_8051`, `Pfactor.walk_1517`, `Pfactor.printed_numbers` and `Pfactor.fermat_examples` only repeat examples of the pages.
Assumption: that GMP's `is_probably_prime(24)` computes the test in `Pfactor.primes_pass`.
Changes: (1) `Pfactor.composite_right` is a new headline; (2) `Pfactor.rho_ends` is new, and the docstring of `Pfactor.rho` and section 3 name it; (3) the docstring, section 4, R8, R16 and N1 say it; (4) it is a part of `Pfactor.factorize`, with `Pfactor.small_exact` as the step to it; (5) all four are deleted, and `Pfactor.primes_short` with them, which nothing else used. For the assumption, `check.py.txt` compares the two on 2,466 numbers from 100,003² on, in the real crate. That is a test and no proof.
Disposition: Addressed (operator, 2027-01-02: "And approved", approving the spec as revised)
### Ergonomics

Finding: from the skeleton alone the reviewer proved `Pfactor.rho_cole`, `Pfactor.run_parked`, `Pfactor.steps`, `Pfactor.search_one` and `Pfactor.factorize`. (1) As (2) of Goal-Fit. (2) `decide +kernel` as the whole body fails for `Pfactor.primes_short`, `Pfactor.primes_long`, `Pfactor.fermat_examples` and `Pfactor.test_alone`, but section 7 said that it closes the calculations. (3) The docstring of `Pfactor.primes_long` gave factors without roots, and not for every prime that is needed. (4) Section 2 did not say that `Q`, `U` and `V` can be negative, `U` and `D` each named two things, and the Jacobi symbol was not explained. (5) Deprecated names cost tries.
Assumption: that the worker closes `Pfactor.primes_long` from its docstring.
Changes: (1) as above; (2) section 7 says which theorem needs what, and `Pfactor.pow_bits` is a new step for `Pfactor.test_alone`; (3) the docstrings of `Pfactor.primes_long` and `Pfactor.cole` have the root and the factors for every prime, in the order that the tactic wants; (4) section 2 and the docstring of `Pfactor.primes_pass` explain them, the loop of trial division is now `P`, and the unfactored parts are `Z`; (5) the head of the skeleton, section 7 and the project's CLAUDE.md list the names.
Disposition: Addressed (operator, 2027-01-02: "And approved", approving the spec as revised)
### Risk

Finding: no headline is false. (1) As (1) of Goal-Fit. (2) As (3) of Goal-Fit. (3) The condition in `Pfactor.factorize` that recorded numbers are at most 100,000 had no counterexample. (4) `check.py.txt` could pass without measuring: without gmpy2 it skipped that comparison, and it asked for no number of cases. Two of its wrong variants showed nothing: one was true for 1,296 primes with the right exponent too, and one compared two fixed numbers. The check of `Pfactor.trial` did not test primes and exponents. (5) "All numbers of both programs have unlimited size" was false, because Rust keeps an exponent in 32 bits.
Assumption: that both libraries pass every prime from 100,003² on.
Changes: (1) and (2) as above; (3) `Pfactor.factorize_needs` has a fifth start, 100,003 recorded with the rest 100,003, and section 5 a row for it; (4) the script asks for the exact number of cases of every kind and fails without gmpy2, both variants are repaired, and the conclusion of `Pfactor.trial` is checked in full; (5) section 4 and the README say it, and the docstrings say "the step" where only the rules are meant. For the assumption, both libraries pass all 863 primes of that size that the script tries. That is a test and no proof.
Disposition: Addressed (operator, 2027-01-02: "And approved", approving the spec as revised)

`conditions.lean.txt` is new and replaces `nonempty.lean.txt`: as in `twin-primes`, Lean itself now compares the conditions of each case with those of its theorem.

### Adversarial Spec Review (comparison/judge designs only)

N/A: the spec has no comparison, evaluator or ambiguous acceptance criteria.

## External Review

### Round 1 (reviewed at `f2edb1214f7238f4d0810e6f122d294af720480b`)

Report: [round1.md](2027-01-01-pfactor-design.external-review/round1.md)

#### Author response

| finding | disposition | evidence | reviewer verdict | operator (Step 9) |
| ------- | ----------- | -------- | ---------------- | ----------------- |
| F1.1 | Fixed | the Problem section has the reviewer's text: Mathlib has no Baillie-PSW test, no strong Lucas test and no rho, but another test named after Lucas, the Lucas-Lehmer test and Fermat pseudoprimes; the project README says the same | unjudged | accepted (2027-01-02: "And approved", approving the spec as revised) |
| F1.2 | Fixed | the better form: `Pfactor.trial` also concludes that every recorded number is below `100003 ^ 2`, and `Pfactor.factorize` asks for it and concludes "below `100003 ^ 2` and prime, or at least `100003 ^ 2`, passed `T` and without a prime divisor up to 100,000"; `Pfactor.trial_from`, `Pfactor.take`, `Pfactor.first_loop` and `Pfactor.settle_last` follow, `Pfactor.factorize_needs` has a sixth start for the new condition, and section 5 a row | unjudged | accepted (2027-01-02: "And approved", approving the spec as revised) |
| F1.3 | Fixed | the Problem section names the authors of the test and of rho, Pomerance's argument, and the earlier formal proofs with the questions, the date and the commits; two of them prove parts of this in other forms; R8 and N1 ask the README for it | unjudged | accepted (2027-01-02: "And approved", approving the spec as revised) |
| F1.4 | Fixed | `applied_composite` in `conditions.lean.txt` is the reviewer's theorem; section 5 and R12 name it | unjudged | accepted (2027-01-02: "And approved", approving the spec as revised) |
| F1.5 | Fixed | the docstring of `Pfactor.take` opens with "One accepted part taken off" | unjudged | accepted (2027-01-02: "And approved", approving the spec as revised) |
| F1.6 | Fixed | `holds` checks the exponents of the numbers up to 100,000, and a run with small primes beside a wrongly accepted number is new, with a wrong exponent as a wrong variant; the review section says "the conclusion of `Pfactor.trial`" | unjudged | accepted (2027-01-02: "And approved", approving the spec as revised) |
| F1.7 | Fixed | the page says "verified (13 June 2009)" for the limit 10^17, and for 2^64 that Gilchrist's "analysis (24 October 2009)" of an extension of Feitsma's list "found no" such number, that Greathouse verified it separately on 11 July 2011, and that he used the same list, so that no completely independent check has been made. The Problem section now says this. The page itself no longer opens (error 404 on 1 January 2027), and the Internet Archive refused the copy, so these words come from two excerpts of a search index; the article of Baillie, Fiori and Wagstaff, which was read, confirms the limit | unjudged | accepted (2027-01-02: "And approved", approving the spec as revised) |

Stopped: reviewer recommended stopping in round 1
