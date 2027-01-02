# clique: the search for the largest clique, and why Keller's guess is false from dimension 8 on

- **Date:** 2027-01-01
- **Status:** Draft
- **Requested by:** the operator, 2027-01-01: "Yes", to the question "Do you approve both designs, `clique` with Keller's conjecture as part of it, and `pfactor`, so that I can write their specs?"

**Two kinds of theorem stand in this spec, and they must not be mixed up.**

1. **About the program** (`MaxClique.search_ends`, `MaxClique.proven_optimal`, `MaxClique.threads`): the method of the Rust program `clique` finds a largest clique of every graph, with one thread and with many.
2. **About cubes** (`MaxClique.keller_small`, `MaxClique.keller_from_eight`, `MaxClique.keller_false`): in every dimension from 8 on, cubes of one size can fill the space without two that share a whole face. So Keller's guess of 1930 is false there. This is the story that the program's README tells. **The program never works in dimension 7 or 8**, holds no set of 256 dice, and has no part in these proofs.

**What is taken from the code, for the first kind:** that the program does what the conditions of the three theorems say. This was read in the source and tested against the compiled program. It is not proved. The same holds for its rows of 64-bit words, which are lists here, and for its threads, which are a description of a finished run.

## Problem

The `math` repo's `clique` project is a program in Rust. It takes a graph with up to 4096 vertices and finds the largest group in which every two are joined, a clique. It grows groups one vertex at a time. It paints the candidates so that two joined ones never get the same colour. A clique then has no more members than there are colours, and much of the work can be left out. Its `REFERENCE.md` gives the reasons on paper as the rules M1 to M9, and says: "There is no machine-checkable certificate of optimality".

Its README leads to this program through a question of Ott-Heinrich Keller. In 1930 he guessed that cubes of one size that fill a space always have two that share a whole face. Corrádi and Szabó turned the question into one about cliques in 1990. The README asks the reader to take that step "on their word".

This project proves both: that the search is right, and the step from cliques to cubes, with the result that it gives in every dimension from 8 on.

**The mathematics about cubes is known.** Keller, 1930: the guess. Corrádi and Szabó, 1990: the step to graphs. Lagarias and Shor, 1992: the guess is false in every dimension from 10 on. Mackey, 2002: it is false in dimension 8, and so in every dimension from 8 on. Brakensiek, Heule, Mackey and Narváez, 2020: in dimension 7 it is true. Up to dimension 6 Perron had proved it in 1940. Nothing here is a new result of mathematics.

**Earlier formal proofs**, searched on 1 January 2027: on the web with two questions ("Keller's conjecture Lean formal proof github Keller graph cube tiling formalization" and one with the name Joshua Clune); on GitHub among repositories in Lean with "keller"; in GitHub's index of Lean files with `KellerGraph`, `KellerConjecture`, `Keller_conjecture`, "faceshare", "facesharing" and "cube tiling"; and in the pinned Mathlib with its Archive and Counterexamples. No code was copied.

| Repository | Commit | What it has | Its limits |
| ---------- | ------ | ----------- | ---------- |
| `JOSHCLUNE/Keller_reduction`, with the paper "A Formalized Reduction of Keller's Conjecture" (Certified Programs and Proofs, 2023) | `dc392b3da352fc1ffcfbecb1d4717d05f5faed4a` | Lean 3: the step between cubes and dice in both directions, and the theorem that the guess is false in dimension 8 | Dimension 8 only. No licence found. Lean 3 is no longer developed. Its proofs were not run here |
| `FormalSAT/trestle`, folder `Experiments/Keller` | `21e589d76f411d9ee3a70926c860e5c67285db7c` | Lean 4.21: if there are no such dice, the guess holds; no such dice in dimensions up to 5 | Dimension 5 trusts compiled code (`Lean.ofReduceBool`), and so does dimension 8 (`native_decide`). Dimensions 6 and 7 and "all from 8 on" end in `sorry`, and that the 256 dice give a filling is unfinished. Licence Apache-2.0 |
| `sneed-and-feed/lean-theorems-3` | `85dbbf28ba211d4aee2de08e82092a65d018f71d` | Lean 4: from `2^d` dice to cubes without a shared face, with the dice as a condition | The dice are not given. Its "tiling" asks that the cubes do not overlap and repeat, not that they cover the space. Licence CC0-1.0 |
| `google-deepmind/formal-papers`, `PaperLib/Geometry/HypercubeTiling` | `8391c739c56881e15eedc60678b787bd7d558f9f` | Lean 4: general notions of cubes and fillings | The file `Basic.lean` does not name Keller |

So this project says one thing about novelty and no more: **we found no proof that uses Lean's kernel alone for the real statement in every dimension from 8 on**, with this search and this date. It never says "first".

Checked against the pinned Mathlib: it has cliques (`SimpleGraph.IsClique`, `SimpleGraph.IsNClique`) and the limit by colours (`SimpleGraph.IsClique.card_le_of_coloring`), and no Keller graph, no filling by cubes and no search for a clique. None of the six headlines is there. So nothing is banned, and the challenge has no converse.

## Design

### 1. The project

A project `max-clique`, library `MaxClique`, laid out like `descartes`. All imports are named modules, settled before the first prove run. `max-clique/forbidden.json` is `{"forbidden": {}}`.

`scripts/check_project_readmes.py` wants a directory and its library to have the same name. `clique` would give a library `Clique`, which says too little beside Mathlib's `IsClique`; `KellerGraph` would name the story and not the program. The files of this spec keep the name `2027-01-01-clique`.

### 2. How the program is written

The source was read at the commit `aee201a1` of the `math` repo; the last commit that changes `clique/` there is `cdca9c34`, and it changes only `install_deps.sh`. The functions are in `clique/clique-rs/src/`.

- **The graph.** `G` is the graph as read, on the vertices below `n`. The program gives the vertices new numbers (`Relabelled::new`). `m u` is the old number of the vertex with the new number `u`, and `H` is the graph in the new numbers. The theorems hold for every renumbering. The program's takes a vertex of least degree each time; that is for speed, and no theorem speaks of it.
- **The rows of bits** are ascending lists of vertices. "Take the lowest bit" is "take the head of the list", and an AND with a row is a `filter`.
- **The first clique**, `Z` (`greedy_seed`): take the lowest candidate, keep those joined to it, repeat.
- **The colouring**, `K 0` (`colour`), with one class `Q`: take the lowest candidate, drop those joined to it, repeat; that is one colour. Go on with the candidates that are left and the next colour. The result is the list of pairs (vertex, colour).
- **The loop**, `S` (`run_coloured`): one turn of its `while`. The state is the stack of frames with the top first, the path, and the best set. A frame has the pairs not yet tried and the candidates not yet tried. The five rules `hS₀` to `hS₄` are: nothing to do; the frame has no pairs left; the last pair is refused (`admits`); it is taken and no candidate is left, so the path is offered (`offer`); it is taken and a new frame is coloured.
- **The threads** (`first_level`, `second_level`, `run_serial`): `D R C` says that the path `R` with the candidates `C` came up. `O` lists the offers in the order in which the lock lets them in, and `M j` is the best set after `j` of them. Each branch was refused against the best set of some moment, or offered, or came up itself. This says nothing about which thread does what, so it covers every order.
- **The dice.** A die with `n` spots is a function from `Fin n` to the numbers 0 to 3 modulo 4, `ZMod 4`. Opposite colours differ by 2. Two dice go together when they have opposite colours on some spot and differ on two spots. This is the rule of the README and of the test graph `keller3` in `search.rs`; `MaxClique.dice_numbers` proves that the test there says the same.
- **The cubes.** `T` is a set of points, the lowest corners. The cube of `t` is half-open: it has the points `x` with `t i ≤ x i < t i + 1` for every `i`. Half-open cubes make "every point in exactly one cube" say at once that there are no gaps and no overlaps. Two cubes share a whole face when their corners differ by 1 in one place and agree in all others.

### 3. The headline theorems

Six. The docstrings are part of the statement that the operator signs off.

```lean
/-- The search with one thread, run to its end, finds a largest clique. For every graph `G` on the
vertices below `n` and every renumbering `m` of them, the loop that starts with the coloured root and
the first clique has an empty stack after at most `3 ^ n` turns. The best set, in the old numbers, is
then a clique of the graph, and no clique is larger. That the Rust program does what these conditions
say was read in its code and tested; it is not proved. -/
theorem MaxClique.search_ends (n : ℕ) (G H : SimpleGraph ℕ) [DecidableRel H.Adj] (m : ℕ → ℕ)
    (Z Q : List ℕ → List ℕ) (K : ℕ → List ℕ → List (ℕ × ℕ))
    (S : List (List (ℕ × ℕ) × List ℕ) × List ℕ × List ℕ →
      List (List (ℕ × ℕ) × List ℕ) × List ℕ × List ℕ)
    (hm : ∀ u < n, m u < n) (hm' : ∀ u < n, ∀ v < n, m u = m v → u = v)
    (hH : ∀ u < n, ∀ v < n, (H.Adj u v ↔ G.Adj (m u) (m v)))
    (hZ₀ : Z [] = []) (hZ : ∀ v q, Z (v :: q) = v :: Z (q.filter fun u => H.Adj v u))
    (hQ₀ : Q [] = []) (hQ : ∀ v q, Q (v :: q) = v :: Q (q.filter fun u => ¬H.Adj v u))
    (hK₀ : ∀ c, K c [] = [])
    (hK : ∀ c C, C ≠ [] →
      K c C = (Q C).map (fun v => (v, c + 1)) ++ K (c + 1) (C.filter fun u => !(Q C).contains u))
    (hS₀ : ∀ p b, S ([], p, b) = ([], p, b))
    (hS₁ : ∀ C F p b, S (([], C) :: F, p, b) = (F, p, b))
    (hS₂ : ∀ L v c C F p b, F.length + c ≤ b.length →
      S ((L ++ [(v, c)], C) :: F, p, b) = (F, p, b))
    (hS₃ : ∀ L v c C F p b, b.length < F.length + c → (C.filter fun u => H.Adj v u) = [] →
      S ((L ++ [(v, c)], C) :: F, p, b) =
        ((L, C.filter fun u => u ≠ v) :: F, p.take F.length ++ [v],
          if b.length < (p.take F.length ++ [v]).length then p.take F.length ++ [v] else b))
    (hS₄ : ∀ L v c C F p b, b.length < F.length + c → (C.filter fun u => H.Adj v u) ≠ [] →
      S ((L ++ [(v, c)], C) :: F, p, b) =
        ((K 0 (C.filter fun u => H.Adj v u), C.filter fun u => H.Adj v u) ::
          (L, C.filter fun u => u ≠ v) :: F, p.take F.length ++ [v], b)) :
    ∃ t ≤ 3 ^ n, ∃ p b, S^[t] ([(K 0 (List.range n), List.range n)], [], Z (List.range n)) =
        ([], p, b) ∧
      G.IsNClique b.length (b.map m).toFinset ∧ (∀ v ∈ b.map m, v < n) ∧
      ∀ s : Finset ℕ, G.IsClique s → (∀ v ∈ s, v < n) → s.card ≤ b.length := by
  sorry

/-- What the program with one thread may print after any number `t` of turns, so also when the time is
over. The best set is a clique. No clique is larger than the number of colours at the root, the figure
behind `at most`. And when the stack is empty or the best size is that number, which is when the program
says `proven optimal`, no clique is larger than the best set. That the Rust program does what these
conditions say was read in its code and tested; it is not proved. -/
theorem MaxClique.proven_optimal (n : ℕ) (G H : SimpleGraph ℕ) [DecidableRel H.Adj] (m : ℕ → ℕ)
    (Z Q : List ℕ → List ℕ) (K : ℕ → List ℕ → List (ℕ × ℕ))
    (S : List (List (ℕ × ℕ) × List ℕ) × List ℕ × List ℕ →
      List (List (ℕ × ℕ) × List ℕ) × List ℕ × List ℕ)
    (hm : ∀ u < n, m u < n) (hm' : ∀ u < n, ∀ v < n, m u = m v → u = v)
    (hH : ∀ u < n, ∀ v < n, (H.Adj u v ↔ G.Adj (m u) (m v)))
    (hZ₀ : Z [] = []) (hZ : ∀ v q, Z (v :: q) = v :: Z (q.filter fun u => H.Adj v u))
    (hQ₀ : Q [] = []) (hQ : ∀ v q, Q (v :: q) = v :: Q (q.filter fun u => ¬H.Adj v u))
    (hK₀ : ∀ c, K c [] = [])
    (hK : ∀ c C, C ≠ [] →
      K c C = (Q C).map (fun v => (v, c + 1)) ++ K (c + 1) (C.filter fun u => !(Q C).contains u))
    (hS₀ : ∀ p b, S ([], p, b) = ([], p, b))
    (hS₁ : ∀ C F p b, S (([], C) :: F, p, b) = (F, p, b))
    (hS₂ : ∀ L v c C F p b, F.length + c ≤ b.length →
      S ((L ++ [(v, c)], C) :: F, p, b) = (F, p, b))
    (hS₃ : ∀ L v c C F p b, b.length < F.length + c → (C.filter fun u => H.Adj v u) = [] →
      S ((L ++ [(v, c)], C) :: F, p, b) =
        ((L, C.filter fun u => u ≠ v) :: F, p.take F.length ++ [v],
          if b.length < (p.take F.length ++ [v]).length then p.take F.length ++ [v] else b))
    (hS₄ : ∀ L v c C F p b, b.length < F.length + c → (C.filter fun u => H.Adj v u) ≠ [] →
      S ((L ++ [(v, c)], C) :: F, p, b) =
        ((K 0 (C.filter fun u => H.Adj v u), C.filter fun u => H.Adj v u) ::
          (L, C.filter fun u => u ≠ v) :: F, p.take F.length ++ [v], b))
    (t : ℕ) (F : List (List (ℕ × ℕ) × List ℕ)) (p b : List ℕ)
    (ht : S^[t] ([(K 0 (List.range n), List.range n)], [], Z (List.range n)) = (F, p, b)) :
    (G.IsNClique b.length (b.map m).toFinset ∧ ∀ v ∈ b.map m, v < n) ∧
      (∀ s : Finset ℕ, G.IsClique s → (∀ v ∈ s, v < n) →
        s.card ≤ ((K 0 (List.range n)).getLast?.map Prod.snd).getD 0) ∧
      (F = [] ∨ b.length = ((K 0 (List.range n)).getLast?.map Prod.snd).getD 0 →
        ∀ s : Finset ℕ, G.IsClique s → (∀ v ∈ s, v < n) → s.card ≤ b.length) := by
  sorry

/-- The search with any number of threads, in any order of the work, when it has ended. `D R C` says
that the path `R` with the candidates `C` came up, `O` lists the offers in the order in which they are
taken under the lock, and `M j` is the best set after `j` of them. Suppose that the root came up, that
only branches of the search came up, and that each branch was refused by the colour test against the
best set at some moment, or offered because no candidate was left, or came up itself. Then the last best
set, in the old numbers, is a clique of the graph, and no clique is larger. That the Rust program does
what these conditions say was read in its code and tested; it is not proved. -/
theorem MaxClique.threads (n : ℕ) (G H : SimpleGraph ℕ) [DecidableRel H.Adj] (m : ℕ → ℕ)
    (Z Q : List ℕ → List ℕ) (K : ℕ → List ℕ → List (ℕ × ℕ)) (D : List ℕ → List ℕ → Prop)
    (O : List (List ℕ)) (M : ℕ → List ℕ)
    (hm : ∀ u < n, m u < n) (hm' : ∀ u < n, ∀ v < n, m u = m v → u = v)
    (hH : ∀ u < n, ∀ v < n, (H.Adj u v ↔ G.Adj (m u) (m v)))
    (hZ₀ : Z [] = []) (hZ : ∀ v q, Z (v :: q) = v :: Z (q.filter fun u => H.Adj v u))
    (hQ₀ : Q [] = []) (hQ : ∀ v q, Q (v :: q) = v :: Q (q.filter fun u => ¬H.Adj v u))
    (hK₀ : ∀ c, K c [] = [])
    (hK : ∀ c C, C ≠ [] →
      K c C = (Q C).map (fun v => (v, c + 1)) ++ K (c + 1) (C.filter fun u => !(Q C).contains u))
    (hM : ∀ j, M j =
      (O.take j).foldl (fun b x => if b.length < x.length then x else b) (Z (List.range n)))
    (hD₀ : D [] (List.range n))
    (hD : ∀ R C, D R C → (R = [] ∧ C = List.range n) ∨
      ∃ R' C' A v c B, D R' C' ∧ K 0 C' = A ++ (v, c) :: B ∧ R = R' ++ [v] ∧
        C = C'.filter fun u => (A.map Prod.fst).contains u && H.Adj v u)
    (hDb : ∀ R C A v c B, D R C → K 0 C = A ++ (v, c) :: B →
      (∃ j, R.length + c ≤ (M j).length) ∨
      ((C.filter fun u => (A.map Prod.fst).contains u && H.Adj v u) = [] ∧ R ++ [v] ∈ O) ∨
      ((C.filter fun u => (A.map Prod.fst).contains u && H.Adj v u) ≠ [] ∧
        D (R ++ [v]) (C.filter fun u => (A.map Prod.fst).contains u && H.Adj v u)))
    (hO : ∀ x ∈ O, ∃ R C A v c B, D R C ∧ K 0 C = A ++ (v, c) :: B ∧ x = R ++ [v]) :
    G.IsNClique (M O.length).length ((M O.length).map m).toFinset ∧
      (∀ v ∈ (M O.length).map m, v < n) ∧
      ∀ s : Finset ℕ, G.IsClique s → (∀ v ∈ s, v < n) → s.card ≤ (M O.length).length := by
  sorry

/-- The figures of the README for small dimensions. At most 2 dice with two spots all go together, and 2
do. At most 5 with three spots, and 5 do. With four spots 12 do, and there are no 16. So no set of `2 ^
n` four-colour dice refutes the guess in dimensions 2, 3 and 4. That the guess holds there is not proved
by this: it would take dice with more colours. -/
theorem MaxClique.keller_small (K₂ : SimpleGraph (Fin 2 → ZMod 4)) (K₃ : SimpleGraph (Fin 3 → ZMod 4))
    (K₄ : SimpleGraph (Fin 4 → ZMod 4))
    (hK₂ : ∀ u v, K₂.Adj u v ↔ (∃ i, u i = v i + 2) ∧ ∃ i j, i ≠ j ∧ u i ≠ v i ∧ u j ≠ v j)
    (hK₃ : ∀ u v, K₃.Adj u v ↔ (∃ i, u i = v i + 2) ∧ ∃ i j, i ≠ j ∧ u i ≠ v i ∧ u j ≠ v j)
    (hK₄ : ∀ u v, K₄.Adj u v ↔ (∃ i, u i = v i + 2) ∧ ∃ i j, i ≠ j ∧ u i ≠ v i ∧ u j ≠ v j) :
    IsGreatest {k | ∃ s, K₂.IsNClique k s} 2 ∧ IsGreatest {k | ∃ s, K₃.IsNClique k s} 5 ∧
      (∃ s, K₄.IsNClique 12 s) ∧ ∀ s : Finset (Fin 4 → ZMod 4), K₄.IsClique s → s.card < 16 := by
  sorry

/-- In every dimension from 8 on, `2 ^ n` dice with `n` spots all go together, and no more than
that. -/
theorem MaxClique.keller_from_eight (n : ℕ) (hn : 8 ≤ n) (K : SimpleGraph (Fin n → ZMod 4))
    (hK : ∀ u v, K.Adj u v ↔ (∃ i, u i = v i + 2) ∧ ∃ i j, i ≠ j ∧ u i ≠ v i ∧ u j ≠ v j) :
    IsGreatest {k | ∃ s, K.IsNClique k s} (2 ^ n) := by
  sorry

/-- Keller's guess is false in every dimension from 8 on. The set `T` holds the lowest corners `t` of
cubes with side 1; the cube of `t` has the points `x` with `t i ≤ x i < t i + 1` for every `i`. Every
point of the space is in exactly one of these cubes, and no two of them share a whole face: there are no
two corners that differ by 1 in one place and agree in all others. -/
theorem MaxClique.keller_false (n : ℕ) (hn : 8 ≤ n) :
    ∃ T : Set (Fin n → ℝ), (∀ x : Fin n → ℝ, ∃! t, t ∈ T ∧ ∀ i, t i ≤ x i ∧ x i < t i + 1) ∧
      ∀ t ∈ T, ∀ t' ∈ T, ¬∃ i, |t i - t' i| = 1 ∧ ∀ j, j ≠ i → t j = t' j := by
  sorry
```

What would a wrong program do? A program that refuses one branch too many, starts its colours one too low, puts joined vertices into one class, keeps strangers among the candidates, or forgets candidates, does not fit the conditions, and misses a largest clique on some graph: the Verification section counts on how many. The theorems do not notice a program that refuses too little: it is right as well, and slower.

### 4. What they do not say

- **That the program is proved.** The conditions describe its method. That its code carries them out was read and tested.
- **That the program settles anything about Keller.** It takes at most 4096 vertices, which is dimension 6, and there it has no result within a minute. The dice of dimension 8 come from section 5.
- **That the guess is true anywhere but in dimension 1** (`MaxClique.keller_line`). `MaxClique.keller_small` says that no `2^n` dice with *four* colours all go together in dimensions 2, 3 and 4. For the guess itself one must also rule out dice with more colours, and prove the step from cubes to dice. Neither is here.
- **Where the change comes.** Between 4 and 8 this project says nothing. Dimension 7 is known from a proof of 224 gigabytes that is out of reach here.
- **That 12 dice are the most in dimension 4**, as the README has it: here 12 exist and 16 do not.
- **The other two problems of the program**, the largest independent set and the smallest cover, with the rules M1, M2, M8 and M9 and the files `reduce.rs`, `fold.rs` and `problem.rs`.
- **Words, numbers and machines.** That operations on 64-bit words do what the lists do is tested only. Vertices and colours are 16-bit numbers in the program; `MaxClique.colours_rise` shows that there are never more colours than candidates, so with 4096 vertices none is lost. Reading files, the clock, counts of nodes, which of several largest cliques is printed, sorting before printing, and the drawing are not covered.
- **Real threads.** That the lock, the shared flag and the thread pool give a run as `MaxClique.threads` describes it was read in the code. A run stopped by the clock is covered for one thread only (`MaxClique.proven_optimal`).

### 5. Where the 256 dice come from

`MaxClique.first_half` and `MaxClique.second_half` have 128 numbers each. Together they are 256 dice with eight spots. Mackey found the first such set in 2002. This one was found on 1 January 2027 for this project, with a SAT solver:

- solver: CaDiCaL 2.1.2, the binary that comes with Lean v4.34.1 (sha256 `8e92f427cfb72072fc605ec6d5f641443c35921b29c39ab2f027776cd533afce`);
- options: `-q -t 60` (quiet, at most 60 seconds);
- input: 16,512 variables and 69,216 clauses (1,148,517 bytes, sha256 `d2df8fed104332c9314e9d44b80a0fa3e50dbd3a34349e4014080f9ad24515ea`), written by [find-dice.py.txt](2027-01-01-clique/find-dice.py.txt), which says what the variables mean;
- time: about 1 second, 6,993 conflicts;
- output: [find-dice-output.txt](2027-01-01-clique/find-dice-output.txt), the 256 numbers as they stand in the skeleton.

The script asks for a set that one reshuffling of the spots and colours maps to itself. Which reshuffling to ask for came from random tries: twenty processes ran at the same time, and two of them had found one within 45 seconds.

**Nothing rests on the solver.** The kernel checks every two of the 256 dice in `MaxClique.first_half`, `MaxClique.second_half` and `MaxClique.both_halves`: 8,128, 8,128 and 16,384 pairs, 32,640 together.

### 6. Conditions and their counterexamples

| Condition | In | Without it | Theorem |
| --------- | -- | ---------- | ------- |
| `hm`: new numbers stay below `n` | the three about the search | a numbering that leaves the range hides the one joined pair: `H` has cliques of 1 and `G` one of 2 | `MaxClique.renumbering_needed` |
| `hm'`: different vertices have different new numbers | the same three | a numbering that names one vertex twice hides the pair in the same way | `MaxClique.renumbering_needed` |
| `8 ≤ n` | `keller_from_eight` | no 2, 4, 8 or 16 dice in dimensions 1 to 4 | `MaxClique.one_spot`, `MaxClique.keller_small` |
| `8 ≤ n` | `keller_false` | in dimension 1 every filling has two cubes that share a face | `MaxClique.keller_line` |
| `1 ≤ n` in `MaxClique.next_dimension` | a step | from 0 spots to 1: one die, and no two that go together | `MaxClique.one_spot` |
| `2 ^ n` dice in `MaxClique.tiling_of_dice` | a step | one die with one spot leaves the point 1 uncovered | `MaxClique.too_few_dice` |

`hH`, and the rules for `Z`, `Q`, `K`, `S`, `D`, `O` and `M`, say what a run is. `hK`, `hK₂`, `hK₃` and `hK₄` say what the dice are. They are definitions and have no counterexample. That the limit 8 cannot be lowered to 7 is known from the literature and not proved here; for 5 and 6 it is Perron's theorem.

**No theorem is empty.** Three kinds of evidence:

1. `MaxClique.search_possible` states, for every graph `G` and every `n`, that all conditions of `MaxClique.search_ends`, `MaxClique.proven_optimal` and `MaxClique.threads` hold together, word for word. `MaxClique.peel_exists`, `MaxClique.colouring_exists`, `MaxClique.turn_exists`, `MaxClique.methods_exist`, `MaxClique.renumbering_exists` and `MaxClique.threads_possible` are its steps. `MaxClique.keller_graph_exists` gives the graph of the dice for every `n`, and `MaxClique.ring_exists` the ring of `MaxClique.five_in_a_ring`. The functions `T` and `r` of the calculations are given by plain formulas.
2. [not-empty.lean.txt](2027-01-01-clique/not-empty.lean.txt) applies every theorem with such conditions to real objects: for every graph and every `n`, and for the dice with 8, 4, 3 and 2 spots.
3. The same file lets `omega`, `simp_all`, `aesop` and `grind` try to prove `False` from the conditions of each theorem. None of the 65 falls; two traps in the file, with conditions that contradict each other, do.

`MaxClique.boxes_in_rows` shows that the words for "fills the space" and "shares a face" can both be true: the cubes at the whole numbers fill the space, and two of them share a face.

### 7. Why it is right

**The search.** In a clique no two vertices have the same colour. The list of the colouring goes colour by colour, so a clique whose last member in the list has the colour `c` has at most `c` members. If the path and `c` together do not beat the best size, this pair and all before it can go. Otherwise every clique either has this vertex, and then its other members are candidates joined to it that stand before it in the list, or it does not. One frame of the stack is done when all its pairs are; that is `MaxClique.node`, by induction on the number of pairs. A frame with `k` pairs takes at most `3^k` turns. With several threads a branch may be refused against an older best set. The best set only grows, so the reason holds at the end too.

**From dice to cubes.** A die `u` stands for the cubes whose lowest corners are `u/2` plus even whole numbers. Two dice that go together have opposite colours on some spot, and there their corners are an odd whole number apart, so the cubes do not overlap. Now take a point `x` and the `2^n` points that come from it by adding 0 or 1 in each direction. Every die covers exactly one of them, two dice never the same one, and there are `2^n` dice. So every one of these points is covered, and `x` is one of them. If two cubes shared a whole face, their dice would differ on one spot only or not at all; but they differ on two.

**One dimension more.** Each die once with the colour 0 on a new spot, and once with all colours moved by 1 and the colour 2 on the new spot. From 256 dice with eight spots come 512 with nine, and so on.

**No 16 dice in dimension 4.** The dice fall into `2^n` blocks by whether each colour is one of 0 and 1 or one of 2 and 3, and two dice in one block never go together. So `2^n` dice would have one in each block. Lean goes through the 15 other blocks one by one, starting from the die 0, and nothing is left.

### 8. How the proofs are made, and the pull requests

Every proof body comes from the worker, with `worker_client.py prove max-clique <theorem> --engine opus --apply`.

1. PR1 starts with [skeleton.lean.txt](2027-01-01-clique/skeleton.lean.txt) (sha256 `80cb0ae92c8b706a8a0e6caf899c519e6d0739bad9645538c2633292669db712`) as `max-clique/MaxClique/Basic.lean`: the imports, all 65 statements in order, their docstrings, and an open body for each. After the first run only helper statements are added.
2. The theorems are proved in file order, where everything that a theorem needs is above it. Each gets up to three runs of `opus`, with at most four attempts a run.
3. A theorem that is still open after three runs stops the campaign, with a report to the operator. Then helper statements go in above it, and each helper and the theorem get up to three runs again. The README names the helpers.

The draft has 2,072 lines and no helper lemma and no definition besides the 65 theorems. These are its longest proofs, in lines of the body:

| Theorem | Body |
| ------- | ---- |
| `MaxClique.node` | 84 |
| `MaxClique.turn` | 76 |
| `MaxClique.no_full_set` | 57 |
| `MaxClique.next_dimension` | 52 |
| `MaxClique.tiling_of_dice` | 45 |
| `MaxClique.quick_test` | 45 |
| `MaxClique.dice_numbers` | 44 |
| `MaxClique.threads` | 36 |
| `MaxClique.colouring_exists` | 35 |
| `MaxClique.relabel` | 33 |
| `MaxClique.offers_grow` | 31 |
| `MaxClique.always_clique` | 30 |
| `MaxClique.colour_classes` | 27 |

All others take 24 lines or less. Of the headlines, `MaxClique.search_ends` takes 17, `MaxClique.proven_optimal` 24, `MaxClique.threads` 36, `MaxClique.keller_small` 13, `MaxClique.keller_from_eight` 8 and `MaxClique.keller_false` 4.

In the first draft two theorems of existence had about 60 lines of private definitions beside them, which a prover who sees only the skeleton would have to invent. Now `MaxClique.peel_exists`, `MaxClique.colouring_exists`, `MaxClique.turn_exists` and `MaxClique.offers_finite` are steps of their own, and nothing stands beside the theorems. `MaxClique.node`, the work on one frame of the stack, is the likeliest to stay open. After it come `MaxClique.turn`, `MaxClique.no_full_set` and `MaxClique.next_dimension`.

Five theorems let the kernel do a long calculation (`decide +kernel`). Timed one by one on `claude`, without the imports: `MaxClique.two_and_three_spots` 2.6 seconds, `MaxClique.four_spots` 1.5, `MaxClique.first_half` 2.8, `MaxClique.second_half` 2.9 and `MaxClique.both_halves` 6.0. They stand near the end, and the last three are followed only by `MaxClique.eight_spots`, `MaxClique.keller_from_eight` and `MaxClique.keller_false`, which need them, because the worker repeats such work in every check of every later theorem.

One check of an answer for the last theorem, `MaxClique.keller_false`, with everything above it proved, was timed on `claude` with the worker's own code and sandbox, while other jobs ran (load 9 to 23 on 48 threads): 101 seconds for its six stages, and as long again for the preparation before the first answer. The limit is 300 seconds.

Complete proofs exist already, written by Claude (Opus 5.6) to be sure that the statements are true: [draft.lean.txt](2027-01-01-clique/draft.lean.txt) (sha256 `aa22bda93131fb15d361b45367b5e61ac10e4235349e3cce09b83592d6affd95`). The worker is not sent them.

`docs/superpowers/specs/2027-01-01-clique/` keeps every run in the layout that `scripts/verify_prove_journal.py` reads, with that script's output.

There are two pull requests, then the audit:

1. **PR1:** the proofs, the challenge, the README, the workflow. The operator's review of the challenge is the sign-off.
2. **PR2:** the audit family `audits/max-clique/` with the text of its page in `site.json`, which the operator signs off too. Then runs on `claude` and workstation, their records, and the page.

## Verification

Done already, with the `math` repo at the commit `aee201a1`:

- [check.py.txt](2027-01-01-clique/check.py.txt) takes the path of a `math` checkout and reads the Python script behind the README's table with `git show`. It carries out the conditions of the three theorems about the search on 592 graphs with up to 15 vertices. Every claim of `MaxClique.search_ends` and `MaxClique.proven_optimal` is checked after every turn against a search by brute force, and `MaxClique.threads` on 1,776 runs with the work in a random order, where 32,978 branches were refused.
- The real Rust code was compiled at that commit and run on the same 592 graphs with `rust-run.sh.txt`. No file of the crate is changed; [rust-driver.rs.txt](2027-01-01-clique/rust-driver.rs.txt) is an added example. Its output is [rust-output.txt](2027-01-01-clique/rust-output.txt), and `check.py.txt` compares it: the new numbers, the first clique, the colouring, the last best set, the number of nodes and of offers, the printed set, the limit and the verdict, and the result with four threads. It also compares size and verdict when the clock runs out at its first to fortieth look: 290 times the search was stopped with no proof, and 3 times it was stopped and still proven by the colours.
- Six wrong searches are caught, on 308, 373, 61, 109, 3 and 6 of the graphs with up to 11 vertices, and three wrong sets of dice: dice that differ on one spot only, one colour of the 256 dice changed, and 255 dice.
- For the dice it compares the rule in the theorems, the quick test, the test in the Rust code and the graph of the Python script on all 69,904 pairs with one to four spots. It checks all pairs of the 256 dice, of the 512 dice that `MaxClique.next_dimension` gives, and that 400 points in dimension 8 and 100 in dimension 9 are each in exactly one cube. Each kind of case is counted, and the script fails when a count is not the expected one or a case never happens. Its output is [check-output.txt](2027-01-01-clique/check-output.txt), after 11 seconds.
- These theorems have no cases of their own in `check.py.txt`: `MaxClique.same_digits`, `MaxClique.one_digit`, `MaxClique.boxes_in_rows`, `MaxClique.keller_line`, the two about finitely many offers and a finished run, and the theorems of existence.
- [not-empty.lean.txt](2027-01-01-clique/not-empty.lean.txt) ran against the compiled draft: [not-empty-output.txt](2027-01-01-clique/not-empty-output.txt). It counts 67 theorems, the 65 and its two traps; 52 have conditions, and only the traps fall.
- In a scratch clone, the draft as the library and the six statements as the challenge pass `make fidelity`, `make build` and `make check-proofs`: 175 declarations, no axiom beyond `propext`, `Classical.choice` and `Quot.sound`. `scripts/check_project_readmes.py` passes there too. `inputs.sh.txt` finds 26 imports in the two files, all modules under Mathlib by name, and the six entries of the challenge equal to the skeleton.
- Four kernels read the compiled draft on `claude`. Lean's own takes it in `make check-proofs`. lean4lean, which the audit's check C10 uses, replayed the whole library in 31 seconds (175 declarations). On an export of the six headlines and everything under them, nanoda took 8 seconds and con-ron 19. All accept.

The statements changed after the design was approved. A question "is `u` in the list" is now written `(Q C).contains u` and not `u ∈ Q C`. Lean has several ways to decide the second one and picks one by what is imported, so the challenge and the library did not match in `make fidelity`. The first has one meaning everywhere, and it is nearer to the program, which looks at a bit. `MaxClique.one_from_each` and `MaxClique.no_full_set` now give `T` by a formula and not by a rule.

Found in `math`: nothing wrong.

Still to do: the same gates and `make test` on PR1, and the audit on two processor models.

- The two shell scripts of the directory, `inputs.sh.txt` and `rust-run.sh.txt`, come with the pull request of the proofs, because a script does not go straight to master.

## Requirements

- **R1.** `[PR1]` `lakefile.toml` declares a `[[lean_lib]]` named `MaxClique` with `srcDir = "max-clique"` and `globs = ["MaxClique.*"]`, named in `defaultTargets`, and a `[[lean_lib]]` named `MaxCliqueChallenge` with `srcDir = "max-clique/challenge"`, not in `defaultTargets`.
- **R2.** `[PR1]` `max-clique/challenge/MaxCliqueChallenge.lean` declares exactly the six theorems `MaxClique.search_ends`, `MaxClique.proven_optimal`, `MaxClique.threads`, `MaxClique.keller_small`, `MaxClique.keller_from_eight` and `MaxClique.keller_false` with the statements and the docstrings that they have in `docs/superpowers/specs/2027-01-01-clique/skeleton.lean.txt`, and `max-clique/comparator.json` lists those six in `theorem_names`.
- **R3.** `[PR1]` `max-clique/forbidden.json` is `{"forbidden": {}}`.
- **R4.** `[PR1]` The library `MaxClique` proves the six theorems `MaxClique.search_ends`, `MaxClique.proven_optimal`, `MaxClique.threads`, `MaxClique.keller_small`, `MaxClique.keller_from_eight` and `MaxClique.keller_false`, with the statements copied verbatim from the challenge.
- **R5.** `[PR1]` The docstrings of `MaxClique.search_ends`, `MaxClique.proven_optimal` and `MaxClique.threads` end with "That the Rust program does what these conditions say was read in its code and tested; it is not proved." The docstring of `MaxClique.keller_small` says "That the guess holds there is not proved by this". The docstring of `MaxClique.keller_false` says that `T` holds the lowest corners of cubes with side 1, that the cube of `t` has the points `x` with `t i ≤ x i < t i + 1` for every `i`, that every point of the space is in exactly one of these cubes, and that no two of them share a whole face.
- **R6.** `[PR1]` The library `MaxClique` proves the nine theorems of existence `MaxClique.peel_exists`, `MaxClique.colouring_exists`, `MaxClique.turn_exists`, `MaxClique.methods_exist`, `MaxClique.renumbering_exists`, `MaxClique.threads_possible`, `MaxClique.search_possible`, `MaxClique.ring_exists` and `MaxClique.keller_graph_exists` with the statements they have in `docs/superpowers/specs/2027-01-01-clique/skeleton.lean.txt`.
- **R7.** `[PR1]` The library `MaxClique` proves the six counterexamples and checks `MaxClique.renumbering_needed`, `MaxClique.boxes_in_rows`, `MaxClique.keller_line`, `MaxClique.one_spot`, `MaxClique.too_few_dice` and `MaxClique.five_in_a_ring` with the statements they have in `docs/superpowers/specs/2027-01-01-clique/skeleton.lean.txt`.
- **R8.** `[PR1]` The library `MaxClique` proves the forty-four steps `MaxClique.seed_clique`, `MaxClique.class_independent`, `MaxClique.colouring_complete`, `MaxClique.colours_rise`, `MaxClique.colour_classes`, `MaxClique.prefix_bound`, `MaxClique.root_bound`, `MaxClique.branch`, `MaxClique.branch_bound`, `MaxClique.node`, `MaxClique.turn`, `MaxClique.always_clique`, `MaxClique.relabel`, `MaxClique.offers_grow`, `MaxClique.tree_sound`, `MaxClique.last_member`, `MaxClique.tree_bound`, `MaxClique.output_check`, `MaxClique.renumbering`, `MaxClique.offers_finite`, `MaxClique.keller_at_most`, `MaxClique.next_dimension`, `MaxClique.boxes_apart`, `MaxClique.box_or_next`, `MaxClique.tiling_of_dice`, `MaxClique.dice_numbers`, `MaxClique.same_digits`, `MaxClique.one_digit`, `MaxClique.quick_test`, `MaxClique.dice_list`, `MaxClique.start_at_zero`, `MaxClique.levels`, `MaxClique.numbers_of_dice`, `MaxClique.no_larger`, `MaxClique.one_from_each`, `MaxClique.one_in_each_block`, `MaxClique.no_full_set`, `MaxClique.two_and_three_spots`, `MaxClique.four_spots`, `MaxClique.dice_halves`, `MaxClique.first_half`, `MaxClique.second_half`, `MaxClique.both_halves` and `MaxClique.eight_spots` with the statements they have in `docs/superpowers/specs/2027-01-01-clique/skeleton.lean.txt`.
- **R9.** `[PR1]` `max-clique/README.md` follows the project README standard and links the `math` repo's `clique` project. Its first paragraph says that the method of the program finds a largest clique of every graph, that in every dimension from 8 on cubes of one size can fill the space without two that share a whole face, that the second is the story of the program's README, and that the program itself never works in dimension 7 or 8. It says in plain words what `MaxClique.keller_false` states, that the mathematics is known, with Keller 1930, Corrádi and Szabó 1990, Lagarias and Shor 1992, Mackey 2002 and Brakensiek, Heule, Mackey and Narváez 2020, and that the guess is not proved here in dimensions 2 to 7. It names `JOSHCLUNE/Keller_reduction`, `FormalSAT/trestle` and `sneed-and-feed/lean-theorems-3` with their commits and limits, and says about novelty only "We found no proof that uses Lean's kernel alone for the real statement in every dimension from 8 on", with the date 1 January 2027. It says that the 256 dice came out of a run of a SAT solver and that Lean checks every two of them. It says that 64-bit words and real threads are tested and not proved, names what is not covered (independent sets, covers, the rules for thin graphs, files, the clock, the drawing), and has a table that names for each headline the engine whose body it is, and its helper statements.
- **R10.** `[PR1]` `max-clique/CLAUDE.md` says that a proof body gets into the project only through `worker_client.py prove max-clique <theorem> --engine opus --apply`, that the program never works in dimension 7 or 8, that nobody writes "first", "the program is proved correct" or that the guess is true in dimensions 2 to 7, and it has the one sentence about novelty of R9.
- **R11.** `[PR1]` The root README's `## Proofs` table lists `max-clique` with a description that says: the search of a program finds a largest clique of every graph; in every dimension from 8 on, cubes of one size can fill the space without two that share a whole face, so Keller's guess is false there. `.github/workflows/max-clique.yml` is the output of `scripts/render_project_files.py --write`, and the number of projects that `tests/test_check_project_readmes.py` expects for this repo is one higher than before PR1.
- **R12.** `[PR1]` `docs/superpowers/specs/2027-01-01-clique/` holds for every `prove` run on `max-clique` the files `<theorem>-<n>.json`, `<theorem>-<n>.stderr` and `<theorem>-<n>.module.lean.txt` and a line in `runs.txt`, the runner as `run.sh.txt`, an `INDEX.txt`, and the output of `scripts/verify_prove_journal.py`, which exits 0. A command in the same directory shows that the library is `skeleton.lean.txt` with the logged proofs put in, and with nothing else but named helper statements.
- **R13.** `[PR1]` `max-clique/MaxClique/Basic.lean` and `max-clique/challenge/MaxCliqueChallenge.lean` import modules under `Mathlib.` only and by name, never `Mathlib`, `Mathlib.Tactic` or anything of `Archive`, and `bash docs/superpowers/specs/2027-01-01-clique/inputs.sh.txt` shows it and that the challenge's six entries equal those of `skeleton.lean.txt`.
- **R14.** `[PR1]` `docs/superpowers/specs/2027-01-01-clique/` holds `check.py.txt` and its output as `check-output.txt`, the added Rust example as `rust-driver.rs.txt`, the commands that build and run it as `rust-run.sh.txt`, what it printed as `rust-output.txt`, the script that found the dice as `find-dice.py.txt` with its output as `find-dice-output.txt`, and the test for empty theorems as `not-empty.lean.txt` with its output, run against the library that the worker proved, as `not-empty-output.txt`.
- **R15.** `[PR1]` The table in `docs/superpowers/plans/2026-12-31-better-proofs-roadmap.md` has a row for `max-clique`.
- **R16.** `[PR2]` `audits/max-clique/` holds the audit inputs of the family `max-clique` and its `site.json`, which says who wrote the proofs, keeps the two kinds of theorem apart, says that the program never works in dimension 7 or 8 and that the mathematics is known with the names and years of R9, has the one sentence about novelty of R9 with its date, and says what is taken from the code and not proved. The root README's `## Audits` table lists the family.
- **V1.** `make test` passes on the PR1 head.
- **V2.** The audit of `max-clique` passes on `claude` and on workstation, and its page is on the audit site.
- **N1.** No theorem, README, page or docstring claims that this is the first proof of anything, that the program found the 256 dice or says anything about dimension 7 or 8, that the program's code, its 64-bit words or its threads are proved, that Keller's guess is proved here in any dimension but 1, that 12 is proved to be the most in dimension 4, or that anything rests on the SAT solver.
- **N2.** No code of `JOSHCLUNE/Keller_reduction`, `FormalSAT/trestle`, `sneed-and-feed/lean-theorems-3` or `google-deepmind/formal-papers` is copied, and no dependency besides Mathlib is added.
- **N3.** No new axiom, no `native_decide`, and no change to a gate, to the worker, to `scripts/verify_prove_journal.py` or to the pinned Mathlib.
