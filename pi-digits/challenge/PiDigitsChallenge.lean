import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Pi.Chudnovsky
import Mathlib.Data.Nat.Size

/-- Binary splitting, as both programs do it, is right wherever the ranges are cut. `R a b p q t`
says that a program formed the triple `(p, q, t)` for the range from `a` up to `b`. If every triple
is that of index 0, or that of a single later index, or is merged from the triples of two adjacent
ranges, then the triple for the first `N` terms has `q` above 0, and `t / q` is exactly the sum of
the first `N` terms of Chudnovsky's series. Nothing is said about `π`. -/
theorem PiDigits.split (R : ℕ → ℕ → ℤ → ℤ → ℤ → Prop)
    (hR : ∀ a b p q t, R a b p q t →
      (a = 0 ∧ b = 1 ∧ p = 1 ∧ q = 1 ∧ t = 13591409) ∨
      (1 ≤ a ∧ b = a + 1 ∧ p = (6 * a - 5) * (2 * a - 1) * (6 * a - 1) ∧
        q = a ^ 3 * 10939058860032000 ∧ t = (-1) ^ a * (p * (13591409 + 545140134 * a))) ∨
      ∃ m p₁ q₁ t₁ p₂ q₂ t₂, m < b ∧ R a m p₁ q₁ t₁ ∧ R m b p₂ q₂ t₂ ∧
        p = p₁ * p₂ ∧ q = q₁ * q₂ ∧ t = q₂ * t₁ + p₁ * t₂)
    (N : ℕ) (p q t : ℤ) (h : R 0 N p q t) :
    0 < q ∧ (t : ℚ) / q = ∑ k ∈ Finset.range N, chudnovskyTerm k :=
  sorry

/-- After `N` terms the sum lies between this partial sum and the next one: what is left has the
sign of the first term left out, and is smaller than it. -/
theorem PiDigits.tail (N : ℕ) :
    0 < (-1) ^ N * (∑' k, (chudnovskyTerm k : ℝ) - ∑ k ∈ Finset.range N, (chudnovskyTerm k : ℝ)) ∧
      (-1) ^ N * (∑' k, (chudnovskyTerm k : ℝ) - ∑ k ∈ Finset.range N, (chudnovskyTerm k : ℝ)) <
        |(chudnovskyTerm N : ℝ)| :=
  sorry

/-- **Chudnovsky's formula is not assumed, and nothing is said about `π`.** The whole number that
Python (with the library `gmpy2`) and Rust turn into text for `D` decimals is one over
`chudnovskySum`, cut off after `D` decimals, or differs from that by 1 in the last place. It holds
wherever the ranges are cut. `w`, the number of bits, must be large enough,
`2 ^ 97 * 10 ^ D ≤ 2 ^ w`. `PiDigits.bits` shows this up to 4,294,967,295 decimals for the `w` that
the programs calculate, if their 64-bit product is at most 1 too low, which is tested and not
proved. `chudnovskySum` is Mathlib's name for the sum of Chudnovsky's series with its constant in
front. `D / 14 + 10` is the number of terms, and `e` is how many low bits of `q` and `t` are
dropped: in Python as many as `q` has beyond `w`, in Rust as many as it has beyond `w + 64`. That
the programs calculate this number was read in their code and tested; it is not proved. -/
theorem PiDigits.value (R : ℕ → ℕ → ℤ → ℤ → ℤ → Prop)
    (hR : ∀ a b p q t, R a b p q t →
      (a = 0 ∧ b = 1 ∧ p = 1 ∧ q = 1 ∧ t = 13591409) ∨
      (1 ≤ a ∧ b = a + 1 ∧ p = (6 * a - 5) * (2 * a - 1) * (6 * a - 1) ∧
        q = a ^ 3 * 10939058860032000 ∧ t = (-1) ^ a * (p * (13591409 + 545140134 * a))) ∨
      ∃ m p₁ q₁ t₁ p₂ q₂ t₂, m < b ∧ R a m p₁ q₁ t₁ ∧ R m b p₂ q₂ t₂ ∧
        p = p₁ * p₂ ∧ q = q₁ * q₂ ∧ t = q₂ * t₁ + p₁ * t₂)
    (D w e : ℕ) (p q t : ℤ) (h : R 0 (D / 14 + 10) p q t)
    (hw : 2 ^ 97 * 10 ^ D ≤ 2 ^ w) (he : e ≤ Nat.size q.natAbs - w) :
    |426880 * (Nat.sqrt (10005 * 2 ^ (2 * w)) : ℤ) * (q / 2 ^ e) / (t / 2 ^ e) * 10 ^ D / 2 ^ w -
      ⌊chudnovskySum⁻¹ * 10 ^ D⌋| ≤ 1 :=
  sorry

/-- **If Chudnovsky's formula holds**, which is the assumption `hF`: the whole number that Python
(with the library `gmpy2`) and Rust turn into text for `D` decimals is `π` cut off after `D`
decimals, or differs from that by 1 in the last place. `w`, the number of bits, must be large
enough, `2 ^ 97 * 10 ^ D ≤ 2 ^ w`. `PiDigits.bits` shows this up to 4,294,967,295 decimals for the
`w` that the programs calculate, if their 64-bit product is at most 1 too low, which is tested and
not proved. The formula is a published theorem, but Mathlib only states it and has no proof.
`PiDigits.thousand` does without the assumption, up to 1000 decimals. That the programs calculate
this number was read in their code and tested; it is not proved. -/
theorem PiDigits.program (hF : chudnovskySum = Real.pi⁻¹)
    (R : ℕ → ℕ → ℤ → ℤ → ℤ → Prop)
    (hR : ∀ a b p q t, R a b p q t →
      (a = 0 ∧ b = 1 ∧ p = 1 ∧ q = 1 ∧ t = 13591409) ∨
      (1 ≤ a ∧ b = a + 1 ∧ p = (6 * a - 5) * (2 * a - 1) * (6 * a - 1) ∧
        q = a ^ 3 * 10939058860032000 ∧ t = (-1) ^ a * (p * (13591409 + 545140134 * a))) ∨
      ∃ m p₁ q₁ t₁ p₂ q₂ t₂, m < b ∧ R a m p₁ q₁ t₁ ∧ R m b p₂ q₂ t₂ ∧
        p = p₁ * p₂ ∧ q = q₁ * q₂ ∧ t = q₂ * t₁ + p₁ * t₂)
    (D w e : ℕ) (p q t : ℤ) (h : R 0 (D / 14 + 10) p q t)
    (hw : 2 ^ 97 * 10 ^ D ≤ 2 ^ w) (he : e ≤ Nat.size q.natAbs - w) :
    |426880 * (Nat.sqrt (10005 * 2 ^ (2 * w)) : ℤ) * (q / 2 ^ e) / (t / 2 ^ e) * 10 ^ D / 2 ^ w -
      ⌊Real.pi * 10 ^ D⌋| ≤ 1 :=
  sorry

/-- **If Chudnovsky's formula holds**, which is the assumption `hF`: the whole number that Python
(with the library `gmpy2`) and Rust turn into text for `D` decimals is exactly `π` cut off after `D`
decimals, when what follows in `π` is from `1 / 10 ^ 28` to `1 - 1 / 10 ^ 28` of the last place. It
is outside these bounds only when the next 28 digits of `π` are all 0 or all 9. `w`, the number of
bits, must be large enough, `2 ^ 97 * 10 ^ D ≤ 2 ^ w`. `PiDigits.bits` shows this up to
4,294,967,295 decimals for the `w` that the programs calculate, if their 64-bit product is at most 1
too low, which is tested and not proved. That the programs calculate this number was read in their
code and tested; it is not proved. -/
theorem PiDigits.exact (hF : chudnovskySum = Real.pi⁻¹)
    (R : ℕ → ℕ → ℤ → ℤ → ℤ → Prop)
    (hR : ∀ a b p q t, R a b p q t →
      (a = 0 ∧ b = 1 ∧ p = 1 ∧ q = 1 ∧ t = 13591409) ∨
      (1 ≤ a ∧ b = a + 1 ∧ p = (6 * a - 5) * (2 * a - 1) * (6 * a - 1) ∧
        q = a ^ 3 * 10939058860032000 ∧ t = (-1) ^ a * (p * (13591409 + 545140134 * a))) ∨
      ∃ m p₁ q₁ t₁ p₂ q₂ t₂, m < b ∧ R a m p₁ q₁ t₁ ∧ R m b p₂ q₂ t₂ ∧
        p = p₁ * p₂ ∧ q = q₁ * q₂ ∧ t = q₂ * t₁ + p₁ * t₂)
    (D w e : ℕ) (p q t : ℤ) (h : R 0 (D / 14 + 10) p q t)
    (hw : 2 ^ 97 * 10 ^ D ≤ 2 ^ w) (he : e ≤ Nat.size q.natAbs - w)
    (h1 : 1 / 10 ^ 28 ≤ Int.fract (Real.pi * 10 ^ D))
    (h2 : Int.fract (Real.pi * 10 ^ D) ≤ 1 - 1 / 10 ^ 28) :
    426880 * (Nat.sqrt (10005 * 2 ^ (2 * w)) : ℤ) * (q / 2 ^ e) / (t / 2 ^ e) * 10 ^ D / 2 ^ w =
      ⌊Real.pi * 10 ^ D⌋ :=
  sorry

/-- **Chudnovsky's formula is not assumed, and `D` is at most 1000**: the whole number that Python
(with the library `gmpy2`) and Rust turn into text for `D` decimals is exactly `π` cut off after `D`
decimals, wherever the ranges are cut. `w`, the number of bits, must be large enough,
`2 ^ 97 * 10 ^ D ≤ 2 ^ w`. `PiDigits.bits` shows this up to 4,294,967,295 decimals for the `w` that
the programs calculate, if their 64-bit product is at most 1 too low, which is tested and not
proved. Machin's formula, which Mathlib proves, takes the place of Chudnovsky's. That the programs
calculate this number was read in their code and tested; it is not proved. -/
theorem PiDigits.thousand (R : ℕ → ℕ → ℤ → ℤ → ℤ → Prop)
    (hR : ∀ a b p q t, R a b p q t →
      (a = 0 ∧ b = 1 ∧ p = 1 ∧ q = 1 ∧ t = 13591409) ∨
      (1 ≤ a ∧ b = a + 1 ∧ p = (6 * a - 5) * (2 * a - 1) * (6 * a - 1) ∧
        q = a ^ 3 * 10939058860032000 ∧ t = (-1) ^ a * (p * (13591409 + 545140134 * a))) ∨
      ∃ m p₁ q₁ t₁ p₂ q₂ t₂, m < b ∧ R a m p₁ q₁ t₁ ∧ R m b p₂ q₂ t₂ ∧
        p = p₁ * p₂ ∧ q = q₁ * q₂ ∧ t = q₂ * t₁ + p₁ * t₂)
    (D w e : ℕ) (p q t : ℤ) (h : R 0 (D / 14 + 10) p q t)
    (hw : 2 ^ 97 * 10 ^ D ≤ 2 ^ w) (he : e ≤ Nat.size q.natAbs - w) (hD : D ≤ 1000) :
    426880 * (Nat.sqrt (10005 * 2 ^ (2 * w)) : ℤ) * (q / 2 ^ e) / (t / 2 ^ e) * 10 ^ D / 2 ^ w =
      ⌊Real.pi * 10 ^ D⌋ :=
  sorry
