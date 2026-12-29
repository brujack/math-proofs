import ComparatorChallenges.BSD
import ComparatorChallenges.EllipticCompletion
import Mathlib

open OAI.NumberTheory.RankCircuits

-- Weak BSD: the audited definition unfolds to the hand restatement.
theorem weak_bsd_unfold (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] :
    WeierstrassCurve.Affine.NumberField.WeakBSD E ↔
      ∃ L : ℂ → ℂ, (Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
        meromorphicOrderAt L 1 = Module.finrank ℤ E.Point :=
  Iff.rfl

-- Given the statements of theorems 2 and 3, the rank of every elliptic curve over ℚ is finite.
theorem rank_finite (hex : CompletionExistence) (har : Arithmetic)
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    Module.rank ℤ E.toAffine.Point < Cardinal.aleph0 := by
  obtain ⟨L, _, h⟩ := hex E hE
  obtain ⟨a, -, ha⟩ := (har E hE).1 L h.1
  exact lt_of_le_of_lt ha (Cardinal.natCast_lt_aleph0)

-- Given the same two statements, every such curve has a completed L-function with all zeros on the line.
theorem zeros_on_line (hex : CompletionExistence) (har : Arithmetic)
    (E : WeierstrassCurve ℚ) (hE : E.IsElliptic) :
    ∃ L Λ : ℂ → ℂ, HW.IsCompletion E L Λ ∧ ∀ s : ℂ, Λ s = 0 → s.re = 1 := by
  obtain ⟨L, Λ, h⟩ := hex E hE
  exact ⟨L, Λ, h, (har E hE).2.1 L Λ h⟩

def cusp : WeierstrassCurve ℚ := ⟨0, 0, 0, 0, 0⟩

-- A curve with c₄ = 0 and discriminant 0 has local polynomial 1.
theorem cusp_localPolynomial (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (hc : W.c₄ = 0) (hd : W.Δ = 0) : W.localPolynomial R = 1 := by
  have hc' : (W.minimal R).c₄ = 0 := by simp [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_c₄, hc]
  have hd' : (W.minimal R).Δ = 0 := by simp [WeierstrassCurve.minimal, WeierstrassCurve.variableChange_Δ, hd]
  have hg : ¬ (W.minimal R).HasGoodReduction R := fun h => by
    have := h.goodReduction; simp [hd'] at this
  have hm : ¬ (W.minimal R).HasMultiplicativeReduction R := fun h => by
    have := h.multiplicativeReduction; simp [hc'] at this
  have hs : ¬ (W.minimal R).HasSplitMultiplicativeReduction R := fun h => hm h.toHasMultiplicativeReduction
  simp only [WeierstrassCurve.localPolynomial, hg, hm, hs, ite_false]

-- The curve y² = x³ is not elliptic.
theorem cusp_not_elliptic : ¬ cusp.IsElliptic := fun h => by
  have := h.isUnit
  simp [cusp, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈] at this

-- Every Euler factor of the curve y² = x³ is 1.
theorem cusp_localFactor (s : ℂ) (p : Nat.Primes) : HW.localFactor cusp s p = 1 := by
  have : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  have h : (cusp.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ)) = 1 := by
    apply cusp_localPolynomial
    · simp [cusp, WeierstrassCurve.baseChange, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    · simp [cusp, WeierstrassCurve.baseChange, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  simp [HW.localFactor, h]

-- Theorem 3 is false without `IsElliptic`: y² = x³ has no completed L-function.
open Filter Topology in
theorem completion_needs_elliptic :
    ¬ ∀ E : WeierstrassCurve ℚ, ∃ L Λ : ℂ → ℂ, HW.IsCompletion E L Λ := by
  intro h
  obtain ⟨L, Λ, ⟨hL, hprod⟩, hΛ, ⟨N, hN, hform⟩, -⟩ := h cusp
  have h1 : ∀ s : ℂ, 3 / 2 < s.re → L s = 1 := fun s hs => by
    have := hprod s hs
    rw [show HW.localFactor cusp s = fun _ => 1 from funext (cusp_localFactor s)] at this
    exact this.unique hasProd_one
  have hL1 : L = fun _ => 1 := by
    refine AnalyticOnNhd.eq_of_eventuallyEq (z₀ := 2)
      (fun z _ => hL.analyticAt z) (fun z _ => analyticAt_const) ?_
    have ho : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds (show (3 / 2 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    exact h1 s hs
  have hx : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simpa using (ne_of_gt hx)
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hA : Tendsto (fun s : ℂ => (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * (s * Complex.Gamma s))
      (𝓝[≠] 0) (𝓝 (1 * 1 * 1)) := by
    refine Tendsto.mul (Tendsto.mul ?_ ?_) Complex.tendsto_self_mul_Gamma_nhds_zero
    · have : Continuous fun s : ℂ => (N : ℂ) ^ (s / 2) :=
        Continuous.const_cpow (by fun_prop) (Or.inl hN')
      exact (this.tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds
    · have : Continuous fun s : ℂ => (2 * (Real.pi : ℂ)) ^ (-s) :=
        Continuous.const_cpow (by fun_prop) (Or.inl hpi)
      exact (this.tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds
  have hB : Tendsto (fun s : ℂ => s * Λ s) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_id.mul hΛ.continuous).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have he : (fun x : ℝ => (x : ℂ) * Λ x) =ᶠ[𝓝[>] 0]
      fun x : ℝ => (N : ℂ) ^ ((x : ℂ) / 2) * (2 * (Real.pi : ℂ)) ^ (-(x : ℂ)) * (x * Complex.Gamma x) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hform x (by simpa using hx), hL1]; ring
  have := tendsto_nhds_unique ((hB.comp hx).congr' he) (hA.comp hx)
  norm_num at this

-- Theorem 3 follows from the statements of the two theorems that its challenge names.
theorem completion_from_modularity (modular : XL.Modularity)
    (completion : XL.Modularity → CompletionExistence) : CompletionExistence :=
  completion modular

#print axioms weak_bsd_unfold
#print axioms rank_finite
#print axioms zeros_on_line
#print axioms cusp_localPolynomial
#print axioms cusp_not_elliptic
#print axioms cusp_localFactor
#print axioms completion_needs_elliptic
#print axioms completion_from_modularity
