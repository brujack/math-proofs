module
/-
Challenge extracted from openai/math at commit 25d68c071b4859f800ddbe07a3d51f37830104d2 (for the elliptic Riemann
hypothesis). Everything above the last namespace is lean/OAI/NumberTheory/RankCircuits/Arithmetic.lean, verbatim
(after this comment); the theorem is OAI.NumberTheory.EllipticRank.arithmetic of lean/OAI/NumberTheory/EllipticRank/
Main.lean, with its proof replaced by sorry. Its statement includes, for every elliptic curve E over ℚ, HW.EllipticRH E:
every zero of every completion Λ of the Hasse–Weil L-function of E has real part 1.
-/
public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open Filter
open scoped Topology

namespace HW

variable (E : WeierstrassCurve ℚ)

/-- Rank of E(ℚ) (cardinal-valued so we need not assume finite generation).
`Point` includes the point at infinity. -/
noncomputable def pointRank : Cardinal.{0} := Module.rank ℤ E.toAffine.Point

/-- The Euler factor at a rational prime; using mathlib's local polynomial over ℚₚ,
which uses a minimal Weierstrass model, Frobenius trace by point counting in
good reduction, and split multiplicative / multiplicative reduction tests in
bad reduction. -/
noncomputable def localFactor (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹

/-- The Euler product in its half-plane of absolute convergence. -/
def Euler (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)

/-- L is the Hasse–Weil L-function: entire continuation of the actual Euler product. -/
def IsLFunction (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ Euler E L

/-- Λ is the completed L-function, with its functional equation.
We quantify over conductor candidates as there is no need to compute the conductor.
The normalization on Re s > 0 suffices by analytic continuation. -/
def IsCompletion (L Λ : ℂ → ℂ) : Prop :=
  IsLFunction E L ∧
  Differentiable ℂ Λ ∧
  (∃ N : ℕ, 0 < N ∧ ∀ s : ℂ, 0 < s.re →
    Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
  (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s)

/-- Rank inequality, including finiteness of the order at 1. -/
def RankBound : Prop :=
  ∀ L : ℂ → ℂ, IsLFunction E L →
    ∃ a : ℕ, analyticOrderAt L 1 = a ∧ pointRank E ≤ a

/-- Elliptic RH: every zero of the completed function is on the line Re s = 1. -/
def EllipticRH : Prop :=
  ∀ L Λ : ℂ → ℂ, IsCompletion E L Λ → ∀ s : ℂ, Λ s = 0 → s.re = 1

/-- Direct radial/right half-plane formulation. -/
def Radial : Prop :=
  ∃ L : ℂ → ℂ, Euler E L ∧
    (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s ∧ L s ≠ 0) ∧
    ∀ r : ℕ, (r : Cardinal) ≤ pointRank E →
      ∀ c : ℝ, c < r →
        ∀ᶠ x : ℝ in 𝓝[>] 0,
          c < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re

end HW

/-- The arithmetic branch. -/
def Arithmetic : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    HW.RankBound E ∧ HW.EllipticRH E ∧ HW.Radial E

def CompletionExistence : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    ∃ L Λ : ℂ → ℂ, HW.IsCompletion E L Λ

end OAI.NumberTheory.RankCircuits

namespace OAI.NumberTheory.EllipticRank
open OAI.NumberTheory.RankCircuits

theorem arithmetic : Arithmetic := by
  sorry

end OAI.NumberTheory.EllipticRank
