module
/-
Two theorems of openai/math at commit 25d68c071b4859f800ddbe07a3d51f37830104d2, with their proofs
replaced by sorry: every elliptic curve over ℚ is modular, in the sense defined below, and a
completed L-function for every such curve follows from that. Written for this audit. The text from
the import of EllipticCurve.LFunction to the end of the first namespace is that of EllipticRH.lean,
A. V. Sutherland's extraction. The declarations after it are copied from these files of openai/math,
under lean/OAI/NumberTheory:
  Transcendence/MixedTate/Modular/Newform.lean
  RankCircuits/XL/Classic/Atlas.lean, RankCircuits/XL/Classic/Stages.lean
  RankCircuits/XL/North/Prime.lean, RankCircuits/XL/Modularity.lean, RankCircuits/LT/Coda.lean
RankCircuits/XL/EC/Endgame.lean has a theorem completionExistence, which is not used here: it takes
nine further assumptions, instances that `variable` lines above it add.
-/
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion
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

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open CongruenceSubgroup ModularForm UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

noncomputable section

abbrev G := GL (Fin 2) ℚ
abbrev toReal : G →* GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.map (algebraMap ℚ ℝ)

/-- Rational matrix if invertible; one otherwise. -/
def gl (m : Matrix (Fin 2) (Fin 2) ℚ) : G :=
  if h : m.det ≠ 0 then Matrix.GeneralLinearGroup.mkOfDetNeZero m h else 1

def W (N : ℕ) : G := gl !![0, -1; N, 0]

/-- Fricke transform at level `N`: the slash includes determinant. -/
def fricke (N : ℕ) (f : ℍ → ℂ) : ℍ → ℂ := f ∣[(2:ℤ)] toReal (W N)

end

end OAI.NumberTheory.Transcendence.MixedTate.Modular

namespace OAI.NumberTheory.RankCircuits.XL.Classic

noncomputable section

open Filter

/-- The expected Euler data, defined abstractly. -/
structure Atlas where
  good : Nat.Primes → Prop
  trace : Nat.Primes → ℤ
  often : ∀ᶠ q in cofinite, good q
  hasse (q) : trace q ^ 2 ≤ 4 * (q : ℤ)
  bad (q) : ¬good q → |trace q| ≤ 1

namespace Atlas
variable (A : Atlas)

open Classical in
def det (q : Nat.Primes) : ℤ := if A.good q then q else 0

open Polynomial in
def poly (q : Nat.Primes) : ℤ[X] := 1 - C (A.trace q) * X + C (A.det q) * X ^ 2

def pp (q : Nat.Primes) : ℕ → ℤ
  | 0 => 1
  | 1 => A.trace q
  | k+2 => A.trace q * pp q (k+1) - A.det q * pp q k

def coeff (n : ℕ) : ℤ :=
  if n = 0 then 0 else ∏ᶠ q : Nat.Primes, A.pp q (n.factorization q)

end Atlas

open CongruenceSubgroup UpperHalfPlane

/-- q-series, width one. -/
def Score (f : ℍ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n ↦ a n * (Function.Periodic.qParam 1 z) ^ n) (f z)

namespace Atlas

open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)

/-- Modularity proper, some level information. -/
structure StrongAt (A : Atlas) (N : ℕ) : Prop where
  pos : 0 < N
  good (q) : A.good q ↔ N.factorization q.val = 0
  bad (q) : ¬A.good q → (A.trace q ≠ 0 ↔ N.factorization q.val = 1)
  cusp : ∃ f : CuspForm (Gamma0 N) 2, Score f (fun n => A.coeff n) ∧
    (fricke N f = f ∨ fricke N f = -(f : ℍ → ℂ))

def Strong (A : Atlas) : Prop := ∃ N, A.StrongAt N

end Atlas

end

end OAI.NumberTheory.RankCircuits.XL.Classic

namespace OAI.NumberTheory.RankCircuits.XL

scoped instance primeFact (p : Nat.Primes) : Fact (Nat.Prime (p : ℕ)) := ⟨p.2⟩

open Classic

/-- Every rational elliptic curve admits a weight-two cusp form on some
Γ₀(N), with q-expansion matching its full Euler product at *all* primes
and with a Fricke sign, plus some control of level (see
`Classic.Atlas.StrongAt`). No claim here of conductor formula, modular
parametrization, etc.
-/
def Modularity : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
    ∃ A : Atlas, A.Strong ∧ ∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q

theorem Modularity.completion (h : Modularity) : CompletionExistence := by
  sorry

end OAI.NumberTheory.RankCircuits.XL

namespace OAI.NumberTheory.RankCircuits.LT

theorem modularity : XL.Modularity := by
  sorry

end OAI.NumberTheory.RankCircuits.LT
