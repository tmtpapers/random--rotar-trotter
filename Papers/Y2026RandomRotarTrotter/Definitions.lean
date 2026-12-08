import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Definitions for: Trotter-Operator Proof and Convergence Rates for the Random Rotar Central Limit Theorem

This module defines the core probability, analytical, and Rotar-characteristic objects used in
the Tier 1 formalization of `2026-random-rotar-trotter`.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace Papers.Y2026RandomRotarTrotter

/-! ### Gaussian density and cumulative distribution functions -/

/-- Standard normal probability density function `φ(u) = exp(-u^2 / 2) / √(2π)`. -/
def normalPdf (u : ℝ) : ℝ :=
  Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi)

/-- Standard normal cumulative distribution function `Φ(x) = ∫_{-∞}^x φ(u) du`. -/
def normalCdf (x : ℝ) : ℝ :=
  ∫ u in Set.Iic x, normalPdf u

/-- Centered normal cumulative distribution function with standard deviation `σ`, `Φ_σ(x) = Φ(x / σ)`. -/
def gaussianVarCdf (σ x : ℝ) : ℝ :=
  normalCdf (x / σ)

/-! ### Function spaces, norms, and modulus of continuity -/

/-- Supremum norm `‖f‖_∞ = sup_{x ∈ ℝ} |f(x)|`. -/
def supNorm (f : ℝ → ℝ) : ℝ :=
  ⨆ x : ℝ, |f x|

/-- Modulus of continuity `ω(g; δ) = sup_{|u - v| ≤ δ} |g(u) - g(v)|`. -/
def modCont (g : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ u v : ℝ, |u - v| ≤ δ ∧ r = |g u - g v|}

/-- Membership in `C_B(ℝ)`: bounded and uniformly continuous functions `ℝ → ℝ`. -/
def IsBoundedUniformContinuous (f : ℝ → ℝ) : Prop :=
  UniformContinuous f ∧ ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C

/-- Membership in `C_B^r(ℝ)`: `r`-times continuously differentiable functions whose derivatives up to
order `r` all belong to `C_B(ℝ)`. -/
def IsCBr (r : ℕ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ r f ∧ ∀ k : ℕ, k ≤ r → IsBoundedUniformContinuous (iteratedDeriv k f)

/-! ### Trotter operator, Trotter distance, CDF, and probability metrics -/

/-- The Trotter convolution operator `(T_X f)(y) = 𝔼[f(y + X)]`. -/
def trotterOp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ ω, f (y + X ω) ∂μ

/-- The Trotter distance `d_T(X, Y; f) = sup_{t ∈ ℝ} |(T_X f)(t) - (T_Y f)(t)|`. -/
def trotterDist {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : Ω → ℝ) (f : ℝ → ℝ) : ℝ :=
  ⨆ t : ℝ, |trotterOp μ X f t - trotterOp μ Y f t|

/-- Empirical/true cumulative distribution function `F_X(u) = ℙ(X ≤ u)`. -/
def cdfOf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (u : ℝ) : ℝ :=
  (μ {ω | X ω ≤ u}).toReal

/-- Kolmogorov uniform distance `Δ(W, X^*) = sup_{x ∈ ℝ} |F_W(x) - F_{X^*}(x)|`. -/
def kolmogorovDist {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W Xstar : Ω → ℝ) : ℝ :=
  ⨆ x : ℝ, |cdfOf μ W x - cdfOf μ Xstar x|

/-- `1`-Wasserstein distance `W_1(W, X^*) = sup_{g ∈ Lip(1)} |𝔼[g(W)] - 𝔼[g(X^*)]|`. -/
def wasserstein1Dist {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W Xstar : Ω → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
    r = |(∫ ω, g (W ω) ∂μ) - (∫ ω, g (Xstar ω) ∂μ)|}

/-- Convergence in distribution `W_n →^d Y` characterized by convergence of expectations for all
bounded continuous test functions. -/
def ConvergesInDist {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : ℕ → Ω → ℝ) (Y : Ω → ℝ) : Prop :=
  ∀ f : ℝ → ℝ, Continuous f → (∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) →
    Tendsto (fun n => ∫ ω, f (W n ω) ∂μ) atTop (𝓝 (∫ ω, f (Y ω) ∂μ))

/-! ### Partial sums, random-index sums, and Rotar characteristics -/

/-- Deterministic partial sum `S_m = ∑_{j=1}^m X_j`. -/
def partialSum {Ω : Type*} (X : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, X j ω

/-- Deterministic variance sum `B_m^2 = ∑_{j=1}^m σ_j^2`. -/
def varianceSum (σSq : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, σSq j

/-- Deterministic standard deviation sum `B_m = √(B_m^2)`. -/
def stdSum (σSq : ℕ → ℝ) (m : ℕ) : ℝ :=
  Real.sqrt (varianceSum σSq m)

/-- Random-index partial sum `S_ν(ω) = ∑_{j=1}^{ν(ω)} X_j(ω)`. -/
def randomSum {Ω : Type*} (X : ℕ → Ω → ℝ) (ν : Ω → ℕ) (ω : Ω) : ℝ :=
  partialSum X (ν ω) ω

/-- Random-index standard deviation sum `B_ν(ω) = B_{ν(ω)}`. -/
def randomStdSum (σSq : ℕ → ℝ) (ν : Ω → ℕ) (ω : Ω) : ℝ :=
  stdSum σSq (ν ω)

/-- Self-normalized random sum `S_ν / B_ν`. -/
def normalizedRandomSum {Ω : Type*} (X : ℕ → Ω → ℝ) (σSq : ℕ → ℝ) (ν : Ω → ℕ) (ω : Ω) : ℝ :=
  randomSum X ν ω / randomStdSum σSq ν ω

/-- Non-random truncated Rotar characteristic `R_m(ε)`. -/
def rotarTruncated {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (σSq : ℕ → ℝ) (m : ℕ) (ε : ℝ) : ℝ :=
  (1 / varianceSum σSq m) *
    ∑ j ∈ Finset.Icc 1 m,
      (∫ u in {u : ℝ | ε * stdSum σSq m < |u|},
        |u| * |cdfOf μ (X j) u - gaussianVarCdf (Real.sqrt (σSq j)) u|)

/-- Non-random parameter-free Rotar characteristic `κ_m`. -/
def rotarKappa {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (σSq : ℕ → ℝ) (m : ℕ) : ℝ :=
  (1 / varianceSum σSq m) *
    ∑ j ∈ Finset.Icc 1 m,
      (∫ u : ℝ,
        |u| * min (|u| / stdSum σSq m) 1 *
          |cdfOf μ (X j) u - gaussianVarCdf (Real.sqrt (σSq j)) u|)

/-- Random-index truncated Rotar characteristic `R_ν^{rand}(ε) = 𝔼[R_ν(ε)]`. -/
def rotarTruncatedRand {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (σSq : ℕ → ℝ) (ν : Ω → ℕ) (ε : ℝ) : ℝ :=
  ∫ ω, rotarTruncated μ X σSq (ν ω) ε ∂μ

/-- Random-index parameter-free Rotar characteristic `κ_ν^{rand} = 𝔼[κ_ν]`. -/
def rotarKappaRand {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (σSq : ℕ → ℝ) (ν : Ω → ℕ) : ℝ :=
  ∫ ω, rotarKappa μ X σSq (ν ω) ∂μ

/-- Rotar third pseudo-moment `ρ^*(X) = ∫_ℝ u^2 |F_X(u) - Φ_σ(u)| du`. -/
def rotarPseudoMoment3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (σ : ℝ) : ℝ :=
  ∫ u : ℝ, u ^ 2 * |cdfOf μ X u - gaussianVarCdf σ u|

/-- Random-index normalized third pseudo-moment `Λ_ν = 𝔼[B_ν^{-3} ∑_{j=1}^ν ρ_j^*]`. -/
def rotarLambdaRand {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (σSq : ℕ → ℝ) (ν : Ω → ℕ) : ℝ :=
  ∫ ω, (1 / (stdSum σSq (ν ω)) ^ 3) *
    (∑ j ∈ Finset.Icc 1 (ν ω), rotarPseudoMoment3 μ (X j) (Real.sqrt (σSq j))) ∂μ

/-- Random Lindeberg expectation `𝔼[B_ν^{-2} ∑_{j=1}^ν ∫_{|u| > ε B_ν} u^2 dF_j(u)]`. -/
def randomLindebergExpr {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (σSq : ℕ → ℝ) (ν : Ω → ℕ) (ε : ℝ) : ℝ :=
  ∫ ω, (1 / varianceSum σSq (ν ω)) *
    (∑ j ∈ Finset.Icc 1 (ν ω),
      (∫ ω' in {ω' : Ω | ε * stdSum σSq (ν ω) < |X j ω'|}, (X j ω') ^ 2 ∂μ)) ∂μ

/-- Septic Hermite smoothing cutoff `ψ_7 : ℝ → [0, 1]` used in Lemma 4. -/
def psi7Cutoff (u : ℝ) : ℝ :=
  if u ≤ 0 then 1
  else if 1 ≤ u then 0
  else 1 - 35 * u ^ 4 + 84 * u ^ 5 - 70 * u ^ 6 + 20 * u ^ 7

/-! ### Standing setup structure (Assumptions 1 and 2) -/

/-- Bundled standing assumptions for independent summands `(X_j)_{j ≥ 1}`, Gaussian comparison
sequence `(X_j^*)_{j ≥ 1}`, and independent positive integer-valued random indices `(ν_n)_{n ≥ 1}`. -/
structure RotarSetup (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  X : ℕ → Ω → ℝ
  X_measurable : ∀ j, Measurable (X j)
  X_indep : ProbabilityTheory.iIndepFun X μ
  X_memLp2 : ∀ j, 1 ≤ j → MemLp (X j) 2 μ
  X_mean_zero : ∀ j, 1 ≤ j → ∫ ω, X j ω ∂μ = 0
  X_var_pos : ∀ j, 1 ≤ j → 0 < ProbabilityTheory.variance (X j) μ
  stdSum_tendsto :
    Tendsto (fun m => stdSum (fun j => ProbabilityTheory.variance (X j) μ) m) atTop atTop
  XstarSeq : ℕ → Ω → ℝ
  XstarSeq_measurable : ∀ j, Measurable (XstarSeq j)
  XstarSeq_indep : ProbabilityTheory.iIndepFun XstarSeq μ
  XstarSeq_law : ∀ j, 1 ≤ j →
    ProbabilityTheory.HasLaw (XstarSeq j)
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (ProbabilityTheory.variance (X j) μ))) μ
  ν : ℕ → Ω → ℕ
  ν_measurable : ∀ n, Measurable (ν n)
  ν_pos : ∀ n ω, 1 ≤ ν n ω
  ν_indep_X : ∀ n, ProbabilityTheory.IndepFun (ν n) (fun ω j => X j ω) μ
  ν_indep_Xstar : ∀ n, ProbabilityTheory.IndepFun (ν n) (fun ω j => XstarSeq j ω) μ

/-- Variance sequence `σ_j^2 = Var(X_j)` associated with a `RotarSetup`. -/
def RotarSetup.σSq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (S : RotarSetup Ω μ) (j : ℕ) : ℝ :=
  ProbabilityTheory.variance (S.X j) μ

end Papers.Y2026RandomRotarTrotter
