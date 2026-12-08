import Papers.Y2026RandomRotarTrotter.Definitions
import Papers.Y2026RandomRotarTrotter.LindebergRotar
import Papers.Y2026RandomRotarTrotter.IBPTrotter
import Papers.Y2026RandomRotarTrotter.TrotterTelescoping
import Papers.Y2026RandomRotarTrotter.GaussianSmoothingW1
import Papers.Y2026RandomRotarTrotter.MainTheorems

/-!
# Tier 3 Formalization for: Trotter-Operator Proof and Convergence Rates for the Random Rotar Central Limit Theorem

Complete zero-`sorry` Lean 4 proofs of Lemmas 1–4 and Theorems 1–2 corresponding to
`papers/2026-random-rotar-trotter/manuscript/sections/03_main_results.tex`.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology NNReal ENNReal

namespace Papers.Y2026RandomRotarTrotter

/-- **Lemma 1** (`lem:rotar_global_bound`, single-variable bound): for any centered square-integrable
random variable `X` with positive variance `σ^2`,
`∫_ℝ |u| |F_X(u) - Φ_σ(u)| du ≤ σ^2`. -/
theorem rotar_global_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hXm : Measurable X)
    (hX2 : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (hvar : 0 < ProbabilityTheory.variance X μ) :
    ∫ u : ℝ, |u| * |cdfOf μ X u - gaussianVarCdf (Real.sqrt (ProbabilityTheory.variance X μ)) u| ≤
      ProbabilityTheory.variance X μ :=
  (rotar_global_bound_core μ X hXm hX2 hmean hvar).2

/-- **Lemma 1** (`lem:rotar_global_bound`, unit-interval bounds): under `RotarSetup`, the
deterministic and random-index Rotar characteristics all lie in `[0, 1]`. -/
theorem rotar_chars_unit_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : RotarSetup Ω μ) (m n : ℕ) (hm : 1 ≤ m)
    (hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    (0 ≤ rotarTruncated μ S.X S.σSq m ε ∧ rotarTruncated μ S.X S.σSq m ε ≤ 1) ∧
    (0 ≤ rotarKappa μ S.X S.σSq m ∧ rotarKappa μ S.X S.σSq m ≤ 1) ∧
    (0 ≤ rotarTruncatedRand μ S.X S.σSq (S.ν n) ε ∧
      rotarTruncatedRand μ S.X S.σSq (S.ν n) ε ≤ 1) ∧
    (0 ≤ rotarKappaRand μ S.X S.σSq (S.ν n) ∧
      rotarKappaRand μ S.X S.σSq (S.ν n) ≤ 1) :=
  rotar_chars_unit_bounds_proof μ S m n hm hn ε hε

/-- **Lemma 2** (`lem:equiv_char`): equivalence of `κ_{ν_n}^{rand} → 0` and the random Rotar
condition `∀ ε > 0, R_{ν_n}^{rand}(ε) → 0`, together with quantitative two-sided bounds for
`ε ∈ (0, 1]` and the implication from the random Lindeberg condition. -/
theorem rotar_char_equiv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : RotarSetup Ω μ) :
    (∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ε * rotarTruncated μ S.X S.σSq m ε ≤ rotarKappa μ S.X S.σSq m ∧
      rotarKappa μ S.X S.σSq m ≤ ε + rotarTruncated μ S.X S.σSq m ε) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ε * rotarTruncatedRand μ S.X S.σSq (S.ν n) ε ≤ rotarKappaRand μ S.X S.σSq (S.ν n) ∧
      rotarKappaRand μ S.X S.σSq (S.ν n) ≤ ε + rotarTruncatedRand μ S.X S.σSq (S.ν n) ε) ∧
    (Tendsto (fun n => rotarKappaRand μ S.X S.σSq (S.ν n)) atTop (𝓝 0) ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => rotarTruncatedRand μ S.X S.σSq (S.ν n) ε) atTop (𝓝 0)) ∧
    ((∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => randomLindebergExpr μ S.X S.σSq (S.ν n) ε) atTop (𝓝 0)) →
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => rotarTruncatedRand μ S.X S.σSq (S.ν n) ε) atTop (𝓝 0)) ∧
      Tendsto (fun n => rotarKappaRand μ S.X S.σSq (S.ν n)) atTop (𝓝 0)) := by
  have hrand := rotar_char_equiv_rand_core μ S
  refine ⟨fun m hm ε hε0 hε1 => (rotar_char_equiv_det_core μ S m hm hε0 hε1).2.2,
    fun n hn ε hε0 hε1 => (hrand.1 n hn ε hε0 hε1).2.2,
    hrand.2, ?_⟩
  intro hL
  have hR := random_lindeberg_implies_rotar μ S hL
  exact ⟨hR, hrand.2.mpr hR⟩

/-- **Lemma 3** (`lem:ibp_trotter`): integration-by-parts representation and single-summand Trotter
bounds on `C_B^2(ℝ)` and `C_B^3(ℝ)` for `Y = X / a` and `Y^* = X^* / a` (`a > 0`). -/
theorem trotter_ibp_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X Xstar : Ω → ℝ) (hXm : Measurable X)
    (hX2 : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (hvar : 0 < ProbabilityTheory.variance X μ)
    (hXstar : ProbabilityTheory.HasLaw Xstar
      (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (ProbabilityTheory.variance X μ))) μ)
    (a : ℝ) (ha : 0 < a) :
    let σSq := ProbabilityTheory.variance X μ
    let σ := Real.sqrt σSq
    let Y := fun ω => X ω / a
    let Ystar := fun ω => Xstar ω / a
    (∀ g : ℝ → ℝ, IsCBr 2 g → ∀ t : ℝ,
      trotterOp μ Y g t - trotterOp μ Ystar g t =
        - ∫ x : ℝ, (iteratedDeriv 1 g (t + x) - iteratedDeriv 1 g t - iteratedDeriv 2 g t * x) *
          (cdfOf μ Y x - cdfOf μ Ystar x)) ∧
    (∀ g : ℝ → ℝ, IsCBr 2 g → ∀ ε : ℝ, 0 < ε →
      trotterDist μ Y Ystar g ≤
        modCont (iteratedDeriv 2 g) ε * (σSq / a ^ 2) +
          (2 * supNorm (iteratedDeriv 1 g) / ε + supNorm (iteratedDeriv 2 g)) *
            (1 / a ^ 2) *
            (∫ u in {u : ℝ | ε * a < |u|}, |u| * |cdfOf μ X u - gaussianVarCdf σ u|)) ∧
    (∀ g : ℝ → ℝ, IsCBr 3 g →
      trotterDist μ Y Ystar g ≤
        max (2 * supNorm (iteratedDeriv 1 g) + supNorm (iteratedDeriv 2 g))
            ((1 / 2 : ℝ) * supNorm (iteratedDeriv 3 g)) *
          (1 / a ^ 2) *
          (∫ u : ℝ, |u| * min (|u| / a) 1 * |cdfOf μ X u - gaussianVarCdf σ u|)) ∧
    (Integrable (fun u : ℝ => u ^ 2 * |cdfOf μ X u - gaussianVarCdf σ u|) →
      ∀ g : ℝ → ℝ, IsCBr 3 g →
        trotterDist μ Y Ystar g ≤
          (1 / 2 : ℝ) * supNorm (iteratedDeriv 3 g) * (rotarPseudoMoment3 μ X σ / a ^ 3)) :=
  trotter_ibp_bound_proof μ X Xstar hXm hX2 hmean hvar hXstar a ha

/-- **Theorem 1** (`thm:trotter_rate`): pure Trotter-operator convergence rates for `S_{ν_n}/B_{ν_n}`
against `X^* ~ N(0, 1)` on `C_B^2(ℝ)` and `C_B^3(ℝ)`, and the random Rotar CLT without
characteristic functions. -/
theorem random_rotar_trotter_rate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : RotarSetup Ω μ) (Xstar : Ω → ℝ)
    (hXstar : ProbabilityTheory.HasLaw Xstar (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)) μ) :
    let W := fun n => normalizedRandomSum S.X S.σSq (S.ν n)
    (∀ n : ℕ, 1 ≤ n →
      (∀ f : ℝ → ℝ, IsCBr 2 f → ∀ ε : ℝ, 0 < ε →
        trotterDist μ (W n) Xstar f ≤
          modCont (iteratedDeriv 2 f) ε +
            (2 * supNorm (iteratedDeriv 1 f) / ε + supNorm (iteratedDeriv 2 f)) *
              rotarTruncatedRand μ S.X S.σSq (S.ν n) ε) ∧
      (∀ f : ℝ → ℝ, IsCBr 3 f →
        trotterDist μ (W n) Xstar f ≤
          max (2 * supNorm (iteratedDeriv 1 f) + supNorm (iteratedDeriv 2 f))
              ((1 / 2 : ℝ) * supNorm (iteratedDeriv 3 f)) *
            rotarKappaRand μ S.X S.σSq (S.ν n)) ∧
      ((∀ j : ℕ, 1 ≤ j →
          Integrable (fun u : ℝ => u ^ 2 * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u|)) →
        Integrable (fun ω => (1 / (stdSum S.σSq (S.ν n ω)) ^ 3) *
          (∑ j ∈ Finset.Icc 1 (S.ν n ω),
            rotarPseudoMoment3 μ (S.X j) (Real.sqrt (S.σSq j)))) μ →
        ∀ f : ℝ → ℝ, IsCBr 3 f →
          trotterDist μ (W n) Xstar f ≤
            (1 / 2 : ℝ) * supNorm (iteratedDeriv 3 f) *
              rotarLambdaRand μ S.X S.σSq (S.ν n))) ∧
    ((∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => rotarTruncatedRand μ S.X S.σSq (S.ν n) ε) atTop (𝓝 0)) →
      ConvergesInDist μ W Xstar) :=
  ⟨fun n hn => random_rotar_trotter_rate_quant μ S Xstar hXstar n hn,
    random_rotar_clt_proof μ S Xstar hXstar⟩

/-- **Lemma 4** (`lem:smoothing`): `ψ_7 ∈ C_B^3(ℝ)` derivative bounds, Trotter-to-Kolmogorov
smoothing inequality, and Trotter-to-`W_1` Gaussian convolution smoothing inequality. -/
theorem trotter_kolmogorov_smoothing {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Xstar : Ω → ℝ)
    (hXstar : ProbabilityTheory.HasLaw Xstar (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)) μ) :
    (IsCBr 3 psi7Cutoff ∧
      supNorm (iteratedDeriv 1 psi7Cutoff) = 35 / 16 ∧
      supNorm (iteratedDeriv 2 psi7Cutoff) < 7.514 ∧
      supNorm (iteratedDeriv 3 psi7Cutoff) = 105 / 2) ∧
    (∀ (W : Ω → ℝ), Measurable W → ∀ h : ℝ, 0 < h →
      kolmogorovDist μ W Xstar ≤
        trotterDist μ W Xstar (fun y => psi7Cutoff (y / h)) + h / Real.sqrt (2 * Real.pi)) ∧
    (∀ (W : Ω → ℝ), Integrable W μ → ∀ h : ℝ, 0 < h →
      wasserstein1Dist μ W Xstar ≤
        sSup {r : ℝ | ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
          r = |(∫ ω, (∫ ω', g (W ω + h * Xstar ω') ∂μ) ∂μ) -
               (∫ ω, (∫ ω', g (Xstar ω + h * Xstar ω') ∂μ) ∂μ)|} +
          2 * h * Real.sqrt (2 / Real.pi)) ∧
    (∀ (g : ℝ → ℝ), LipschitzWith 1 g → ∀ h : ℝ, 0 < h →
      let gh := fun y : ℝ => ∫ ω, g (y + h * Xstar ω) ∂μ
      ContDiff ℝ 3 gh ∧
      supNorm (iteratedDeriv 1 gh) ≤ 1 ∧
      supNorm (iteratedDeriv 2 gh) ≤ Real.sqrt (2 / Real.pi) / h ∧
      supNorm (iteratedDeriv 3 gh) ≤
        4 * Real.exp (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * h ^ 2)) :=
  ⟨psi7_isCBr_and_supNorms_core,
    fun W hWm _h hh => trotter_kolmogorov_smoothing_core μ Xstar hXstar W hWm hh,
    fun W hW _h hh => wasserstein1_smoothing_bound μ Xstar hXstar W hW hh,
    fun g hg _h hh => gaussConv_lip1_bounds μ Xstar hXstar g hg hh⟩

/-- **Theorem 2** (`thm:kolmogorov_wasserstein_rates`): explicit non-Fourier Kolmogorov and
`1`-Wasserstein convergence rates for `S_{ν_n} / B_{ν_n}`. -/
theorem random_rotar_kolmogorov_rate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : RotarSetup Ω μ) (Xstar : Ω → ℝ)
    (hXstar : ProbabilityTheory.HasLaw Xstar (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)) μ)
    (n : ℕ) (hn : 1 ≤ n) :
    let W := normalizedRandomSum S.X S.σSq (S.ν n)
    (kolmogorovDist μ W Xstar ≤
      4.12 * (rotarKappaRand μ S.X S.σSq (S.ν n)) ^ (1 / 4 : ℝ)) ∧
    (rotarKappaRand μ S.X S.σSq (S.ν n) ≤ 0.0034 →
      kolmogorovDist μ W Xstar ≤
        2.19 * (rotarKappaRand μ S.X S.σSq (S.ν n)) ^ (1 / 4 : ℝ)) ∧
    ((∀ j : ℕ, 1 ≤ j →
        Integrable (fun u : ℝ => u ^ 2 * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u|)) →
      Integrable (fun ω => (1 / (stdSum S.σSq (S.ν n ω)) ^ 3) *
        (∑ j ∈ Finset.Icc 1 (S.ν n ω),
          rotarPseudoMoment3 μ (S.X j) (Real.sqrt (S.σSq j)))) μ →
      kolmogorovDist μ W Xstar ≤
        2.00 * (rotarLambdaRand μ S.X S.σSq (S.ν n)) ^ (1 / 4 : ℝ) ∧
      wasserstein1Dist μ W Xstar ≤
        2.03 * (rotarLambdaRand μ S.X S.σSq (S.ν n)) ^ (1 / 3 : ℝ)) :=
  random_rotar_kolmogorov_rate_proof μ S Xstar hXstar n hn

/-- **Theorem 2 (Unconditional `1`-Wasserstein rate in `κ_ν^rand`)**:
explicit non-Fourier `1`-Wasserstein convergence rate without finite third-moment assumptions. -/
theorem random_rotar_wasserstein_kappa_rate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : RotarSetup Ω μ) (Xstar : Ω → ℝ)
    (hXstar : ProbabilityTheory.HasLaw Xstar (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)) μ)
    (n : ℕ) (hn : 1 ≤ n) :
    let W := normalizedRandomSum S.X S.σSq (S.ν n)
    (wasserstein1Dist μ W Xstar ≤
      2.79 * (rotarKappaRand μ S.X S.σSq (S.ν n)) ^ (1 / 3 : ℝ)) ∧
    (rotarKappaRand μ S.X S.σSq (S.ν n) ≤ 0.059 →
      wasserstein1Dist μ W Xstar ≤
        2.03 * (rotarKappaRand μ S.X S.σSq (S.ν n)) ^ (1 / 3 : ℝ)) :=
  wasserstein1_kappa_rate_proof μ S Xstar hXstar n hn

end Papers.Y2026RandomRotarTrotter
