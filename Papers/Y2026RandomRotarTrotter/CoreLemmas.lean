import Papers.Y2026RandomRotarTrotter.Definitions
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Tier 2 Core Lemmas for: Trotter-Operator Proof and Convergence Rates for the Random Rotar Central Limit Theorem

Selected high-risk technical lemmas, algebraic/analytic inequalities, and smoothing bounds proved
completely without `sorry`, each verified with `#print axioms`.

Every theorem in this file is self-contained with respect to `Statements.lean` (none depends on any
`sorry`-ed theorem), so `#print axioms` verifies reliance solely on standard Lean axioms.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace Papers.Y2026RandomRotarTrotter

/-! ### Section 1: Core of Lemma 1 (Second-moment tail identity & global Rotar L¹ bound) -/

/-- Layer-cake second-moment tail identity for a non-negative `L²` random variable:
`∫ u in (0, ∞), u * ℙ(Y > u) du = (1/2) * 𝔼[Y^2]`. -/
theorem nonneg_sq_eq_two_integral_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hYm : Measurable Y) (hYnn : ∀ ω, 0 ≤ Y ω)
    (hY2 : MemLp Y 2 μ) :
    IntegrableOn (fun t : ℝ => t * (μ {ω | t < Y ω}).toReal) (Ioi 0) volume ∧
      ∫ t in Ioi 0, t * (μ {ω | t < Y ω}).toReal = (1 / 2 : ℝ) * ∫ ω, Y ω ^ 2 ∂μ := by
  have h_layer := lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ hYnn) hYm.aemeasurable
    (by norm_num : (0 : ℝ) < 2)
  have hYsq_int : Integrable (fun ω => Y ω ^ 2) μ := hY2.integrable_sq
  have h_lhs :
      ∫⁻ ω, ENNReal.ofReal (Y ω ^ (2 : ℝ)) ∂μ = ENNReal.ofReal (∫ ω, Y ω ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hYsq_int (ae_of_all _ fun ω => sq_nonneg (Y ω))]
    congr 1 with ω
    rw [Real.rpow_two]
  have h_rhs_eq :
      ∫⁻ t in Ioi (0 : ℝ), μ {a | t < Y a} * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t * (μ {a | t < Y a}).toReal) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have hpow : t ^ ((2 : ℝ) - 1) = t := by norm_num
    rw [hpow]
    conv_lhs =>
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ _),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm]
  rw [h_lhs, h_rhs_eq] at h_layer
  have h_lint_lt_top :
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t * (μ {a | t < Y a}).toReal) < ⊤ := by
    by_contra h_top
    rw [not_lt, top_le_iff] at h_top
    rw [h_top, ENNReal.mul_top (by simp)] at h_layer
    exact ENNReal.ofReal_ne_top h_layer
  have h_meas_tail : Measurable (fun t : ℝ => (μ {a | t < Y a}).toReal) :=
    Measurable.ennreal_toReal
      (Antitone.measurable fun _ _ hst => measure_mono fun _ h => lt_of_le_of_lt hst h)
  have h_meas_prod : Measurable (fun t : ℝ => t * (μ {a | t < Y a}).toReal) :=
    measurable_id.mul h_meas_tail
  have h_nn_on : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ t * (μ {a | t < Y a}).toReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (le_of_lt ht) ENNReal.toReal_nonneg
  have h_intble : IntegrableOn (fun t : ℝ => t * (μ {a | t < Y a}).toReal) (Ioi 0) volume := by
    refine ⟨h_meas_prod.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h_enorm :
        ∫⁻ t in Ioi (0 : ℝ), ‖t * (μ {a | t < Y a}).toReal‖ₑ =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t * (μ {a | t < Y a}).toReal) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      rw [Real.eNorm_of_nonneg (mul_nonneg (le_of_lt ht) ENNReal.toReal_nonneg)]
    rw [h_enorm]
    exact h_lint_lt_top
  refine ⟨h_intble, ?_⟩
  have h_ofReal_rhs :
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), t * (μ {a | t < Y a}).toReal) =
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t * (μ {a | t < Y a}).toReal) :=
    ofReal_integral_eq_lintegral_ofReal h_intble h_nn_on
  have h_eq_ennreal :
      ENNReal.ofReal (∫ ω, Y ω ^ 2 ∂μ) =
        ENNReal.ofReal (2 * ∫ t in Ioi (0 : ℝ), t * (μ {a | t < Y a}).toReal) := by
    rw [ENNReal.ofReal_mul (by norm_num), h_ofReal_rhs]
    exact h_layer
  have h_int_eq :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun ω => sq_nonneg (Y ω))
      (mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioi fun t ht =>
        mul_nonneg (le_of_lt ht) ENNReal.toReal_nonneg))).1 h_eq_ennreal
  linarith

/-- Normal PDF coincidence: `normalPdf u = ProbabilityTheory.gaussianPDFReal 0 1 u`. -/
lemma normalPdf_eq_gaussianPDFReal (u : ℝ) :
    normalPdf u = ProbabilityTheory.gaussianPDFReal 0 1 u := by
  simp only [normalPdf, ProbabilityTheory.gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
  rw [div_eq_inv_mul, mul_comm]

/-- Scaled Gaussian CDF `gaussianVarCdf σ u` equals the measure of `Iic u` under `gaussianReal 0 ⟨σ^2, _⟩`. -/
lemma gaussianVarCdf_eq_gaussianReal_toReal {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    gaussianVarCdf σ u =
      (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ (Iic u)).toReal := by
  have hv1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have h_map :
      ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ =
        (ProbabilityTheory.gaussianReal 0 1).map (fun x => σ * x) := by
    have h0 := (ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) σ).symm
    simp only [mul_zero, mul_one] at h0
    exact h0
  rw [h_map, Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hpre : (fun x : ℝ => σ * x) ⁻¹' Iic u = Iic (u / σ) := by
    ext x
    simp only [mem_preimage, mem_Iic]
    rw [mul_comm σ x, ← le_div_iff₀ hσ]
  rw [hpre, ProbabilityTheory.gaussianReal_apply_eq_integral 0 hv1 (Iic (u / σ))]
  rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ =>
    ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)]
  simp only [gaussianVarCdf, normalCdf]
  exact setIntegral_congr_fun measurableSet_Iic fun x _ => normalPdf_eq_gaussianPDFReal x

/-- **Tier 2 Proof of Lemma 1** (`lem:rotar_global_bound`, single-variable bound):
for any centered square-integrable `X` with `Var[X; μ] > 0`,
`∫ u : ℝ, |u| * |F_X(u) - Φ_σ(u)| ≤ Var[X; μ]`. -/
theorem rotar_global_bound_core {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hXm : Measurable X)
    (hX2 : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (hvar : 0 < ProbabilityTheory.variance X μ) :
    Integrable (fun u : ℝ =>
      |u| * |cdfOf μ X u - gaussianVarCdf (Real.sqrt (ProbabilityTheory.variance X μ)) u|) ∧
    ∫ u : ℝ, |u| * |cdfOf μ X u - gaussianVarCdf (Real.sqrt (ProbabilityTheory.variance X μ)) u| ≤
      ProbabilityTheory.variance X μ := by
  set σSq : ℝ := ProbabilityTheory.variance X μ
  set σ : ℝ := Real.sqrt σSq
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  let νG : Measure ℝ := ProbabilityTheory.gaussianReal 0 ⟨σSq, hvar.le⟩
  haveI : IsProbabilityMeasure νG :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨σSq, hvar.le⟩
  have hv_eq : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = ⟨σSq, hvar.le⟩ := by
    ext; exact Real.sq_sqrt hvar.le
  have hΦ : ∀ u : ℝ, gaussianVarCdf σ u = (νG (Iic u)).toReal := by
    intro u
    rw [gaussianVarCdf_eq_gaussianReal_toReal hσ_pos u, hv_eq]
  let Xpos : Ω → ℝ := fun ω => max (X ω) 0
  let Xneg : Ω → ℝ := fun ω => max (-X ω) 0
  have hXpos_m : Measurable Xpos := hXm.max measurable_const
  have hXneg_m : Measurable Xneg := hXm.neg.max measurable_const
  have hXpos_2 : MemLp Xpos 2 μ := by
    refine hX2.mono hXpos_m.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [Xpos]
    rcases le_total (X ω) 0 with h | h
    · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
    · rw [max_eq_left h, abs_of_nonneg h]
  have hXneg_2 : MemLp Xneg 2 μ := by
    refine hX2.mono hXneg_m.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [Xneg]
    rcases le_total (X ω) 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h), abs_of_nonneg (neg_nonneg.mpr h), abs_of_nonpos h]
    · rw [max_eq_right (neg_nonpos.mpr h), abs_zero]; exact abs_nonneg _
  have h_sq_X : ∀ ω, Xpos ω ^ 2 + Xneg ω ^ 2 = X ω ^ 2 := fun ω => by
    dsimp [Xpos, Xneg]
    rcases le_total (X ω) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have h_tail_Xpos := nonneg_sq_eq_two_integral_tail μ Xpos hXpos_m (fun ω => le_max_right _ _) hXpos_2
  have h_tail_Xneg := nonneg_sq_eq_two_integral_tail μ Xneg hXneg_m (fun ω => le_max_right _ _) hXneg_2
  let Gpos : ℝ → ℝ := fun x => max x 0
  let Gneg : ℝ → ℝ := fun x => max (-x) 0
  have hG2 : MemLp (id : ℝ → ℝ) 2 νG :=
    ProbabilityTheory.memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hGpos_2 : MemLp Gpos 2 νG := by
    refine hG2.mono (measurable_id.max measurable_const).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [Gpos, id_eq]
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
    · rw [max_eq_left h, abs_of_nonneg h]
  have hGneg_2 : MemLp Gneg 2 νG := by
    refine hG2.mono (measurable_id.neg.max measurable_const).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [Gneg, id_eq]
    rcases le_total x 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h), abs_of_nonneg (neg_nonneg.mpr h), abs_of_nonpos h]
    · rw [max_eq_right (neg_nonpos.mpr h), abs_zero]; exact abs_nonneg _
  have h_tail_Gpos := nonneg_sq_eq_two_integral_tail νG Gpos
    (measurable_id.max measurable_const) (fun x => le_max_right _ _) hGpos_2
  have h_tail_Gneg := nonneg_sq_eq_two_integral_tail νG Gneg
    (measurable_id.neg.max measurable_const) (fun x => le_max_right _ _) hGneg_2
  have h_sq_G : ∀ x : ℝ, Gpos x ^ 2 + Gneg x ^ 2 = x ^ 2 := fun x => by
    dsimp [Gpos, Gneg]
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have h_pos_set_X : ∀ u > 0, (1 - cdfOf μ X u) = (μ {ω | u < Xpos ω}).toReal := by
    intro u hu
    have hcomp : {ω | u < X ω} = {ω | X ω ≤ u}ᶜ := by ext ω; simp
    have hpos_set : {ω | u < Xpos ω} = {ω | u < X ω} := by
      ext ω
      simp only [mem_ofPred_eq, Xpos, lt_sup_iff]
      exact ⟨fun h => h.resolve_right (not_lt.mpr hu.le), Or.inl⟩
    rw [hpos_set, hcomp, cdfOf, measure_compl (measurableSet_le hXm measurable_const) (measure_ne_top μ _),
      measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
  have h_pos_set_G : ∀ u > 0, (1 - (νG (Iic u)).toReal) = (νG {x | u < Gpos x}).toReal := by
    intro u hu
    have hcomp : {x : ℝ | u < x} = (Iic u)ᶜ := by ext x; simp
    have hpos_set : {x : ℝ | u < Gpos x} = {x : ℝ | u < x} := by
      ext x
      simp only [mem_ofPred_eq, Gpos, lt_sup_iff]
      exact ⟨fun h => h.resolve_right (not_lt.mpr hu.le), Or.inl⟩
    rw [hpos_set, hcomp, measure_compl measurableSet_Iic (measure_ne_top νG _),
      measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
  have h_neg_ae_X :
      (fun v : ℝ => v * cdfOf μ X (-v)) =ᵐ[volume.restrict (Ioi 0)]
        (fun v : ℝ => v * (μ {ω | v < Xneg ω}).toReal) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      meas_le_ae_eq_meas_lt μ (volume.restrict (Ioi 0)) Xneg] with v hv hmeas
    have hv_pos : 0 < v := hv
    have hset : {ω | X ω ≤ -v} = {ω | v ≤ Xneg ω} := by
      ext ω
      simp only [mem_ofPred_eq, Xneg, le_sup_iff, le_neg]
      exact ⟨Or.inl, fun h => h.resolve_right (not_le.mpr hv_pos)⟩
    rw [cdfOf, hset, hmeas]
  have h_neg_ae_G :
      (fun v : ℝ => v * (νG (Iic (-v))).toReal) =ᵐ[volume.restrict (Ioi 0)]
        (fun v : ℝ => v * (νG {x | v < Gneg x}).toReal) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      meas_le_ae_eq_meas_lt νG (volume.restrict (Ioi 0)) Gneg] with v hv hmeas
    have hv_pos : 0 < v := hv
    have hset : Iic (-v) = {x : ℝ | v ≤ Gneg x} := by
      ext x
      simp only [mem_Iic, mem_ofPred_eq, Gneg, le_sup_iff, le_neg]
      exact ⟨Or.inl, fun h => h.resolve_right (not_le.mpr hv_pos)⟩
    rw [hset, hmeas]
  set f : ℝ → ℝ := fun u => |u| * |cdfOf μ X u - gaussianVarCdf σ u|
  set gPos : ℝ → ℝ := fun u => u * (μ {ω | u < Xpos ω}).toReal + u * (νG {x | u < Gpos x}).toReal
  set gNeg : ℝ → ℝ := fun v => v * (μ {ω | v < Xneg ω}).toReal + v * (νG {x | v < Gneg x}).toReal
  have hgPos_int : IntegrableOn gPos (Ioi 0) volume := h_tail_Xpos.1.add h_tail_Gpos.1
  have hgNeg_int : IntegrableOn gNeg (Ioi 0) volume := h_tail_Xneg.1.add h_tail_Gneg.1
  have hf_meas : Measurable f := by
    have hFX : Measurable (cdfOf μ X) :=
      Measurable.ennreal_toReal
        (Monotone.measurable fun _ _ hst => measure_mono fun _ h => le_trans h hst)
    have hFG : Measurable (gaussianVarCdf σ) := by
      have h_eq : gaussianVarCdf σ = fun u => (νG (Iic u)).toReal := funext hΦ
      rw [h_eq]
      exact Measurable.ennreal_toReal
        (Monotone.measurable fun _ _ hst => measure_mono fun _ h => le_trans h hst)
    exact continuous_abs.measurable.mul (continuous_abs.measurable.comp (hFX.sub hFG))
  have hf_pos_ae : ∀ᵐ u ∂volume.restrict (Ioi 0), f u ≤ gPos u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    have hdiff : |cdfOf μ X u - gaussianVarCdf σ u| ≤
        (1 - cdfOf μ X u) + (1 - gaussianVarCdf σ u) := by
      have h1 : cdfOf μ X u ≤ 1 := by
        rw [cdfOf, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top (measure_mono (subset_univ _) |>.trans_eq measure_univ)
      have h2 : gaussianVarCdf σ u ≤ 1 := by
        rw [hΦ u, ← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top (measure_mono (subset_univ _) |>.trans_eq measure_univ)
      have hsub : cdfOf μ X u - gaussianVarCdf σ u = (1 - gaussianVarCdf σ u) - (1 - cdfOf μ X u) := by
        ring
      rw [hsub]
      calc |(1 - gaussianVarCdf σ u) - (1 - cdfOf μ X u)|
          ≤ |1 - gaussianVarCdf σ u| + |1 - cdfOf μ X u| := abs_sub _ _
        _ = (1 - gaussianVarCdf σ u) + (1 - cdfOf μ X u) := by
            rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg (sub_nonneg.mpr h1)]
        _ = (1 - cdfOf μ X u) + (1 - gaussianVarCdf σ u) := add_comm _ _
    dsimp [f, gPos]
    rw [abs_of_pos hu_pos]
    calc u * |cdfOf μ X u - gaussianVarCdf σ u|
        ≤ u * ((1 - cdfOf μ X u) + (1 - gaussianVarCdf σ u)) :=
          mul_le_mul_of_nonneg_left hdiff hu_pos.le
      _ = u * (μ {ω | u < Xpos ω}).toReal + u * (νG {x | u < Gpos x}).toReal := by
          rw [h_pos_set_X u hu_pos, hΦ u, h_pos_set_G u hu_pos]; ring
  have hf_neg_ae : ∀ᵐ v ∂volume.restrict (Ioi 0), f (-v) ≤ gNeg v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, h_neg_ae_X, h_neg_ae_G] with v hv hXeq hGeq
    have hv_pos : 0 < v := hv
    have h1 : 0 ≤ cdfOf μ X (-v) := ENNReal.toReal_nonneg
    have h2 : 0 ≤ (νG (Iic (-v))).toReal := ENNReal.toReal_nonneg
    dsimp [f, gNeg]
    rw [abs_neg, abs_of_pos hv_pos, hΦ (-v)]
    calc v * |cdfOf μ X (-v) - (νG (Iic (-v))).toReal|
        ≤ v * (cdfOf μ X (-v) + (νG (Iic (-v))).toReal) := by
          refine mul_le_mul_of_nonneg_left ?_ hv_pos.le
          calc |cdfOf μ X (-v) - (νG (Iic (-v))).toReal|
              ≤ |cdfOf μ X (-v)| + |(νG (Iic (-v))).toReal| := abs_sub _ _
            _ = cdfOf μ X (-v) + (νG (Iic (-v))).toReal := by
                rw [abs_of_nonneg h1, abs_of_nonneg h2]
      _ = v * cdfOf μ X (-v) + v * (νG (Iic (-v))).toReal := by ring
      _ = v * (μ {ω | v < Xneg ω}).toReal + v * (νG {x | v < Gneg x}).toReal := by
          rw [hXeq, hGeq]
  have hf_int_pos : IntegrableOn f (Ioi 0) volume :=
    hgPos_int.mono' hf_meas.aestronglyMeasurable (by
      filter_upwards [hf_pos_ae] with u hu
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact hu)
  have hf_neg_refl_int : IntegrableOn (fun v => f (-v)) (Ioi 0) volume :=
    hgNeg_int.mono' (hf_meas.comp measurable_neg).aestronglyMeasurable (by
      filter_upwards [hf_neg_ae] with v hv
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact hv)
  have h_ind_neg :
      (fun v : ℝ => (Iio (0 : ℝ)).indicator f (-v)) = (Ioi (0 : ℝ)).indicator (fun v => f (-v)) := by
    ext v
    by_cases hv : 0 < v
    · have hv' : -v < 0 := neg_lt_zero.mpr hv
      simp [hv, hv']
    · have hv' : ¬ (-v < 0) := by linarith
      simp [hv, hv']
  have hf_int_iio : IntegrableOn f (Iio 0) volume := by
    have hpre_iio : (Homeomorph.neg ℝ) ⁻¹' Iio (0 : ℝ) = Ioi 0 := by
      ext v; simp [neg_lt_zero]
    have hcomp_int : IntegrableOn (f ∘ Homeomorph.neg ℝ) (Homeomorph.neg ℝ ⁻¹' Iio (0 : ℝ)) volume := by
      rw [hpre_iio]
      exact hf_neg_refl_int
    exact ((MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg volume)
      (Homeomorph.neg ℝ).measurableEmbedding (s := Iio (0 : ℝ))).1 hcomp_int)
  have hf_int_iic : IntegrableOn f (Iic 0) volume := by
    rw [← Iio_union_right, integrableOn_union]
    exact ⟨hf_int_iio, integrableOn_singleton (hx := by simp)⟩
  have h_iic_eq_iio : ∫ u in Iic (0 : ℝ), f u = ∫ u in Iio (0 : ℝ), f u :=
    integral_Iic_eq_integral_Iio
  have h_iio_eq_neg : ∫ u in Iio (0 : ℝ), f u = ∫ v in Ioi (0 : ℝ), f (-v) := by
    rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
      ← h_ind_neg, integral_neg_eq_self]
  have hf_int_all : Integrable f volume := by
    have hu : (univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi).symm
    rw [← integrableOn_univ, hu, integrableOn_union]
    exact ⟨hf_int_iic, hf_int_pos⟩
  have h_split : ∫ u : ℝ, f u = (∫ u in Iic (0 : ℝ), f u) + ∫ u in Ioi (0 : ℝ), f u := by
    rw [← compl_Iic, ← integral_add_compl measurableSet_Iic hf_int_all]
  have h_pos_bound : ∫ u in Ioi (0 : ℝ), f u ≤ ∫ u in Ioi (0 : ℝ), gPos u :=
    integral_mono_ae hf_int_pos hgPos_int hf_pos_ae
  have h_neg_bound : ∫ v in Ioi (0 : ℝ), f (-v) ≤ ∫ v in Ioi (0 : ℝ), gNeg v :=
    integral_mono_ae hf_neg_refl_int hgNeg_int hf_neg_ae
  have h_sum_pos :
      ∫ u in Ioi (0 : ℝ), gPos u =
        (1 / 2 : ℝ) * ∫ ω, Xpos ω ^ 2 ∂μ + (1 / 2 : ℝ) * ∫ x, Gpos x ^ 2 ∂νG := by
    dsimp [gPos]
    rw [integral_add h_tail_Xpos.1 h_tail_Gpos.1, h_tail_Xpos.2, h_tail_Gpos.2]
  have h_sum_neg :
      ∫ v in Ioi (0 : ℝ), gNeg v =
        (1 / 2 : ℝ) * ∫ ω, Xneg ω ^ 2 ∂μ + (1 / 2 : ℝ) * ∫ x, Gneg x ^ 2 ∂νG := by
    dsimp [gNeg]
    rw [integral_add h_tail_Xneg.1 h_tail_Gneg.1, h_tail_Xneg.2, h_tail_Gneg.2]
  have h_int_X : ∫ ω, X ω ^ 2 ∂μ = σSq := by
    have := ProbabilityTheory.variance_of_integral_eq_zero hXm.aemeasurable hmean
    exact this.symm
  have h_int_G : ∫ x, x ^ 2 ∂νG = σSq := by
    have hmeanG : ∫ x : ℝ, id x ∂νG = 0 := ProbabilityTheory.integral_id_gaussianReal
    have hvarG := ProbabilityTheory.variance_of_integral_eq_zero measurable_id.aemeasurable hmeanG
    have hvarG' : ProbabilityTheory.variance (id : ℝ → ℝ) νG = (⟨σSq, hvar.le⟩ : ℝ≥0) :=
      ProbabilityTheory.variance_id_gaussianReal
    rw [hvarG'] at hvarG
    simpa [id_eq] using hvarG.symm
  have h_X_combine :
      ∫ ω, Xpos ω ^ 2 ∂μ + ∫ ω, Xneg ω ^ 2 ∂μ = ∫ ω, X ω ^ 2 ∂μ := by
    rw [← integral_add hXpos_2.integrable_sq hXneg_2.integrable_sq]
    exact integral_congr_ae (ae_of_all _ h_sq_X)
  have h_G_combine :
      ∫ x, Gpos x ^ 2 ∂νG + ∫ x, Gneg x ^ 2 ∂νG = ∫ x, x ^ 2 ∂νG := by
    rw [← integral_add hGpos_2.integrable_sq hGneg_2.integrable_sq]
    exact integral_congr_ae (ae_of_all _ h_sq_G)
  refine ⟨hf_int_all, ?_⟩
  calc ∫ u : ℝ, f u
      = (∫ v in Ioi (0 : ℝ), f (-v)) + ∫ u in Ioi (0 : ℝ), f u := by
        rw [h_split, h_iic_eq_iio, h_iio_eq_neg]
    _ ≤ (∫ v in Ioi (0 : ℝ), gNeg v) + ∫ u in Ioi (0 : ℝ), gPos u :=
        add_le_add h_neg_bound h_pos_bound
    _ = (1 / 2 : ℝ) * (∫ ω, Xpos ω ^ 2 ∂μ + ∫ ω, Xneg ω ^ 2 ∂μ) +
        (1 / 2 : ℝ) * (∫ x, Gpos x ^ 2 ∂νG + ∫ x, Gneg x ^ 2 ∂νG) := by
        rw [h_sum_neg, h_sum_pos]; ring
    _ = (1 / 2 : ℝ) * σSq + (1 / 2 : ℝ) * σSq := by
        rw [h_X_combine, h_G_combine, h_int_X, h_int_G]
    _ = σSq := by ring

#print axioms rotar_global_bound_core

/-! ### Section 2: Core of Lemma 2 (Kernel bounds & deterministic/random Rotar equivalence) -/

/-- Pointwise comparison between the truncated Rotar indicator kernel and the smooth minimum kernel
`min (|u| / B) 1` for `B > 0` and `ε ∈ (0, 1]`. -/
theorem rotar_kernel_two_sided {B ε u : ℝ} (hB : 0 < B) (_hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (if ε * B < |u| then ε else 0) ≤ min (|u| / B) 1 ∧
      min (|u| / B) 1 ≤ (if |u| ≤ ε * B then ε else 1) := by
  constructor
  · by_cases h : ε * B < |u|
    · simp only [h, ↓reduceIte, le_min_iff, hε1, and_true]
      exact (le_div_iff₀ hB).mpr h.le
    · simp only [h, ↓reduceIte, le_min_iff, zero_le_one, and_true]
      exact div_nonneg (abs_nonneg u) hB.le
  · by_cases h : |u| ≤ ε * B
    · simp only [h, ↓reduceIte]
      exact min_le_of_left_le ((div_le_iff₀ hB).mpr h)
    · simp only [h, ↓reduceIte]
      exact min_le_right _ _

/-- Deterministic two-sided equivalence and `[0, 1]` bounds (`Lemma 1 & Lemma 2`) under `RotarSetup`. -/
theorem rotar_char_equiv_det_core {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : RotarSetup Ω μ) (m : ℕ) (hm : 1 ≤ m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (0 ≤ rotarTruncated μ S.X S.σSq m ε ∧ rotarTruncated μ S.X S.σSq m ε ≤ 1) ∧
    (0 ≤ rotarKappa μ S.X S.σSq m ∧ rotarKappa μ S.X S.σSq m ≤ 1) ∧
    (ε * rotarTruncated μ S.X S.σSq m ε ≤ rotarKappa μ S.X S.σSq m ∧
      rotarKappa μ S.X S.σSq m ≤ ε + rotarTruncated μ S.X S.σSq m ε) := by
  have hσj_pos : ∀ j ∈ Finset.Icc 1 m, 0 < S.σSq j := fun j hj =>
    S.X_var_pos j (Finset.mem_Icc.mp hj).1
  have hBm2_pos : 0 < varianceSum S.σSq m := by
    rw [varianceSum]
    exact Finset.sum_pos (fun j hj => hσj_pos j hj) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  have hBm_pos : 0 < stdSum S.σSq m := Real.sqrt_pos.mpr hBm2_pos
  have h_global : ∀ j ∈ Finset.Icc 1 m,
      Integrable (fun u : ℝ => |u| * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u|) ∧
      ∫ u : ℝ, |u| * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u| ≤ S.σSq j := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    exact rotar_global_bound_core μ (S.X j) (S.X_measurable j) (S.X_memLp2 j hj1)
      (S.X_mean_zero j hj1) (S.X_var_pos j hj1)
  let Aset : Set ℝ := {u : ℝ | ε * stdSum S.σSq m < |u|}
  have hAset_meas : MeasurableSet Aset :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have h_trunc_term : ∀ j ∈ Finset.Icc 1 m,
      0 ≤ (∫ u in Aset, |u| * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u|) ∧
      (∫ u in Aset, |u| * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u|) ≤ S.σSq j := by
    intro j hj
    have hgj := h_global j hj
    refine ⟨setIntegral_nonneg hAset_meas fun u _ => mul_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
    exact le_trans (setIntegral_le_integral hgj.1
      (ae_of_all _ fun u => mul_nonneg (abs_nonneg _) (abs_nonneg _))) hgj.2
  have h_kappa_term : ∀ j ∈ Finset.Icc 1 m,
      let f_j := fun u : ℝ => |u| * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u|
      let k_j := fun u : ℝ => |u| * min (|u| / stdSum S.σSq m) 1 *
          |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u|
      Integrable k_j ∧
      0 ≤ ∫ u : ℝ, k_j u ∧
      ∫ u : ℝ, k_j u ≤ S.σSq j ∧
      ε * (∫ u in Aset, f_j u) ≤ ∫ u : ℝ, k_j u ∧
      ∫ u : ℝ, k_j u ≤ ε * S.σSq j + ∫ u in Aset, f_j u := by
    intro j hj f_j k_j
    have hgj := h_global j hj
    have hk_eq : ∀ u : ℝ, k_j u = min (|u| / stdSum S.σSq m) 1 * f_j u := fun u => by
      dsimp [k_j, f_j]; ring
    have hk_aem : AEStronglyMeasurable k_j volume := by
      have : (fun u : ℝ => min (|u| / stdSum S.σSq m) 1 * f_j u) = k_j := by
        ext u; exact (hk_eq u).symm
      rw [← this]
      exact (Measurable.aestronglyMeasurable
        ((continuous_abs.measurable.div_const _).min measurable_const)).mul
        hgj.1.aestronglyMeasurable
    have hk_nn : ∀ u : ℝ, 0 ≤ k_j u := fun u => by
      rw [hk_eq u]
      refine mul_nonneg (le_min (div_nonneg (abs_nonneg _) hBm_pos.le) zero_le_one)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have hk_le_fj : ∀ u : ℝ, k_j u ≤ f_j u := fun u => by
      rw [hk_eq u]
      exact mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (min_le_right _ _)
    have hk_int : Integrable k_j volume :=
      hgj.1.mono' hk_aem (ae_of_all _ fun u => by
        rw [Real.norm_of_nonneg (hk_nn u)]
        exact hk_le_fj u)
    have hk_split : ∫ u : ℝ, k_j u = (∫ u in Aset, k_j u) + ∫ u in Asetᶜ, k_j u :=
      (integral_add_compl hAset_meas hk_int).symm
    have h_lower_A : ε * (∫ u in Aset, f_j u) ≤ ∫ u in Aset, k_j u := by
      rw [← integral_const_mul]
      refine integral_mono_of_nonneg
        (ae_of_all _ fun u => mul_nonneg hε0.le (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
        hk_int.restrict ?_
      filter_upwards [ae_restrict_mem hAset_meas] with u hu
      have hker := (rotar_kernel_two_sided (u := u) hBm_pos hε0 hε1).1
      have hif : (if ε * stdSum S.σSq m < |u| then ε else 0) = ε := if_pos hu
      rw [hif] at hker
      rw [hk_eq u]
      exact mul_le_mul_of_nonneg_right hker (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    have h_upper_A : ∫ u in Aset, k_j u ≤ ∫ u in Aset, f_j u :=
      integral_mono_of_nonneg (ae_of_all _ fun u => hk_nn u) hgj.1.restrict
        (ae_of_all _ hk_le_fj)
    have h_upper_Ac : ∫ u in Asetᶜ, k_j u ≤ ε * S.σSq j := by
      have h_pt : ∀ᵐ u ∂volume.restrict Asetᶜ, k_j u ≤ ε * f_j u := by
        filter_upwards [ae_restrict_mem hAset_meas.compl] with u hu
        have hu_le : |u| ≤ ε * stdSum S.σSq m := not_lt.mp hu
        have hker := (rotar_kernel_two_sided (u := u) hBm_pos hε0 hε1).2
        rw [if_pos hu_le] at hker
        rw [hk_eq u]
        exact mul_le_mul_of_nonneg_right hker (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      calc ∫ u in Asetᶜ, k_j u
          ≤ ∫ u in Asetᶜ, ε * f_j u :=
            integral_mono_ae hk_int.restrict (hgj.1.restrict.const_mul ε) h_pt
        _ = ε * ∫ u in Asetᶜ, f_j u := integral_const_mul ε _
        _ ≤ ε * ∫ u : ℝ, f_j u := mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hgj.1 (ae_of_all _ fun u =>
              mul_nonneg (abs_nonneg _) (abs_nonneg _))) hε0.le
        _ ≤ ε * S.σSq j := mul_le_mul_of_nonneg_left hgj.2 hε0.le
    refine ⟨hk_int, integral_nonneg hk_nn,
      le_trans (integral_mono hk_int hgj.1 hk_le_fj) hgj.2, ?_, ?_⟩
    · have hc_nn : 0 ≤ ∫ u in Asetᶜ, k_j u := setIntegral_nonneg hAset_meas.compl fun u _ => hk_nn u
      linarith [hk_split]
    · linarith [hk_split]
  have hBm2_eq : varianceSum S.σSq m = ∑ j ∈ Finset.Icc 1 m, S.σSq j := rfl
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine mul_nonneg (div_nonneg zero_le_one hBm2_pos.le) ?_
    exact Finset.sum_nonneg fun j hj => (h_trunc_term j hj).1
  · rw [rotarTruncated]
    have hsum : ∑ j ∈ Finset.Icc 1 m, ∫ u in Aset,
        |u| * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u| ≤
        varianceSum S.σSq m :=
      Finset.sum_le_sum fun j hj => (h_trunc_term j hj).2
    calc (1 / varianceSum S.σSq m) * _ ≤ (1 / varianceSum S.σSq m) * varianceSum S.σSq m :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hBm2_pos.le)
      _ = 1 := one_div_mul_cancel hBm2_pos.ne'
  · refine mul_nonneg (div_nonneg zero_le_one hBm2_pos.le) ?_
    exact Finset.sum_nonneg fun j hj => (h_kappa_term j hj).2.1
  · rw [rotarKappa]
    have hsum : ∑ j ∈ Finset.Icc 1 m, ∫ u : ℝ,
        |u| * min (|u| / stdSum S.σSq m) 1 *
          |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u| ≤
        varianceSum S.σSq m :=
      Finset.sum_le_sum fun j hj => (h_kappa_term j hj).2.2.1
    calc (1 / varianceSum S.σSq m) * _ ≤ (1 / varianceSum S.σSq m) * varianceSum S.σSq m :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hBm2_pos.le)
      _ = 1 := one_div_mul_cancel hBm2_pos.ne'
  · rw [rotarTruncated, rotarKappa]
    have hsum : ε * ∑ j ∈ Finset.Icc 1 m, ∫ u in Aset,
        |u| * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u| ≤
        ∑ j ∈ Finset.Icc 1 m, ∫ u : ℝ, |u| * min (|u| / stdSum S.σSq m) 1 *
          |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u| := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => (h_kappa_term j hj).2.2.2.1
    calc ε * ((1 / varianceSum S.σSq m) * _)
        = (1 / varianceSum S.σSq m) * (ε * _) := by ring
      _ ≤ (1 / varianceSum S.σSq m) * _ :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hBm2_pos.le)
  · rw [rotarTruncated, rotarKappa]
    have hsum : ∑ j ∈ Finset.Icc 1 m, ∫ u : ℝ, |u| * min (|u| / stdSum S.σSq m) 1 *
        |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u| ≤
        ε * varianceSum S.σSq m + ∑ j ∈ Finset.Icc 1 m, ∫ u in Aset,
          |u| * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u| := by
      calc _ ≤ ∑ j ∈ Finset.Icc 1 m, (ε * S.σSq j + ∫ u in Aset,
              |u| * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u|) :=
            Finset.sum_le_sum fun j hj => (h_kappa_term j hj).2.2.2.2
        _ = ε * varianceSum S.σSq m + _ := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    calc (1 / varianceSum S.σSq m) * _
        ≤ (1 / varianceSum S.σSq m) * (ε * varianceSum S.σSq m + _) :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hBm2_pos.le)
      _ = ε + (1 / varianceSum S.σSq m) * _ := by
          rw [mul_add, ← mul_assoc, mul_comm (1 / varianceSum S.σSq m) ε, mul_assoc,
            one_div_mul_cancel hBm2_pos.ne', mul_one]

/-- Random-index quantitative two-sided equivalence and `[0, 1]` bounds (`Lemma 1 & Lemma 2`),
plus the equivalence `κ_{ν_n}^{rand} → 0 ↔ ∀ ε > 0, R_{ν_n}^{rand}(ε) → 0`. -/
theorem rotar_char_equiv_rand_core {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : RotarSetup Ω μ) :
    (∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (0 ≤ rotarTruncatedRand μ S.X S.σSq (S.ν n) ε ∧
        rotarTruncatedRand μ S.X S.σSq (S.ν n) ε ≤ 1) ∧
      (0 ≤ rotarKappaRand μ S.X S.σSq (S.ν n) ∧
        rotarKappaRand μ S.X S.σSq (S.ν n) ≤ 1) ∧
      (ε * rotarTruncatedRand μ S.X S.σSq (S.ν n) ε ≤
        rotarKappaRand μ S.X S.σSq (S.ν n) ∧
        rotarKappaRand μ S.X S.σSq (S.ν n) ≤
          ε + rotarTruncatedRand μ S.X S.σSq (S.ν n) ε)) ∧
    (Tendsto (fun n => rotarKappaRand μ S.X S.σSq (S.ν n)) atTop (𝓝 0) ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n => rotarTruncatedRand μ S.X S.σSq (S.ν n) ε) atTop (𝓝 0)) := by
  have h_pt_bounds : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (Integrable (fun ω => rotarTruncated μ S.X S.σSq (S.ν n ω) ε) μ ∧
        Integrable (fun ω => rotarKappa μ S.X S.σSq (S.ν n ω)) μ) ∧
      (0 ≤ rotarTruncatedRand μ S.X S.σSq (S.ν n) ε ∧
        rotarTruncatedRand μ S.X S.σSq (S.ν n) ε ≤ 1) ∧
      (0 ≤ rotarKappaRand μ S.X S.σSq (S.ν n) ∧
        rotarKappaRand μ S.X S.σSq (S.ν n) ≤ 1) ∧
      (ε * rotarTruncatedRand μ S.X S.σSq (S.ν n) ε ≤
        rotarKappaRand μ S.X S.σSq (S.ν n) ∧
        rotarKappaRand μ S.X S.σSq (S.ν n) ≤
          ε + rotarTruncatedRand μ S.X S.σSq (S.ν n) ε) := by
    intro n ε hε0 hε1
    have h_det : ∀ ω : Ω,
        (0 ≤ rotarTruncated μ S.X S.σSq (S.ν n ω) ε ∧
          rotarTruncated μ S.X S.σSq (S.ν n ω) ε ≤ 1) ∧
        (0 ≤ rotarKappa μ S.X S.σSq (S.ν n ω) ∧
          rotarKappa μ S.X S.σSq (S.ν n ω) ≤ 1) ∧
        (ε * rotarTruncated μ S.X S.σSq (S.ν n ω) ε ≤
          rotarKappa μ S.X S.σSq (S.ν n ω) ∧
          rotarKappa μ S.X S.σSq (S.ν n ω) ≤
            ε + rotarTruncated μ S.X S.σSq (S.ν n ω) ε) :=
      fun ω => rotar_char_equiv_det_core μ S (S.ν n ω) (S.ν_pos n ω) hε0 hε1
    have hR_int : Integrable (fun ω => rotarTruncated μ S.X S.σSq (S.ν n ω) ε) μ := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (h_det ω).1.1]; exact (h_det ω).1.2)
      exact ((measurable_of_countable fun m => rotarTruncated μ S.X S.σSq m ε).comp
        (S.ν_measurable n)).aestronglyMeasurable
    have hK_int : Integrable (fun ω => rotarKappa μ S.X S.σSq (S.ν n ω)) μ := by
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (h_det ω).2.1.1]; exact (h_det ω).2.1.2)
      exact ((measurable_of_countable fun m => rotarKappa μ S.X S.σSq m).comp
        (S.ν_measurable n)).aestronglyMeasurable
    refine ⟨⟨hR_int, hK_int⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact integral_nonneg fun ω => (h_det ω).1.1
    · rw [rotarTruncatedRand]
      exact (integral_mono hR_int (integrable_const 1) fun ω => (h_det ω).1.2).trans_eq (by simp)
    · exact integral_nonneg fun ω => (h_det ω).2.1.1
    · rw [rotarKappaRand]
      exact (integral_mono hK_int (integrable_const 1) fun ω => (h_det ω).2.1.2).trans_eq (by simp)
    · rw [rotarTruncatedRand, rotarKappaRand, ← integral_const_mul]
      exact integral_mono (hR_int.const_mul ε) hK_int fun ω => (h_det ω).2.2.1
    · rw [rotarKappaRand, rotarTruncatedRand]
      calc ∫ ω, rotarKappa μ S.X S.σSq (S.ν n ω) ∂μ
          ≤ ∫ ω, (ε + rotarTruncated μ S.X S.σSq (S.ν n ω) ε) ∂μ :=
            integral_mono hK_int ((integrable_const ε).add hR_int) fun ω => (h_det ω).2.2.2
        _ = ε + ∫ ω, rotarTruncated μ S.X S.σSq (S.ν n ω) ε ∂μ := by
            rw [integral_add (integrable_const ε) hR_int, integral_const]; simp
  refine ⟨fun n _ ε hε0 hε1 => (h_pt_bounds n ε hε0 hε1).2, ?_⟩
  constructor
  · intro hκ ε hε
    set ε' := min ε 1
    have hε'0 : 0 < ε' := lt_min hε zero_lt_one
    have hε'1 : ε' ≤ 1 := min_le_right _ _
    have h_R_anti : ∀ n, rotarTruncatedRand μ S.X S.σSq (S.ν n) ε ≤
        rotarTruncatedRand μ S.X S.σSq (S.ν n) ε' := by
      intro n
      have h_mono_det : ∀ ω, rotarTruncated μ S.X S.σSq (S.ν n ω) ε ≤
          rotarTruncated μ S.X S.σSq (S.ν n ω) ε' := by
        intro ω
        have hm := S.ν_pos n ω
        have hBm2_pos : 0 < varianceSum S.σSq (S.ν n ω) :=
          Finset.sum_pos (fun j hj => S.X_var_pos j (Finset.mem_Icc.mp hj).1)
            ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
        rw [rotarTruncated, rotarTruncated]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj => ?_)
          (div_nonneg zero_le_one hBm2_pos.le)
        have h_sub : {u : ℝ | ε * stdSum S.σSq (S.ν n ω) < |u|} ⊆
            {u : ℝ | ε' * stdSum S.σSq (S.ν n ω) < |u|} := by
          intro u hu
          have hle : ε' * stdSum S.σSq (S.ν n ω) ≤ ε * stdSum S.σSq (S.ν n ω) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
          exact lt_of_le_of_lt hle hu
        have hg := (rotar_global_bound_core μ (S.X j) (S.X_measurable j)
          (S.X_memLp2 j (Finset.mem_Icc.mp hj).1) (S.X_mean_zero j (Finset.mem_Icc.mp hj).1)
          (S.X_var_pos j (Finset.mem_Icc.mp hj).1)).1
        exact setIntegral_mono_set hg.restrict
          (ae_of_all _ fun u => mul_nonneg (abs_nonneg _) (abs_nonneg _)) (ae_of_all _ h_sub)
      have hRε_int : Integrable (fun ω => rotarTruncated μ S.X S.σSq (S.ν n ω) ε) μ := by
        refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => by
          have hd := le_trans (h_mono_det ω)
            ((rotar_char_equiv_det_core μ S (S.ν n ω) (S.ν_pos n ω) hε'0 hε'1).1.2)
          have h0 : 0 ≤ rotarTruncated μ S.X S.σSq (S.ν n ω) ε := by
            have hBm2_pos : 0 < varianceSum S.σSq (S.ν n ω) :=
              Finset.sum_pos (fun j hj => S.X_var_pos j (Finset.mem_Icc.mp hj).1)
                ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, S.ν_pos n ω⟩⟩
            exact mul_nonneg (div_nonneg zero_le_one hBm2_pos.le)
              (Finset.sum_nonneg fun j _ => setIntegral_nonneg
                (measurableSet_lt measurable_const continuous_abs.measurable)
                fun u _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
          rw [Real.norm_of_nonneg h0]; exact hd)
        exact ((measurable_of_countable fun m => rotarTruncated μ S.X S.σSq m ε).comp
          (S.ν_measurable n)).aestronglyMeasurable
      exact integral_mono hRε_int (h_pt_bounds n ε' hε'0 hε'1).1.1 h_mono_det
    have hκ_div : Tendsto (fun n => rotarKappaRand μ S.X S.σSq (S.ν n) / ε') atTop (𝓝 0) := by
      have := hκ.div_const ε'
      rwa [zero_div] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hκ_div ?_ ?_
    · intro n
      have hBm2_pos : ∀ ω, 0 < varianceSum S.σSq (S.ν n ω) := fun ω =>
        Finset.sum_pos (fun j hj => S.X_var_pos j (Finset.mem_Icc.mp hj).1)
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, S.ν_pos n ω⟩⟩
      exact integral_nonneg fun ω => mul_nonneg (div_nonneg zero_le_one (hBm2_pos ω).le)
        (Finset.sum_nonneg fun j _ => setIntegral_nonneg
          (measurableSet_lt measurable_const continuous_abs.measurable)
          fun u _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    · intro n
      have h2 := (h_pt_bounds n ε' hε'0 hε'1).2.2.2.1
      have h1 := h_R_anti n
      rw [le_div_iff₀ hε'0]
      nlinarith [h1, h2, hε'0.le]
  · intro hR
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set ε := min (δ / 2) 1
    have hε0 : 0 < ε := lt_min (half_pos hδ) zero_lt_one
    have hε1 : ε ≤ 1 := min_le_right _ _
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hR ε hε0) (δ / 2) (half_pos hδ)
    refine ⟨N, fun n hn => ?_⟩
    have hR_lt : rotarTruncatedRand μ S.X S.σSq (S.ν n) ε < δ / 2 := by
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (h_pt_bounds n ε hε0 hε1).2.1.1] at this
      exact this
    have hK_bd := h_pt_bounds n ε hε0 hε1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hK_bd.2.2.1.1]
    have hε_le : ε ≤ δ / 2 := min_le_left _ _
    linarith [hK_bd.2.2.2.2]

#print axioms rotar_kernel_two_sided
#print axioms rotar_char_equiv_det_core
#print axioms rotar_char_equiv_rand_core

/-! ### Section 3: Core of Lemma 3 (Taylor remainder bounds on `C_B^2` and `C_B^3`) -/

/-- `C_B^2(ℝ)` derivative Taylor remainder bounds for `H_t'(x) = g'(t + x) - g'(t) - g''(t) x`. -/
theorem ibp_deriv_remainder_cb2_core {g : ℝ → ℝ} (hg : IsCBr 2 g) {ε : ℝ} (hε : 0 < ε)
    (t x : ℝ) :
    (|x| ≤ ε →
      |iteratedDeriv 1 g (t + x) - iteratedDeriv 1 g t - iteratedDeriv 2 g t * x| ≤
        modCont (iteratedDeriv 2 g) ε * |x|) ∧
    (ε < |x| →
      |iteratedDeriv 1 g (t + x) - iteratedDeriv 1 g t - iteratedDeriv 2 g t * x| ≤
        (2 * supNorm (iteratedDeriv 1 g) / ε + supNorm (iteratedDeriv 2 g)) * |x|) := by
  have hCD : ContDiff ℝ 2 g := hg.1
  have hd1_diff : Differentiable ℝ (iteratedDeriv 1 g) :=
    hCD.differentiable_iteratedDeriv 1 (by norm_num)
  have hb1 : ∃ C₁ : ℝ, ∀ y : ℝ, |iteratedDeriv 1 g y| ≤ C₁ := (hg.2 1 (by norm_num)).2
  have hb2 : ∃ C₂ : ℝ, ∀ y : ℝ, |iteratedDeriv 2 g y| ≤ C₂ := (hg.2 2 (by norm_num)).2
  have hBdd1 : BddAbove (range fun y : ℝ => |iteratedDeriv 1 g y|) := by
    rcases hb1 with ⟨C₁, hC₁⟩; exact ⟨C₁, by rintro _ ⟨y, rfl⟩; exact hC₁ y⟩
  have hBdd2 : BddAbove (range fun y : ℝ => |iteratedDeriv 2 g y|) := by
    rcases hb2 with ⟨C₂, hC₂⟩; exact ⟨C₂, by rintro _ ⟨y, rfl⟩; exact hC₂ y⟩
  have hBddMod : BddAbove {r : ℝ | ∃ u v : ℝ, |u - v| ≤ ε ∧
      r = |iteratedDeriv 2 g u - iteratedDeriv 2 g v|} := by
    rcases hb2 with ⟨C₂, hC₂⟩
    refine ⟨2 * C₂, ?_⟩
    rintro r ⟨u, v, _, rfl⟩
    calc |iteratedDeriv 2 g u - iteratedDeriv 2 g v|
        ≤ |iteratedDeriv 2 g u| + |iteratedDeriv 2 g v| := abs_sub _ _
      _ ≤ C₂ + C₂ := add_le_add (hC₂ u) (hC₂ v)
      _ = 2 * C₂ := by ring
  constructor
  · intro hx
    let h : ℝ → ℝ := fun y => iteratedDeriv 1 g y - iteratedDeriv 2 g t * y
    have h_diff : ∀ y ∈ uIcc t (t + x), DifferentiableAt ℝ h y := fun y _ =>
      (hd1_diff y).sub ((differentiableAt_id).const_mul _)
    have h_deriv : ∀ y : ℝ, deriv h y = iteratedDeriv 2 g y - iteratedDeriv 2 g t := by
      intro y
      have hd_g1 : HasDerivAt (iteratedDeriv 1 g) (iteratedDeriv 2 g y) y := by
        have := (hd1_diff y).hasDerivAt
        rwa [← iteratedDeriv_succ] at this
      have hd_lin : HasDerivAt (fun z => iteratedDeriv 2 g t * z) (iteratedDeriv 2 g t) y := by
        simpa using (hasDerivAt_id y).const_mul (iteratedDeriv 2 g t)
      exact (hd_g1.sub hd_lin).deriv
    have h_bound : ∀ y ∈ uIcc t (t + x), ‖deriv h y‖ ≤ modCont (iteratedDeriv 2 g) ε := by
      intro y hy
      rw [Real.norm_eq_abs, h_deriv y]
      have hy_dist : |y - t| ≤ ε := by
        rcases mem_uIcc.mp hy with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
        · have hx0 : 0 ≤ x := by linarith
          rw [abs_of_nonneg (sub_nonneg.mpr hy1)]
          linarith [le_abs_self x]
        · have hx0 : x ≤ 0 := by linarith
          rw [abs_of_nonpos (sub_nonpos.mpr hy2)]
          linarith [neg_le_abs x]
      exact le_csSup hBddMod ⟨y, t, hy_dist, rfl⟩
    have hmvt := (convex_uIcc t (t + x)).norm_image_sub_le_of_norm_deriv_le h_diff h_bound
      left_mem_uIcc right_mem_uIcc
    have heq_lhs : ‖h (t + x) - h t‖ =
        |iteratedDeriv 1 g (t + x) - iteratedDeriv 1 g t - iteratedDeriv 2 g t * x| := by
      rw [Real.norm_eq_abs]
      congr 1; simp only [h]; ring
    have heq_rhs : ‖(t + x) - t‖ = |x| := by simp [Real.norm_eq_abs]
    rw [heq_lhs, heq_rhs] at hmvt
    exact hmvt
  · intro hx
    have h1a : |iteratedDeriv 1 g (t + x)| ≤ supNorm (iteratedDeriv 1 g) := le_ciSup hBdd1 (t + x)
    have h1b : |iteratedDeriv 1 g t| ≤ supNorm (iteratedDeriv 1 g) := le_ciSup hBdd1 t
    have h2 : |iteratedDeriv 2 g t| ≤ supNorm (iteratedDeriv 2 g) := le_ciSup hBdd2 t
    have h_sup1_nn : 0 ≤ supNorm (iteratedDeriv 1 g) := le_trans (abs_nonneg _) h1b
    have h_div : 1 ≤ |x| / ε := (one_le_div hε).mpr hx.le
    calc |iteratedDeriv 1 g (t + x) - iteratedDeriv 1 g t - iteratedDeriv 2 g t * x|
        ≤ |iteratedDeriv 1 g (t + x) - iteratedDeriv 1 g t| + |iteratedDeriv 2 g t * x| :=
          abs_sub _ _
      _ ≤ (|iteratedDeriv 1 g (t + x)| + |iteratedDeriv 1 g t|) + |iteratedDeriv 2 g t| * |x| := by
          rw [abs_mul]
          exact add_le_add (abs_sub _ _) le_rfl
      _ ≤ 2 * supNorm (iteratedDeriv 1 g) + supNorm (iteratedDeriv 2 g) * |x| := by
          linarith [mul_le_mul_of_nonneg_right h2 (abs_nonneg x)]
      _ ≤ (2 * supNorm (iteratedDeriv 1 g)) * (|x| / ε) + supNorm (iteratedDeriv 2 g) * |x| := by
          refine add_le_add ?_ le_rfl
          nlinarith
      _ = (2 * supNorm (iteratedDeriv 1 g) / ε + supNorm (iteratedDeriv 2 g)) * |x| := by ring

/-- `C_B^3(ℝ)` derivative Taylor remainder bounds (both global `x²` and hybrid `|x| min(|x|, 1)`). -/
theorem ibp_deriv_remainder_cb3_core {g : ℝ → ℝ} (hg : IsCBr 3 g) (t x : ℝ) :
    (|iteratedDeriv 1 g (t + x) - iteratedDeriv 1 g t - iteratedDeriv 2 g t * x| ≤
      (1 / 2 : ℝ) * supNorm (iteratedDeriv 3 g) * x ^ 2) ∧
    (|iteratedDeriv 1 g (t + x) - iteratedDeriv 1 g t - iteratedDeriv 2 g t * x| ≤
      max (2 * supNorm (iteratedDeriv 1 g) + supNorm (iteratedDeriv 2 g))
          ((1 / 2 : ℝ) * supNorm (iteratedDeriv 3 g)) *
        (|x| * min (|x|) 1)) := by
  have hCD3 : ContDiff ℝ 3 g := hg.1
  have hd1_diff : Differentiable ℝ (iteratedDeriv 1 g) :=
    hCD3.differentiable_iteratedDeriv 1 (by norm_num)
  have hd2_diff : Differentiable ℝ (iteratedDeriv 2 g) :=
    hCD3.differentiable_iteratedDeriv 2 (by norm_num)
  have hb1 : ∃ C₁ : ℝ, ∀ y : ℝ, |iteratedDeriv 1 g y| ≤ C₁ := (hg.2 1 (by norm_num)).2
  have hb2 : ∃ C₂ : ℝ, ∀ y : ℝ, |iteratedDeriv 2 g y| ≤ C₂ := (hg.2 2 (by norm_num)).2
  have hb3 : ∃ C₃ : ℝ, ∀ y : ℝ, |iteratedDeriv 3 g y| ≤ C₃ := (hg.2 3 (by norm_num)).2
  have hBdd1 : BddAbove (range fun y : ℝ => |iteratedDeriv 1 g y|) := by
    rcases hb1 with ⟨C₁, hC₁⟩; exact ⟨C₁, by rintro _ ⟨y, rfl⟩; exact hC₁ y⟩
  have hBdd2 : BddAbove (range fun y : ℝ => |iteratedDeriv 2 g y|) := by
    rcases hb2 with ⟨C₂, hC₂⟩; exact ⟨C₂, by rintro _ ⟨y, rfl⟩; exact hC₂ y⟩
  have hBdd3 : BddAbove (range fun y : ℝ => |iteratedDeriv 3 g y|) := by
    rcases hb3 with ⟨C₃, hC₃⟩; exact ⟨C₃, by rintro _ ⟨y, rfl⟩; exact hC₃ y⟩
  set M3 := supNorm (iteratedDeriv 3 g)
  have hM3_nn : 0 ≤ M3 := le_trans (abs_nonneg _) (le_ciSup hBdd3 0)
  have h_g2_lip : ∀ s : ℝ, |iteratedDeriv 2 g (t + s) - iteratedDeriv 2 g t| ≤ M3 * |s| := by
    intro s
    have h_diff : ∀ y ∈ uIcc t (t + s), DifferentiableAt ℝ (iteratedDeriv 2 g) y := fun y _ =>
      hd2_diff y
    have h_bound : ∀ y ∈ uIcc t (t + s), ‖deriv (iteratedDeriv 2 g) y‖ ≤ M3 := fun y _ => by
      rw [Real.norm_eq_abs, ← iteratedDeriv_succ]
      exact le_ciSup hBdd3 y
    have hmvt := (convex_uIcc t (t + s)).norm_image_sub_le_of_norm_deriv_le h_diff h_bound
      left_mem_uIcc right_mem_uIcc
    simpa [Real.norm_eq_abs] using hmvt
  let φ : ℝ → ℝ := fun s => iteratedDeriv 1 g (t + s) - iteratedDeriv 1 g t - iteratedDeriv 2 g t * s
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (iteratedDeriv 2 g (t + s) - iteratedDeriv 2 g t) s := by
    intro s
    have h_shift : HasDerivAt (fun z => iteratedDeriv 1 g (t + z)) (iteratedDeriv 2 g (t + s)) s := by
      have hd : HasDerivAt (iteratedDeriv 1 g) (iteratedDeriv 2 g (t + s)) (t + s) := by
        have := (hd1_diff (t + s)).hasDerivAt
        rwa [← iteratedDeriv_succ] at this
      have hlin : HasDerivAt (fun z : ℝ => t + z) 1 s :=
        ((hasDerivAt_const s t).add (hasDerivAt_id' s)).congr_deriv (zero_add 1)
      exact (hd.comp s hlin).congr_deriv (mul_one _)
    have h_lin : HasDerivAt (fun z => iteratedDeriv 2 g t * z) (iteratedDeriv 2 g t) s := by
      simpa using (hasDerivAt_id s).const_mul (iteratedDeriv 2 g t)
    exact (h_shift.sub_const _).sub h_lin
  let B : ℝ → ℝ := fun s => (1 / 2 : ℝ) * M3 * s ^ 2
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (M3 * s) s := fun s => by
    have hs : HasDerivAt (fun z : ℝ => z ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    convert hs.const_mul ((1 / 2 : ℝ) * M3) using 1
    ring
  have h_quad : ∀ x : ℝ, |φ x| ≤ (1 / 2 : ℝ) * M3 * x ^ 2 := by
    intro y
    rcases le_total 0 y with hy | hy
    · have h_upper : φ y ≤ B y := by
        refine image_le_of_deriv_right_le_deriv_boundary
          (fun s _ => (hφ_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hφ_deriv s).hasDerivWithinAt)
          (by simp [φ, B])
          (fun s _ => (hB_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hB_deriv s).hasDerivWithinAt)
          (fun s hs => by
            have hs0 : 0 ≤ s := hs.1
            have hlip := (abs_le.mp (h_g2_lip s)).2
            rwa [abs_of_nonneg hs0] at hlip)
          (right_mem_Icc.mpr hy)
      have h_lower : -φ y ≤ B y := by
        refine image_le_of_deriv_right_le_deriv_boundary
          (fun s _ => (hφ_deriv s).neg.continuousAt.continuousWithinAt)
          (fun s _ => (hφ_deriv s).neg.hasDerivWithinAt)
          (by simp [φ, B])
          (fun s _ => (hB_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hB_deriv s).hasDerivWithinAt)
          (fun s hs => by
            have hs0 : 0 ≤ s := hs.1
            have hlip := (abs_le.mp (h_g2_lip s)).1
            rw [abs_of_nonneg hs0] at hlip
            linarith)
          (right_mem_Icc.mpr hy)
      dsimp [B] at h_upper h_lower
      exact abs_le.mpr ⟨by linarith, h_upper⟩
    · have hyn : 0 ≤ -y := neg_nonneg.mpr hy
      let φn : ℝ → ℝ := fun s => φ (-s)
      have hφn_deriv : ∀ s : ℝ,
          HasDerivAt φn (-(iteratedDeriv 2 g (t + -s) - iteratedDeriv 2 g t)) s := by
        intro s
        exact ((hφ_deriv (-s)).comp s (hasDerivAt_neg s)).congr_deriv (mul_neg_one _)
      have h_upper : φ y ≤ B y := by
        have hy_eq : φ y = φn (-y) := by simp [φn]
        have hB_eq : B y = B (-y) := by simp [B]
        rw [hy_eq, hB_eq]
        refine image_le_of_deriv_right_le_deriv_boundary
          (fun s _ => (hφn_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hφn_deriv s).hasDerivWithinAt)
          (by simp [φn, φ, B])
          (fun s _ => (hB_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hB_deriv s).hasDerivWithinAt)
          (fun s hs => by
            have hs0 : 0 ≤ s := hs.1
            have hlip := (abs_le.mp (h_g2_lip (-s))).1
            rw [abs_neg, abs_of_nonneg hs0] at hlip
            linarith)
          (right_mem_Icc.mpr hyn)
      have h_lower : -φ y ≤ B y := by
        have hy_eq : -φ y = -φn (-y) := by simp [φn]
        have hB_eq : B y = B (-y) := by simp [B]
        rw [hy_eq, hB_eq]
        refine image_le_of_deriv_right_le_deriv_boundary
          (fun s _ => (hφn_deriv s).neg.continuousAt.continuousWithinAt)
          (fun s _ => (hφn_deriv s).neg.hasDerivWithinAt)
          (by simp [φn, φ, B])
          (fun s _ => (hB_deriv s).continuousAt.continuousWithinAt)
          (fun s _ => (hB_deriv s).hasDerivWithinAt)
          (fun s hs => by
            have hs0 : 0 ≤ s := hs.1
            have hlip := (abs_le.mp (h_g2_lip (-s))).2
            rw [abs_neg, abs_of_nonneg hs0] at hlip
            linarith)
          (right_mem_Icc.mpr hyn)
      dsimp [B] at h_upper h_lower
      exact abs_le.mpr ⟨by linarith, h_upper⟩
  refine ⟨h_quad x, ?_⟩
  by_cases hx : |x| ≤ 1
  · rw [min_eq_left hx]
    calc |iteratedDeriv 1 g (t + x) - iteratedDeriv 1 g t - iteratedDeriv 2 g t * x|
        ≤ (1 / 2 : ℝ) * M3 * x ^ 2 := h_quad x
      _ ≤ max (2 * supNorm (iteratedDeriv 1 g) + supNorm (iteratedDeriv 2 g)) ((1 / 2 : ℝ) * M3) *
            (|x| * |x|) := by
          rw [← sq_abs]
          nlinarith [le_max_right (2 * supNorm (iteratedDeriv 1 g) + supNorm (iteratedDeriv 2 g))
            ((1 / 2 : ℝ) * M3), sq_nonneg |x|]
  · have hx1 : 1 < |x| := lt_of_not_ge hx
    rw [min_eq_right hx1.le, mul_one]
    have hcb2 := (ibp_deriv_remainder_cb2_core (hg.1.of_le (by norm_num) |> fun h =>
      ⟨h, fun k hk => hg.2 k (by omega)⟩) zero_lt_one t x).2 hx1
    simp only [div_one] at hcb2
    exact le_trans hcb2 (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg x))

#print axioms ibp_deriv_remainder_cb2_core
#print axioms ibp_deriv_remainder_cb3_core

/-! ### Section 4: Core of Lemma 4 (`psi7Cutoff` regularity, exact sup norms, & Kolmogorov smoothing) -/

/-- Explicit piecewise first derivative of `psi7Cutoff`. -/
def psi7D1 (u : ℝ) : ℝ :=
  if u ≤ 0 ∨ 1 ≤ u then 0 else -140 * u ^ 3 * (1 - u) ^ 3

/-- Explicit piecewise second derivative of `psi7Cutoff`. -/
def psi7D2 (u : ℝ) : ℝ :=
  if u ≤ 0 ∨ 1 ≤ u then 0 else -420 * u ^ 2 * (1 - u) ^ 2 * (1 - 2 * u)

/-- Explicit piecewise third derivative of `psi7Cutoff`. -/
def psi7D3 (u : ℝ) : ℝ :=
  if u ≤ 0 ∨ 1 ≤ u then 0 else -840 * u * (1 - u) * (5 * u ^ 2 - 5 * u + 1)

private lemma psi7Cutoff_hasDerivAt (u : ℝ) : HasDerivAt psi7Cutoff (psi7D1 u) u := by
  let P : ℝ → ℝ := fun x => 1 - 35 * x ^ 4 + 84 * x ^ 5 - 70 * x ^ 6 + 20 * x ^ 7
  have hP : ∀ x, HasDerivAt P (-140 * x ^ 3 * (1 - x) ^ 3) x := fun x => by
    have hd : HasDerivAt P
        (0 - 35 * (4 * x ^ 3) + 84 * (5 * x ^ 4) - 70 * (6 * x ^ 5) + 20 * (7 * x ^ 6)) x := by
      dsimp [P]
      exact ((((hasDerivAt_const x 1).sub ((hasDerivAt_pow 4 x).const_mul 35)).add
        ((hasDerivAt_pow 5 x).const_mul 84)).sub ((hasDerivAt_pow 6 x).const_mul 70)).add
        ((hasDerivAt_pow 7 x).const_mul 20)
    convert hd using 1; ring
  have h_neg : ∀ x < 0, psi7Cutoff x = 1 := fun x hx => if_pos hx.le
  have h_pos : ∀ x > 1, psi7Cutoff x = 0 := fun x hx => by
    have hx0 : ¬ x ≤ 0 := by linarith
    exact (if_neg hx0).trans (if_pos hx.le)
  have h_mid : ∀ x, 0 ≤ x → x ≤ 1 → psi7Cutoff x = P x := fun x hx0 hx1 => by
    rcases eq_or_lt_of_le hx0 with rfl | hx0'
    · simp [psi7Cutoff, P]
    · rcases eq_or_lt_of_le hx1 with rfl | hx1'
      · simp only [psi7Cutoff, show ¬ (1 : ℝ) ≤ 0 by norm_num, ↓reduceIte, le_rfl, P]; norm_num
      · simp only [psi7Cutoff, show ¬ x ≤ 0 by linarith, show ¬ 1 ≤ x by linarith, ↓reduceIte, P]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have h_ev : psi7Cutoff =ᶠ[𝓝 u] fun _ => 1 :=
      Filter.eventually_of_mem (Iio_mem_nhds hu) fun x hx => h_neg x hx
    rw [psi7D1, if_pos (Or.inl hu.le)]
    exact (hasDerivAt_const u 1).congr_of_eventuallyEq h_ev
  · have h_left : HasDerivWithinAt psi7Cutoff 0 (Iic 0) 0 := by
      refine (hasDerivAt_const (0 : ℝ) 1).hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [psi7Cutoff])
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hle : x ≤ 0 := mem_Iic.mp hx
      simp [psi7Cutoff, hle]
    have h_right : HasDerivWithinAt psi7Cutoff 0 (Ici 0) 0 := by
      have h0 : (-140 * (0 : ℝ) ^ 3 * (1 - 0) ^ 3) = 0 := by norm_num
      refine (h0 ▸ hP 0).hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [psi7Cutoff, P])
      have hm : Ico (0 : ℝ) 1 ∈ 𝓝[≥] (0 : ℝ) := Ico_mem_nhdsGE (by norm_num)
      filter_upwards [hm] with x hx
      exact h_mid x hx.1 hx.2.le
    rw [psi7D1, if_pos (Or.inl le_rfl)]
    simpa [Iic_union_Ici] using h_left.union h_right
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have h_ev : psi7Cutoff =ᶠ[𝓝 u] P :=
        Filter.eventually_of_mem (Ioo_mem_nhds hu hu1) fun x hx => h_mid x hx.1.le hx.2.le
      rw [psi7D1, if_neg (not_or.mpr ⟨not_le.mpr hu, not_le.mpr hu1⟩)]
      exact (hP u).congr_of_eventuallyEq h_ev
    · have h_left : HasDerivWithinAt psi7Cutoff 0 (Iic 1) 1 := by
        have h1 : (-140 * (1 : ℝ) ^ 3 * (1 - 1) ^ 3) = 0 := by norm_num
        refine (h1 ▸ hP 1).hasDerivWithinAt.congr_of_eventuallyEq ?_
          (by simp [psi7Cutoff, P]; norm_num)
        have hm : Ioc (0 : ℝ) 1 ∈ 𝓝[≤] (1 : ℝ) := Ioc_mem_nhdsLE (by norm_num)
        filter_upwards [hm] with x hx
        exact h_mid x hx.1.le hx.2
      have h_right : HasDerivWithinAt psi7Cutoff 0 (Ici 1) 1 := by
        refine (hasDerivAt_const (1 : ℝ) 0).hasDerivWithinAt.congr_of_eventuallyEq ?_
          (by simp [psi7Cutoff])
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx0 : ¬ x ≤ 0 := by linarith [mem_Ici.mp hx]
        simp [psi7Cutoff, hx0, mem_Ici.mp hx]
      rw [psi7D1, if_pos (Or.inr le_rfl)]
      simpa [Iic_union_Ici] using h_left.union h_right
    · have h_ev : psi7Cutoff =ᶠ[𝓝 u] fun _ => 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hu1) fun x hx => h_pos x hx
      rw [psi7D1, if_pos (Or.inr hu1.le)]
      exact (hasDerivAt_const u 0).congr_of_eventuallyEq h_ev

private lemma psi7D1_hasDerivAt (u : ℝ) : HasDerivAt psi7D1 (psi7D2 u) u := by
  let Q : ℝ → ℝ := fun x => -140 * x ^ 3 * (1 - x) ^ 3
  have hQ : ∀ x, HasDerivAt Q (-420 * x ^ 2 * (1 - x) ^ 2 * (1 - 2 * x)) x := fun x => by
    have hd : HasDerivAt Q
        ((-140 * (3 * x ^ 2)) * (1 - x) ^ 3 + (-140 * x ^ 3) * (3 * (1 - x) ^ 2 * (-1))) x := by
      dsimp [Q]
      refine ((hasDerivAt_pow 3 x).const_mul (-140)).mul ?_
      have h1x : HasDerivAt (fun z : ℝ => 1 - z) (-1) x :=
        ((hasDerivAt_const x 1).sub (hasDerivAt_id' x)).congr_deriv (zero_sub 1)
      exact (((hasDerivAt_pow 3 (1 - x)).comp x h1x).congr_deriv (by ring))
    convert hd using 1; ring
  have h_mid : ∀ x, 0 ≤ x → x ≤ 1 → psi7D1 x = Q x := fun x hx0 hx1 => by
    rcases eq_or_lt_of_le hx0 with rfl | hx0'
    · simp [psi7D1, Q]
    · rcases eq_or_lt_of_le hx1 with rfl | hx1'
      · simp [psi7D1, Q]
      · simp only [psi7D1, show ¬ (x ≤ 0 ∨ 1 ≤ x) by exact not_or.mpr ⟨not_le.mpr hx0', not_le.mpr hx1'⟩,
          ↓reduceIte, Q]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have h_ev : psi7D1 =ᶠ[𝓝 u] fun _ => 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hu) fun x hx => if_pos (Or.inl hx.le)
    rw [psi7D2, if_pos (Or.inl hu.le)]
    exact (hasDerivAt_const u 0).congr_of_eventuallyEq h_ev
  · have h_left : HasDerivWithinAt psi7D1 0 (Iic 0) 0 := by
      refine (hasDerivAt_const (0 : ℝ) 0).hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [psi7D1])
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hle : x ≤ 0 := mem_Iic.mp hx
      simp [psi7D1, hle]
    have h_right : HasDerivWithinAt psi7D1 0 (Ici 0) 0 := by
      have h0 : (-420 * (0 : ℝ) ^ 2 * (1 - 0) ^ 2 * (1 - 2 * 0)) = 0 := by norm_num
      refine (h0 ▸ hQ 0).hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [psi7D1, Q])
      filter_upwards [Ico_mem_nhdsGE (by norm_num : (0 : ℝ) < 1)] with x hx
      exact h_mid x hx.1 hx.2.le
    rw [psi7D2, if_pos (Or.inl le_rfl)]
    simpa [Iic_union_Ici] using h_left.union h_right
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have h_ev : psi7D1 =ᶠ[𝓝 u] Q :=
        Filter.eventually_of_mem (Ioo_mem_nhds hu hu1) fun x hx => h_mid x hx.1.le hx.2.le
      rw [psi7D2, if_neg (not_or.mpr ⟨not_le.mpr hu, not_le.mpr hu1⟩)]
      exact (hQ u).congr_of_eventuallyEq h_ev
    · have h_left : HasDerivWithinAt psi7D1 0 (Iic 1) 1 := by
        have h1 : (-420 * (1 : ℝ) ^ 2 * (1 - 1) ^ 2 * (1 - 2 * 1)) = 0 := by norm_num
        refine (h1 ▸ hQ 1).hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [psi7D1, Q])
        filter_upwards [Ioc_mem_nhdsLE (by norm_num : (0 : ℝ) < 1)] with x hx
        exact h_mid x hx.1.le hx.2
      have h_right : HasDerivWithinAt psi7D1 0 (Ici 1) 1 := by
        refine (hasDerivAt_const (1 : ℝ) 0).hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [psi7D1])
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [psi7D1, mem_Ici.mp hx]
      rw [psi7D2, if_pos (Or.inr le_rfl)]
      simpa [Iic_union_Ici] using h_left.union h_right
    · have h_ev : psi7D1 =ᶠ[𝓝 u] fun _ => 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hu1) fun x hx => if_pos (Or.inr hx.le)
      rw [psi7D2, if_pos (Or.inr hu1.le)]
      exact (hasDerivAt_const u 0).congr_of_eventuallyEq h_ev

private lemma psi7D2_hasDerivAt (u : ℝ) : HasDerivAt psi7D2 (psi7D3 u) u := by
  let R : ℝ → ℝ := fun x => -420 * x ^ 2 * (1 - x) ^ 2 * (1 - 2 * x)
  have hR : ∀ x, HasDerivAt R (-840 * x * (1 - x) * (5 * x ^ 2 - 5 * x + 1)) x := fun x => by
    have h1x : HasDerivAt (fun z : ℝ => 1 - z) (-1) x :=
      ((hasDerivAt_const x 1).sub (hasDerivAt_id' x)).congr_deriv (zero_sub 1)
    have h12x : HasDerivAt (fun z : ℝ => 1 - 2 * z) (-2) x :=
      ((hasDerivAt_const x 1).sub ((hasDerivAt_id' x).const_mul 2)).congr_deriv (by ring)
    have h1xsq : HasDerivAt (fun z : ℝ => (1 - z) ^ 2) (2 * (1 - x) * (-1)) x :=
      ((hasDerivAt_pow 2 (1 - x)).comp x h1x).congr_deriv (by ring)
    have hd1 : HasDerivAt (fun z => -420 * z ^ 2 * (1 - z) ^ 2)
        ((-420 * (2 * x)) * (1 - x) ^ 2 + (-420 * x ^ 2) * (2 * (1 - x) * (-1))) x := by
      convert ((hasDerivAt_pow 2 x).const_mul (-420)).mul h1xsq using 1
      ring
    have hd := hd1.mul h12x
    convert hd using 1; ring
  have h_mid : ∀ x, 0 ≤ x → x ≤ 1 → psi7D2 x = R x := fun x hx0 hx1 => by
    rcases eq_or_lt_of_le hx0 with rfl | hx0'
    · simp [psi7D2, R]
    · rcases eq_or_lt_of_le hx1 with rfl | hx1'
      · simp [psi7D2, R]
      · simp only [psi7D2, show ¬ (x ≤ 0 ∨ 1 ≤ x) by exact not_or.mpr ⟨not_le.mpr hx0', not_le.mpr hx1'⟩,
          ↓reduceIte, R]
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have h_ev : psi7D2 =ᶠ[𝓝 u] fun _ => 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds hu) fun x hx => if_pos (Or.inl hx.le)
    rw [psi7D3, if_pos (Or.inl hu.le)]
    exact (hasDerivAt_const u 0).congr_of_eventuallyEq h_ev
  · have h_left : HasDerivWithinAt psi7D2 0 (Iic 0) 0 := by
      refine (hasDerivAt_const (0 : ℝ) 0).hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [psi7D2])
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hle : x ≤ 0 := mem_Iic.mp hx
      simp [psi7D2, hle]
    have h_right : HasDerivWithinAt psi7D2 0 (Ici 0) 0 := by
      have h0 : (-840 * (0 : ℝ) * (1 - 0) * (5 * 0 ^ 2 - 5 * 0 + 1)) = 0 := by norm_num
      refine (h0 ▸ hR 0).hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [psi7D2, R])
      filter_upwards [Ico_mem_nhdsGE (by norm_num : (0 : ℝ) < 1)] with x hx
      exact h_mid x hx.1 hx.2.le
    rw [psi7D3, if_pos (Or.inl le_rfl)]
    simpa [Iic_union_Ici] using h_left.union h_right
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have h_ev : psi7D2 =ᶠ[𝓝 u] R :=
        Filter.eventually_of_mem (Ioo_mem_nhds hu hu1) fun x hx => h_mid x hx.1.le hx.2.le
      rw [psi7D3, if_neg (not_or.mpr ⟨not_le.mpr hu, not_le.mpr hu1⟩)]
      exact (hR u).congr_of_eventuallyEq h_ev
    · have h_left : HasDerivWithinAt psi7D2 0 (Iic 1) 1 := by
        have h1 : (-840 * (1 : ℝ) * (1 - 1) * (5 * 1 ^ 2 - 5 * 1 + 1)) = 0 := by norm_num
        refine (h1 ▸ hR 1).hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [psi7D2, R])
        filter_upwards [Ioc_mem_nhdsLE (by norm_num : (0 : ℝ) < 1)] with x hx
        exact h_mid x hx.1.le hx.2
      have h_right : HasDerivWithinAt psi7D2 0 (Ici 1) 1 := by
        refine (hasDerivAt_const (1 : ℝ) 0).hasDerivWithinAt.congr_of_eventuallyEq ?_ (by simp [psi7D2])
        filter_upwards [self_mem_nhdsWithin] with x hx
        simp [psi7D2, mem_Ici.mp hx]
      rw [psi7D3, if_pos (Or.inr le_rfl)]
      simpa [Iic_union_Ici] using h_left.union h_right
    · have h_ev : psi7D2 =ᶠ[𝓝 u] fun _ => 0 :=
        Filter.eventually_of_mem (Ioi_mem_nhds hu1) fun x hx => if_pos (Or.inr hx.le)
      rw [psi7D3, if_pos (Or.inr hu1.le)]
      exact (hasDerivAt_const u 0).congr_of_eventuallyEq h_ev

private lemma psi7D3_continuous : Continuous psi7D3 := by
  let S : ℝ → ℝ := fun u => -840 * u * (1 - u) * (5 * u ^ 2 - 5 * u + 1)
  have hS_cont : Continuous S := by fun_prop
  have h_eq : psi7D3 = fun u => if u ≤ 0 then 0 else if u ≤ 1 then S u else 0 := by
    ext u
    dsimp [psi7D3, S]
    rcases lt_trichotomy u 0 with hu | rfl | hu
    · simp [hu.le]
    · simp
    · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
      · simp [not_le.mpr hu, not_le.mpr hu1, hu1.le]
      · simp
      · simp [not_le.mpr hu, hu1.le, not_le.mpr hu1]
  rw [h_eq]
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const (by intro u hu; subst hu; simp [S])
  refine Continuous.if_le hS_cont continuous_const continuous_id continuous_const ?_
  intro u hu; subst hu; simp [S]

private lemma psi7_iteratedDerivs :
    iteratedDeriv 1 psi7Cutoff = psi7D1 ∧
    iteratedDeriv 2 psi7Cutoff = psi7D2 ∧
    iteratedDeriv 3 psi7Cutoff = psi7D3 := by
  have h1 : deriv psi7Cutoff = psi7D1 := by ext u; exact (psi7Cutoff_hasDerivAt u).deriv
  have h2 : deriv psi7D1 = psi7D2 := by ext u; exact (psi7D1_hasDerivAt u).deriv
  have h3 : deriv psi7D2 = psi7D3 := by ext u; exact (psi7D2_hasDerivAt u).deriv
  refine ⟨?_, ?_, ?_⟩
  · rwa [iteratedDeriv_one]
  · rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h1, h2]
  · rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ,
      show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, h1, h2, h3]

/-- Helper: a continuous function on `ℝ` constant outside `[0, 1]` is bounded and uniformly continuous. -/
private lemma isBoundedUniformContinuous_of_compact_support01 {f : ℝ → ℝ}
    (hf : Continuous f) (h_out : ∀ u, u ≤ 0 ∨ 1 ≤ u → f u = 0) :
    IsBoundedUniformContinuous f := by
  have h_cpt : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  obtain ⟨x_max, _, hx_max⟩ := h_cpt.exists_isMaxOn (⟨0, left_mem_Icc.mpr zero_le_one⟩)
    (hf.abs.continuousOn)
  have h_bdd : ∀ x : ℝ, |f x| ≤ |f x_max| := fun x => by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact hx_max hx
    · rw [mem_Icc, not_and_or, not_le, not_le] at hx
      have hx_out : x ≤ 0 ∨ 1 ≤ x := hx.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le)
      rw [h_out x hx_out, abs_zero]
      exact abs_nonneg _
  have h_uc_icc : UniformContinuousOn f (Icc (-1) 2) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  have h_uc : UniformContinuous f := by
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp h_uc_icc ε hε
    refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun {x y} hxy => ?_⟩
    have hxy1 : |x - y| < 1 := lt_of_lt_of_le hxy (min_le_right _ _)
    have hxyδ : |x - y| < δ := lt_of_lt_of_le hxy (min_le_left _ _)
    by_cases hx : x ∈ Icc (-1 : ℝ) 2
    · by_cases hy : y ∈ Icc (-1 : ℝ) 2
      · exact hδ x hx y hy hxyδ
      · -- Wait: if `x ∈ [-1, 2]` and `|x - y| < 1`, then `x` could be near `-1` or `2`; both outside `[0, 1]`!
        rw [mem_Icc, not_and_or, not_le, not_le] at hy
        rcases hy with hy_lt | hy_gt
        · have hx0 : x ≤ 0 := by linarith [abs_sub_lt_iff.mp hxy1]
          have hy0 : y ≤ 0 := by linarith
          rw [h_out x (Or.inl hx0), h_out y (Or.inl hy0), dist_self]; exact hε
        · have hx1 : 1 ≤ x := by linarith [abs_sub_lt_iff.mp hxy1]
          have hy1 : 1 ≤ y := by linarith
          rw [h_out x (Or.inr hx1), h_out y (Or.inr hy1), dist_self]; exact hε
    · rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx_lt | hx_gt
      · have hy0 : y ≤ 0 := by linarith [abs_sub_lt_iff.mp hxy1]
        rw [h_out x (Or.inl (by linarith)), h_out y (Or.inl hy0), dist_self]; exact hε
      · have hy1 : 1 ≤ y := by linarith [abs_sub_lt_iff.mp hxy1]
        rw [h_out x (Or.inr (by linarith)), h_out y (Or.inr hy1), dist_self]; exact hε
  exact ⟨h_uc, |f x_max|, h_bdd⟩

/-- **Tier 2 Proof of Lemma 4 (Part 1)**: `psi7Cutoff ∈ C_B^3(ℝ)` with exact derivative sup norms
`‖ψ_7'‖_∞ = 35/16`, `‖ψ_7''‖_∞ < 7.514`, `‖ψ_7'''‖_∞ = 105/2`. -/
theorem psi7_isCBr_and_supNorms_core :
    IsCBr 3 psi7Cutoff ∧
    supNorm (iteratedDeriv 1 psi7Cutoff) = 35 / 16 ∧
    supNorm (iteratedDeriv 2 psi7Cutoff) < 7.514 ∧
    supNorm (iteratedDeriv 3 psi7Cutoff) = 105 / 2 := by
  have hD := psi7_iteratedDerivs
  have hCD3 : ContDiff ℝ 3 psi7Cutoff := by
    rw [show (3 : WithTop ℕ∞) = ((3 : ℕ) : WithTop ℕ∞) from rfl, contDiff_nat_iff_iteratedDeriv]
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · interval_cases m
      · rw [iteratedDeriv_zero]
        exact continuous_iff_continuousAt.mpr fun u => (psi7Cutoff_hasDerivAt u).continuousAt
      · rw [hD.1]
        exact continuous_iff_continuousAt.mpr fun u => (psi7D1_hasDerivAt u).continuousAt
      · rw [hD.2.1]
        exact continuous_iff_continuousAt.mpr fun u => (psi7D2_hasDerivAt u).continuousAt
      · rw [hD.2.2]
        exact psi7D3_continuous
    · interval_cases m
      · rw [iteratedDeriv_zero]
        exact fun u => (psi7Cutoff_hasDerivAt u).differentiableAt
      · rw [hD.1]
        exact fun u => (psi7D1_hasDerivAt u).differentiableAt
      · rw [hD.2.1]
        exact fun u => (psi7D2_hasDerivAt u).differentiableAt
  have h0_nn_le : ∀ u : ℝ, 0 ≤ psi7Cutoff u ∧ psi7Cutoff u ≤ 1 := by
    intro u
    dsimp [psi7Cutoff]
    split_ifs with h0 h1
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
    · have hu0 : 0 < u := lt_of_not_ge h0
      have hu1 : u < 1 := lt_of_not_ge h1
      have hfactor : 1 - 35 * u ^ 4 + 84 * u ^ 5 - 70 * u ^ 6 + 20 * u ^ 7 =
          (1 - u) ^ 4 * (1 + 4 * u + 10 * u ^ 2 + 20 * u ^ 3) := by ring
      have hfactor1 : 1 - (1 - 35 * u ^ 4 + 84 * u ^ 5 - 70 * u ^ 6 + 20 * u ^ 7) =
          u ^ 4 * (35 - 84 * u + 70 * u ^ 2 - 20 * u ^ 3) := by ring
      have hpoly2 : 35 - 84 * u + 70 * u ^ 2 - 20 * u ^ 3 =
          1 + 4 * (1 - u) + 10 * (1 - u) ^ 2 + 20 * (1 - u) ^ 3 := by ring
      have h_le1 : 0 ≤ 1 - (1 - 35 * u ^ 4 + 84 * u ^ 5 - 70 * u ^ 6 + 20 * u ^ 7) := by
        rw [hfactor1, hpoly2]
        have : 0 ≤ 1 - u := by linarith
        positivity
      rw [hfactor]
      constructor
      · positivity
      · rw [hfactor] at h_le1
        linarith
  have hBUC0 : IsBoundedUniformContinuous (iteratedDeriv 0 psi7Cutoff) := by
    rw [iteratedDeriv_zero]
    have h_diff_shifted :
        ∀ x y : ℝ, |psi7Cutoff x - psi7Cutoff y| ≤ (35 / 16 : ℝ) * |x - y| := by
      have h_bound : ∀ z : ℝ, ‖deriv psi7Cutoff z‖ ≤ 35 / 16 := fun z => by
        rw [Real.norm_eq_abs, (psi7Cutoff_hasDerivAt z).deriv]
        dsimp [psi7D1]
        split_ifs with h
        · norm_num
        · have hz0 : 0 < z := lt_of_not_ge (fun hle => h (Or.inl hle))
          have hz1 : z < 1 := lt_of_not_ge (fun hle => h (Or.inr hle))
          have hw : z * (1 - z) ≤ 1 / 4 := by nlinarith [sq_nonneg (z - 1 / 2)]
          have hw0 : 0 ≤ z * (1 - z) := mul_nonneg hz0.le (sub_nonneg.mpr hz1.le)
          rw [abs_of_nonpos (by nlinarith [pow_nonneg hw0 3])]
          have : 140 * z ^ 3 * (1 - z) ^ 3 = 140 * (z * (1 - z)) ^ 3 := by ring
          nlinarith [pow_le_pow_left₀ hw0 hw 3]
      intro x y
      have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le
        (fun z _ => (psi7Cutoff_hasDerivAt z).differentiableAt)
        (fun z _ => h_bound z) (mem_univ y) (mem_univ x)
      simpa [Real.norm_eq_abs] using hmvt
    refine ⟨Metric.uniformContinuous_iff.mpr fun ε hε => ⟨ε / (35 / 16 : ℝ), by positivity, ?_⟩, 1,
      fun x => ?_⟩
    · intro x y hxy
      rw [Real.dist_eq] at hxy ⊢
      have := h_diff_shifted x y
      nlinarith
    · rw [abs_of_nonneg (h0_nn_le x).1]
      exact (h0_nn_le x).2
  have hBUC1 : IsBoundedUniformContinuous (iteratedDeriv 1 psi7Cutoff) := by
    rw [hD.1]
    exact isBoundedUniformContinuous_of_compact_support01
      (continuous_iff_continuousAt.mpr fun u => (psi7D1_hasDerivAt u).continuousAt)
      (fun u hu => if_pos hu)
  have hBUC2 : IsBoundedUniformContinuous (iteratedDeriv 2 psi7Cutoff) := by
    rw [hD.2.1]
    exact isBoundedUniformContinuous_of_compact_support01
      (continuous_iff_continuousAt.mpr fun u => (psi7D2_hasDerivAt u).continuousAt)
      (fun u hu => if_pos hu)
  have hBUC3 : IsBoundedUniformContinuous (iteratedDeriv 3 psi7Cutoff) := by
    rw [hD.2.2]
    exact isBoundedUniformContinuous_of_compact_support01 psi7D3_continuous
      (fun u hu => if_pos hu)
  have hIsCBr : IsCBr 3 psi7Cutoff := by
    refine ⟨hCD3, fun k hk => ?_⟩
    interval_cases k
    · exact hBUC0
    · exact hBUC1
    · exact hBUC2
    · exact hBUC3
  -- Now prove exact sup norms
  have h_sup1 : supNorm (iteratedDeriv 1 psi7Cutoff) = 35 / 16 := by
    rw [supNorm, hD.1]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun u => ?_
      dsimp [psi7D1]
      split_ifs with h
      · norm_num
      · have hu0 : 0 < u := lt_of_not_ge (fun hle => h (Or.inl hle))
        have hu1 : u < 1 := lt_of_not_ge (fun hle => h (Or.inr hle))
        have hw : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
        have hw0 : 0 ≤ u * (1 - u) := mul_nonneg hu0.le (sub_nonneg.mpr hu1.le)
        rw [abs_of_nonpos (by nlinarith [pow_nonneg hw0 3])]
        have : 140 * u ^ 3 * (1 - u) ^ 3 = 140 * (u * (1 - u)) ^ 3 := by ring
        nlinarith [pow_le_pow_left₀ hw0 hw 3]
    · have hBdd : BddAbove (range fun u : ℝ => |psi7D1 u|) := by
        rcases hBUC1.2 with ⟨C, hC⟩
        exact ⟨C, by rintro _ ⟨u, rfl⟩; simpa [hD.1] using hC u⟩
      have h_at_half : |psi7D1 (1 / 2)| = 35 / 16 := by
        norm_num [psi7D1]
      exact h_at_half ▸ le_ciSup hBdd (1 / 2)
  have h_sup2 : supNorm (iteratedDeriv 2 psi7Cutoff) < 7.514 := by
    rw [supNorm, hD.2.1]
    have h_le : (⨆ u : ℝ, |psi7D2 u|) ≤ 7.5135 := by
      refine ciSup_le fun u => ?_
      dsimp [psi7D2]
      split_ifs with h
      · norm_num
      · have hu0 : 0 < u := lt_of_not_ge (fun hle => h (Or.inl hle))
        have hu1 : u < 1 := lt_of_not_ge (fun hle => h (Or.inr hle))
        let w : ℝ := u * (1 - u)
        have hw0 : 0 ≤ w := mul_nonneg hu0.le (sub_nonneg.mpr hu1.le)
        have hid : 1 / 3125 - w ^ 4 * (1 - 4 * w) =
            (1 / 3125 : ℝ) * (5 * w - 1) ^ 2 * (500 * w ^ 3 + 75 * w ^ 2 + 10 * w + 1) := by ring
        have h_nonneg_rhs : 0 ≤ (1 / 3125 : ℝ) * (5 * w - 1) ^ 2 *
            (500 * w ^ 3 + 75 * w ^ 2 + 10 * w + 1) := by positivity
        have hw_bd : w ^ 4 * (1 - 4 * w) ≤ 1 / 3125 := by linarith
        have hsq_id : (psi7D2 u) ^ 2 = 420 ^ 2 * (w ^ 4 * (1 - 4 * w)) := by
          dsimp [psi7D2, w]
          rw [if_neg h]
          ring
        have hsq_le : (psi7D2 u) ^ 2 ≤ 7.5135 ^ 2 := by
          rw [hsq_id]
          nlinarith
        have h_abs_le : |psi7D2 u| ≤ 7.5135 :=
          abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by norm_num))
        simpa [psi7D2, h] using h_abs_le
    linarith
  have h_sup3 : supNorm (iteratedDeriv 3 psi7Cutoff) = 105 / 2 := by
    rw [supNorm, hD.2.2]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun u => ?_
      dsimp [psi7D3]
      split_ifs with h
      · norm_num
      · have hu0 : 0 < u := lt_of_not_ge (fun hle => h (Or.inl hle))
        have hu1 : u < 1 := lt_of_not_ge (fun hle => h (Or.inr hle))
        let w : ℝ := u * (1 - u)
        have hw0 : 0 ≤ w := mul_nonneg hu0.le (sub_nonneg.mpr hu1.le)
        have hw14 : w ≤ 1 / 4 := by dsimp [w]; nlinarith [sq_nonneg (u - 1 / 2)]
        have h_upper_w : w * (1 - 5 * w) ≤ 1 / 20 := by
          have : 1 / 20 - w * (1 - 5 * w) = (1 / 20 : ℝ) * (10 * w - 1) ^ 2 := by ring
          nlinarith [sq_nonneg (10 * w - 1)]
        have h_lower_w : -(1 / 16 : ℝ) ≤ w * (1 - 5 * w) := by
          have : w * (1 - 5 * w) + 1 / 16 = (1 / 16 : ℝ) * (1 - 4 * w) * (20 * w + 1) := by ring
          have hpos1 : 0 ≤ 1 - 4 * w := by linarith
          have hpos2 : 0 ≤ 20 * w + 1 := by linarith
          nlinarith [mul_nonneg hpos1 hpos2]
        have h_eq : -840 * u * (1 - u) * (5 * u ^ 2 - 5 * u + 1) = -840 * (w * (1 - 5 * w)) := by
          dsimp [w]; ring
        rw [h_eq, abs_mul, show |(-840 : ℝ)| = 840 by norm_num]
        have h_abs_w : |w * (1 - 5 * w)| ≤ 1 / 16 := abs_le.mpr ⟨h_lower_w, by linarith⟩
        linarith
    · have hBdd : BddAbove (range fun u : ℝ => |psi7D3 u|) := by
        rcases hBUC3.2 with ⟨C, hC⟩
        exact ⟨C, by rintro _ ⟨u, rfl⟩; simpa [hD.2.2] using hC u⟩
      have h_at_half : |psi7D3 (1 / 2)| = 105 / 2 := by
        norm_num [psi7D3]
      exact h_at_half ▸ le_ciSup hBdd (1 / 2)
  exact ⟨hIsCBr, h_sup1, h_sup2, h_sup3⟩

/-- `psi7Cutoff` is antitone and takes values in `[0, 1]`. -/
lemma psi7_antitone_and_bounds :
    Antitone psi7Cutoff ∧ ∀ u : ℝ, 0 ≤ psi7Cutoff u ∧ psi7Cutoff u ≤ 1 := by
  have hD := psi7_iteratedDerivs
  have h_deriv_nonpos : ∀ u : ℝ, deriv psi7Cutoff u ≤ 0 := fun u => by
    rw [(psi7Cutoff_hasDerivAt u).deriv]
    dsimp [psi7D1]
    split_ifs with h
    · exact le_rfl
    · have hu0 : 0 < u := lt_of_not_ge (fun hle => h (Or.inl hle))
      have hu1 : u < 1 := lt_of_not_ge (fun hle => h (Or.inr hle))
      have hu1_nn : 0 ≤ 1 - u := by linarith
      nlinarith [pow_nonneg hu0.le 3, pow_nonneg hu1_nn 3]
  have h_anti : Antitone psi7Cutoff := by
    intro a b hab
    exact image_le_of_deriv_right_le_deriv_boundary
      (f := psi7Cutoff) (f' := deriv psi7Cutoff) (B := fun _ => psi7Cutoff a) (B' := fun _ => 0)
      (fun x _ => (psi7Cutoff_hasDerivAt x).continuousAt.continuousWithinAt)
      (fun x _ => ((psi7Cutoff_hasDerivAt x).congr_deriv (psi7Cutoff_hasDerivAt x).deriv.symm).hasDerivWithinAt)
      le_rfl
      continuousOn_const
      (fun x _ => hasDerivWithinAt_const x (Ici x) (psi7Cutoff a))
      (fun x _ => h_deriv_nonpos x)
      (right_mem_Icc.mpr hab)
  refine ⟨h_anti, fun u => ?_⟩
  rcases le_total u 0 with hu0 | hu0
  · dsimp [psi7Cutoff]; simp [hu0]
  · rcases le_total 1 u with hu1 | hu1
    · have h0 : psi7Cutoff 0 = 1 := by norm_num [psi7Cutoff]
      have h_val : 0 ≤ psi7Cutoff u := by
        dsimp [psi7Cutoff]
        by_cases h0' : u ≤ 0
        · rw [if_pos h0']; exact zero_le_one
        · rw [if_neg h0', if_pos hu1]
      exact ⟨h_val, le_trans (h_anti hu0) h0.le⟩
    · have h0 : psi7Cutoff 0 = 1 := by norm_num [psi7Cutoff]
      have h1 : psi7Cutoff 1 = 0 := by norm_num [psi7Cutoff]
      exact ⟨h1 ▸ h_anti hu1, h0 ▸ h_anti hu0⟩

private lemma trotterOp_abs_le_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : Ω → ℝ) (F : ℝ → ℝ) (hF : ∀ y, |F y| ≤ 1) (t : ℝ) :
    |trotterOp μ Z F t| ≤ 1 := by
  by_cases h_int : Integrable (fun ω => F (t + Z ω)) μ
  · rw [trotterOp]
    calc |∫ ω, F (t + Z ω) ∂μ|
        ≤ ∫ ω, |F (t + Z ω)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ := integral_mono h_int.abs (integrable_const 1) fun ω => hF _
      _ = 1 := by simp
  · rw [trotterOp, integral_undef h_int, abs_zero]
    exact zero_le_one

/-- **Tier 2 Proof of Lemma 4 (Part 2)**: Trotter-to-Kolmogorov smoothing inequality via `psi7Cutoff`. -/
theorem trotter_kolmogorov_smoothing_core {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Xstar : Ω → ℝ)
    (hXstar : ProbabilityTheory.HasLaw Xstar (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)) μ)
    (W : Ω → ℝ) (hWm : Measurable W) {h : ℝ} (hh : 0 < h) :
    kolmogorovDist μ W Xstar ≤
      trotterDist μ W Xstar (fun y => psi7Cutoff (y / h)) + h / Real.sqrt (2 * Real.pi) := by
  obtain ⟨_, h_bd⟩ := psi7_antitone_and_bounds
  have h_psi_cont : Continuous psi7Cutoff :=
    continuous_iff_continuousAt.mpr fun u => (psi7Cutoff_hasDerivAt u).continuousAt
  let Xstar' : Ω → ℝ := hXstar.aemeasurable.mk Xstar
  have hXstar'_ae : Xstar =ᵐ[μ] Xstar' := hXstar.aemeasurable.ae_eq_mk
  have hXstar'_m : Measurable Xstar' := hXstar.aemeasurable.measurable_mk
  have hXstar'_map : μ.map Xstar' = ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0) :=
    (Measure.map_congr hXstar'_ae).symm.trans hXstar.map_eq
  have h_cdf_ae : ∀ c : ℝ, cdfOf μ Xstar c = cdfOf μ Xstar' c := fun c => by
    rw [cdfOf, cdfOf]
    congr 1
    refine measure_congr ?_
    filter_upwards [hXstar'_ae] with ω hω
    simp [hω]
  have h_top_ae : ∀ (f : ℝ → ℝ) (t : ℝ), trotterOp μ Xstar f t = trotterOp μ Xstar' f t := by
    intro f t
    refine integral_congr_ae ?_
    filter_upwards [hXstar'_ae] with ω hω
    simp [hω]
  have h_kolm_eq : kolmogorovDist μ W Xstar = kolmogorovDist μ W Xstar' := by
    simp only [kolmogorovDist, h_cdf_ae]
  have h_dt_eq : trotterDist μ W Xstar (fun y => psi7Cutoff (y / h)) =
      trotterDist μ W Xstar' (fun y => psi7Cutoff (y / h)) := by
    simp only [trotterDist]
    congr 1; ext t
    rw [h_top_ae]
  rw [h_kolm_eq, h_dt_eq]
  -- Standard normal density bound `normalPdf z ≤ 1 / √(2π)`
  have h_pdf_le : ∀ z : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 z ≤ 1 / Real.sqrt (2 * Real.pi) := by
    intro z
    rw [← normalPdf_eq_gaussianPDFReal, normalPdf, div_eq_mul_one_div]
    refine mul_le_of_le_one_left (by positivity) ?_
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
  have h_slab : ∀ a b : ℝ, a ≤ b →
      (μ {ω | a < Xstar' ω ∧ Xstar' ω ≤ b}).toReal ≤ (b - a) / Real.sqrt (2 * Real.pi) := by
    intro a b hab
    have h_meas_eq : μ {ω | a < Xstar' ω ∧ Xstar' ω ≤ b} =
        (ProbabilityTheory.gaussianReal 0 1) (Ioc a b) := by
      have hpre : {ω | a < Xstar' ω ∧ Xstar' ω ≤ b} = Xstar' ⁻¹' Ioc a b := rfl
      rw [hpre, ← hXstar'_map, Measure.map_apply hXstar'_m measurableSet_Ioc]
    rw [h_meas_eq, ProbabilityTheory.gaussianReal_apply_eq_integral 0 one_ne_zero (Ioc a b)]
    have h_int : ∫ x in Ioc a b, ProbabilityTheory.gaussianPDFReal 0 1 x ≤
        (b - a) / Real.sqrt (2 * Real.pi) := by
      calc ∫ x in Ioc a b, ProbabilityTheory.gaussianPDFReal 0 1 x
          ≤ ∫ _ in Ioc a b, (1 / Real.sqrt (2 * Real.pi)) :=
            integral_mono_of_nonneg (ae_of_all _ (ProbabilityTheory.gaussianPDFReal_nonneg 0 1))
              (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              (ae_of_all _ h_pdf_le)
        _ = (b - a) / Real.sqrt (2 * Real.pi) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab]
            ring
    rw [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ =>
      ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)]
    exact h_int
  have h_trans_inv : ∀ x : ℝ,
      trotterDist μ W Xstar' (fun y => psi7Cutoff ((y - x) / h)) =
        trotterDist μ W Xstar' (fun y => psi7Cutoff (y / h)) := by
    intro x
    simp only [trotterDist, trotterOp]
    have h_eq : ∀ t : ℝ,
        |(∫ ω, psi7Cutoff ((t + W ω - x) / h) ∂μ) - (∫ ω, psi7Cutoff ((t + Xstar' ω - x) / h) ∂μ)| =
        |(∫ ω, psi7Cutoff (((t - x) + W ω) / h) ∂μ) - (∫ ω, psi7Cutoff (((t - x) + Xstar' ω) / h) ∂μ)| := by
      intro t
      congr 2 <;> refine integral_congr_ae (ae_of_all _ fun ω => ?_) <;> ring_nf
    simp_rw [h_eq]
    have hBdd1 : BddAbove (range fun s : ℝ =>
        |(∫ ω, psi7Cutoff ((s + W ω) / h) ∂μ) - (∫ ω, psi7Cutoff ((s + Xstar' ω) / h) ∂μ)|) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨s, rfl⟩
      calc |(∫ ω, psi7Cutoff ((s + W ω) / h) ∂μ) - (∫ ω, psi7Cutoff ((s + Xstar' ω) / h) ∂μ)|
          ≤ |∫ ω, psi7Cutoff ((s + W ω) / h) ∂μ| + |∫ ω, psi7Cutoff ((s + Xstar' ω) / h) ∂μ| :=
            abs_sub _ _
        _ ≤ 1 + 1 := add_le_add
            (trotterOp_abs_le_one μ W (fun y => psi7Cutoff (y / h))
              (fun y => by rw [abs_of_nonneg (h_bd _).1]; exact (h_bd _).2) s)
            (trotterOp_abs_le_one μ Xstar' (fun y => psi7Cutoff (y / h))
              (fun y => by rw [abs_of_nonneg (h_bd _).1]; exact (h_bd _).2) s)
        _ = 2 := by norm_num
    have hBdd2 : BddAbove (range fun s : ℝ =>
        |(∫ ω, psi7Cutoff (((s - x) + W ω) / h) ∂μ) - (∫ ω, psi7Cutoff (((s - x) + Xstar' ω) / h) ∂μ)|) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨s, rfl⟩
      calc |(∫ ω, psi7Cutoff (((s - x) + W ω) / h) ∂μ) - (∫ ω, psi7Cutoff (((s - x) + Xstar' ω) / h) ∂μ)|
          ≤ |∫ ω, psi7Cutoff (((s - x) + W ω) / h) ∂μ| + |∫ ω, psi7Cutoff (((s - x) + Xstar' ω) / h) ∂μ| :=
            abs_sub _ _
        _ ≤ 1 + 1 := add_le_add
            (trotterOp_abs_le_one μ W (fun y => psi7Cutoff (y / h))
              (fun y => by rw [abs_of_nonneg (h_bd _).1]; exact (h_bd _).2) (s - x))
            (trotterOp_abs_le_one μ Xstar' (fun y => psi7Cutoff (y / h))
              (fun y => by rw [abs_of_nonneg (h_bd _).1]; exact (h_bd _).2) (s - x))
        _ = 2 := by norm_num
    refine le_antisymm ?_ ?_
    · exact ciSup_le fun t => le_ciSup hBdd1 (t - x)
    · exact ciSup_le fun t => by simpa only [add_sub_cancel_right] using le_ciSup hBdd2 (t + x)
  -- Now prove pointwise CDF difference bound for every `x : ℝ`
  rw [kolmogorovDist]
  refine ciSup_le fun x => ?_
  let fU : ℝ → ℝ := fun y => psi7Cutoff ((y - x) / h)
  let fL : ℝ → ℝ := fun y => psi7Cutoff ((y - (x - h)) / h)
  have hfU_bdd : ∀ y : ℝ, |fU y| ≤ 1 := fun y => by
    dsimp [fU]; rw [abs_of_nonneg (h_bd _).1]; exact (h_bd _).2
  have hfL_bdd : ∀ y : ℝ, |fL y| ≤ 1 := fun y => by
    dsimp [fL]; rw [abs_of_nonneg (h_bd _).1]; exact (h_bd _).2
  have hind_le_fU : ∀ y : ℝ, (Iic x).indicator (fun _ => (1 : ℝ)) y ≤ fU y := fun y => by
    by_cases hy : y ≤ x
    · rw [indicator_of_mem hy]
      have hy0 : (y - x) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hh.le
      dsimp [fU, psi7Cutoff]; simp [hy0]
    · rw [indicator_of_notMem hy]
      exact (h_bd _).1
  have hfL_le_ind : ∀ y : ℝ, fL y ≤ (Iic x).indicator (fun _ => (1 : ℝ)) y := fun y => by
    by_cases hy : y ≤ x
    · rw [indicator_of_mem hy]
      exact (h_bd _).2
    · rw [indicator_of_notMem hy]
      have hy1 : 1 ≤ (y - (x - h)) / h := (one_le_div hh).mpr (by linarith [not_le.mp hy])
      dsimp [fL, psi7Cutoff]
      have hy0 : ¬ ((y - (x - h)) / h ≤ 0) := by linarith
      simp [hy0, hy1]
  have hfU_le_ind_xh : ∀ y : ℝ, fU y ≤ (Iic (x + h)).indicator (fun _ => (1 : ℝ)) y := fun y => by
    by_cases hy : y ≤ x + h
    · rw [indicator_of_mem hy]; exact (h_bd _).2
    · rw [indicator_of_notMem hy]
      have hy1 : 1 ≤ (y - x) / h := (one_le_div hh).mpr (by linarith [not_le.mp hy])
      have hy0 : ¬ ((y - x) / h ≤ 0) := by linarith
      dsimp [fU, psi7Cutoff]; simp [hy0, hy1]
  have hind_xmh_le_fL : ∀ y : ℝ, (Iic (x - h)).indicator (fun _ => (1 : ℝ)) y ≤ fL y := fun y => by
    by_cases hy : y ≤ x - h
    · rw [indicator_of_mem hy]
      have hy0 : (y - (x - h)) / h ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hh.le
      dsimp [fL, psi7Cutoff]; simp [hy0]
    · rw [indicator_of_notMem hy]; exact (h_bd _).1
  have h_cdf_eq : ∀ (Z : Ω → ℝ) (hZm : Measurable Z) (c : ℝ),
      cdfOf μ Z c = ∫ ω, (Iic c).indicator (fun _ => (1 : ℝ)) (Z ω) ∂μ := by
    intro Z hZm c
    have h_pre : (fun ω => (Iic c).indicator (fun _ => (1 : ℝ)) (Z ω)) =
        (Z ⁻¹' Iic c).indicator 1 := by
      ext ω; by_cases hω : Z ω ≤ c <;> simp [hω]
    rw [h_pre, integral_indicator_one (hZm measurableSet_Iic), cdfOf]
    rfl
  have h_upper : cdfOf μ W x - cdfOf μ Xstar' x ≤
      trotterDist μ W Xstar' (fun y => psi7Cutoff (y / h)) + h / Real.sqrt (2 * Real.pi) := by
    have hW_int : Integrable (fun ω => fU (W ω)) μ :=
      Integrable.of_bound
        ((h_psi_cont.measurable.comp ((hWm.sub_const x).div_const h)).aestronglyMeasurable) 1
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hfU_bdd _)
    have hX_int : Integrable (fun ω => fU (Xstar' ω)) μ :=
      Integrable.of_bound
        ((h_psi_cont.measurable.comp ((hXstar'_m.sub_const x).div_const h)).aestronglyMeasurable) 1
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hfU_bdd _)
    have h_ind_W_int : Integrable (fun ω => (Iic x).indicator (fun _ => (1 : ℝ)) (W ω)) μ :=
      Integrable.of_bound
        (((measurable_const.indicator measurableSet_Iic).comp hWm).aestronglyMeasurable) 1
        (ae_of_all _ fun ω => by by_cases hω : W ω ≤ x <;> simp [hω])
    have h_ind_X_int : Integrable (fun ω => (Iic (x + h)).indicator (fun _ => (1 : ℝ)) (Xstar' ω)) μ :=
      Integrable.of_bound
        (((measurable_const.indicator measurableSet_Iic).comp hXstar'_m).aestronglyMeasurable) 1
        (ae_of_all _ fun ω => by by_cases hω : Xstar' ω ≤ x + h <;> simp [hω])
    have h_w_le : cdfOf μ W x ≤ ∫ ω, fU (W ω) ∂μ := by
      rw [h_cdf_eq W hWm x]
      exact integral_mono h_ind_W_int hW_int fun ω => hind_le_fU (W ω)
    have h_x_le : ∫ ω, fU (Xstar' ω) ∂μ ≤ cdfOf μ Xstar' (x + h) := by
      rw [h_cdf_eq Xstar' hXstar'_m (x + h)]
      exact integral_mono hX_int h_ind_X_int fun ω => hfU_le_ind_xh (Xstar' ω)
    have h_cdf_diff : cdfOf μ Xstar' (x + h) - cdfOf μ Xstar' x ≤ h / Real.sqrt (2 * Real.pi) := by
      have hsub : {ω | Xstar' ω ≤ x} ⊆ {ω | Xstar' ω ≤ x + h} := by
        intro ω hω
        change Xstar' ω ≤ x at hω
        change Xstar' ω ≤ x + h
        linarith
      have hsdiff : {ω | Xstar' ω ≤ x + h} \ {ω | Xstar' ω ≤ x} = {ω | x < Xstar' ω ∧ Xstar' ω ≤ x + h} := by
        ext ω; simp only [mem_diff, mem_ofPred_eq, not_le]; exact and_comm
      have hm1 : MeasurableSet {ω | Xstar' ω ≤ x} := measurableSet_le hXstar'_m measurable_const
      rw [cdfOf, cdfOf, ← ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top μ _),
        ← measure_sdiff hsub hm1.nullMeasurableSet (measure_ne_top μ _), hsdiff]
      simpa [add_sub_cancel_left] using h_slab x (x + h) (by linarith)
    have h_dt : (∫ ω, fU (W ω) ∂μ) - (∫ ω, fU (Xstar' ω) ∂μ) ≤
        trotterDist μ W Xstar' (fun y => psi7Cutoff (y / h)) := by
      rw [← h_trans_inv x]
      have hBdd_dt : BddAbove (range fun t : ℝ => |trotterOp μ W fU t - trotterOp μ Xstar' fU t|) := by
        refine ⟨2, ?_⟩
        rintro _ ⟨t, rfl⟩
        calc |trotterOp μ W fU t - trotterOp μ Xstar' fU t|
            ≤ |trotterOp μ W fU t| + |trotterOp μ Xstar' fU t| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add
              (trotterOp_abs_le_one μ W fU hfU_bdd t)
              (trotterOp_abs_le_one μ Xstar' fU hfU_bdd t)
          _ = 2 := by norm_num
      have h_t0 := le_ciSup hBdd_dt 0
      simp only [trotterOp, zero_add] at h_t0
      exact le_trans (le_abs_self _) h_t0
    linarith
  have h_lower : cdfOf μ Xstar' x - cdfOf μ W x ≤
      trotterDist μ W Xstar' (fun y => psi7Cutoff (y / h)) + h / Real.sqrt (2 * Real.pi) := by
    have hW_int : Integrable (fun ω => fL (W ω)) μ :=
      Integrable.of_bound
        ((h_psi_cont.measurable.comp ((hWm.sub_const (x - h)).div_const h)).aestronglyMeasurable) 1
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hfL_bdd _)
    have hX_int : Integrable (fun ω => fL (Xstar' ω)) μ :=
      Integrable.of_bound
        ((h_psi_cont.measurable.comp ((hXstar'_m.sub_const (x - h)).div_const h)).aestronglyMeasurable) 1
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hfL_bdd _)
    have h_ind_W_int : Integrable (fun ω => (Iic x).indicator (fun _ => (1 : ℝ)) (W ω)) μ :=
      Integrable.of_bound
        (((measurable_const.indicator measurableSet_Iic).comp hWm).aestronglyMeasurable) 1
        (ae_of_all _ fun ω => by by_cases hω : W ω ≤ x <;> simp [hω])
    have h_ind_X_int : Integrable (fun ω => (Iic (x - h)).indicator (fun _ => (1 : ℝ)) (Xstar' ω)) μ :=
      Integrable.of_bound
        (((measurable_const.indicator measurableSet_Iic).comp hXstar'_m).aestronglyMeasurable) 1
        (ae_of_all _ fun ω => by by_cases hω : Xstar' ω ≤ x - h <;> simp [hω])
    have h_le_w : ∫ ω, fL (W ω) ∂μ ≤ cdfOf μ W x := by
      rw [h_cdf_eq W hWm x]
      exact integral_mono hW_int h_ind_W_int fun ω => hfL_le_ind (W ω)
    have h_le_x : cdfOf μ Xstar' (x - h) ≤ ∫ ω, fL (Xstar' ω) ∂μ := by
      rw [h_cdf_eq Xstar' hXstar'_m (x - h)]
      exact integral_mono h_ind_X_int hX_int fun ω => hind_xmh_le_fL (Xstar' ω)
    have h_cdf_diff : cdfOf μ Xstar' x - cdfOf μ Xstar' (x - h) ≤ h / Real.sqrt (2 * Real.pi) := by
      have hsub : {ω | Xstar' ω ≤ x - h} ⊆ {ω | Xstar' ω ≤ x} := by
        intro ω hω
        change Xstar' ω ≤ x - h at hω
        change Xstar' ω ≤ x
        linarith
      have hsdiff : {ω | Xstar' ω ≤ x} \ {ω | Xstar' ω ≤ x - h} = {ω | x - h < Xstar' ω ∧ Xstar' ω ≤ x} := by
        ext ω; simp only [mem_diff, mem_ofPred_eq, not_le]; exact and_comm
      have hm1 : MeasurableSet {ω | Xstar' ω ≤ x - h} := measurableSet_le hXstar'_m measurable_const
      rw [cdfOf, cdfOf, ← ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top μ _),
        ← measure_sdiff hsub hm1.nullMeasurableSet (measure_ne_top μ _), hsdiff]
      simpa [sub_sub_cancel] using h_slab (x - h) x (by linarith)
    have h_dt : (∫ ω, fL (Xstar' ω) ∂μ) - (∫ ω, fL (W ω) ∂μ) ≤
        trotterDist μ W Xstar' (fun y => psi7Cutoff (y / h)) := by
      rw [← h_trans_inv (x - h)]
      have hBdd_dt : BddAbove (range fun t : ℝ => |trotterOp μ W fL t - trotterOp μ Xstar' fL t|) := by
        refine ⟨2, ?_⟩
        rintro _ ⟨t, rfl⟩
        calc |trotterOp μ W fL t - trotterOp μ Xstar' fL t|
            ≤ |trotterOp μ W fL t| + |trotterOp μ Xstar' fL t| := abs_sub _ _
          _ ≤ 1 + 1 := add_le_add
              (trotterOp_abs_le_one μ W fL hfL_bdd t)
              (trotterOp_abs_le_one μ Xstar' fL hfL_bdd t)
          _ = 2 := by norm_num
      have h_t0 := le_ciSup hBdd_dt 0
      simp only [trotterOp, zero_add] at h_t0
      rw [abs_sub_comm] at h_t0
      exact le_trans (le_abs_self _) h_t0
    linarith
  exact abs_le.mpr ⟨by linarith, h_upper⟩

#print axioms psi7_isCBr_and_supNorms_core
#print axioms trotter_kolmogorov_smoothing_core

/-! ### Section 5: Core of Theorem 2 (Exact rate-optimization & numerical constant inequalities) -/

/-- Exact optimization bound for the tight Kolmogorov `κ^{1/4}` rate (`2.19` constant when `κ ≤ 0.0034`). -/
theorem kolm_kappa_rate_const_tight {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 0.0034) :
    let A₁ : ℝ := 2 * (35 / 16 : ℝ) + 7.514 + (1 / 2 : ℝ) * (105 / 2)
    let h : ℝ := (3 * A₁ * Real.sqrt (2 * Real.pi) * κ) ^ (1 / 4 : ℝ)
    0 < h ∧ h ≤ 1 ∧ A₁ * κ / h ^ 3 + h / Real.sqrt (2 * Real.pi) ≤ 2.19 * κ ^ (1 / 4 : ℝ) := by
  intro A₁ h
  have hA₁_eq : A₁ = 38.139 := by dsimp [A₁]; norm_num
  have hs2π_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hh_pos : 0 < h := Real.rpow_pos_of_pos (by positivity) _
  have hpi_ub : 2 * Real.pi < 6.2832 := by linarith [Real.pi_lt_d4]
  have hpi_lb : 6.283 < 2 * Real.pi := by linarith [Real.pi_gt_d4]
  have hs2π_ub : Real.sqrt (2 * Real.pi) < 2.5067 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [show (6.2832 : ℝ) < 2.5067 ^ 2 by norm_num]
  have hs2π_lb : 2.5065 < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [show (2.5065 : ℝ) ^ 2 < 6.283 by norm_num]
  have hh4 : h ^ (4 : ℝ) = 3 * A₁ * Real.sqrt (2 * Real.pi) * κ := by
    dsimp [h]
    rw [← Real.rpow_mul (by positivity)]
    norm_num
  have hh4_nat : h ^ 4 = 3 * A₁ * Real.sqrt (2 * Real.pi) * κ := by
    simpa [Real.rpow_natCast] using hh4
  have hh4_le_one : h ^ 4 ≤ 1 := by
    rw [hh4_nat, hA₁_eq]
    nlinarith
  have hh_le_one : h ≤ 1 := by
    by_contra hgt
    have h1lt : 1 < h := lt_of_not_ge hgt
    have : 1 < h ^ 4 := one_lt_pow₀ h1lt (by norm_num)
    linarith
  refine ⟨hh_pos, hh_le_one, ?_⟩
  have h_eq : A₁ * κ / h ^ 3 + h / Real.sqrt (2 * Real.pi) =
      (4 / 3 : ℝ) * h / Real.sqrt (2 * Real.pi) := by
    have hAκ : A₁ * κ = h ^ 4 / (3 * Real.sqrt (2 * Real.pi)) := by
      rw [hh4_nat]; field_simp
    rw [hAκ]
    field_simp
    ring
  rw [h_eq]
  have h_pow4 : ((4 / 3 : ℝ) * h / Real.sqrt (2 * Real.pi)) ^ 4 ≤ (2.19 * κ ^ (1 / 4 : ℝ)) ^ 4 := by
    have hrhs : (2.19 * κ ^ (1 / 4 : ℝ)) ^ 4 = 2.19 ^ 4 * κ := by
      rw [mul_pow, ← Real.rpow_natCast (κ ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hκ0.le]
      norm_num
    have hlhs : ((4 / 3 : ℝ) * h / Real.sqrt (2 * Real.pi)) ^ 4 =
        (256 / 81 : ℝ) * h ^ 4 / (2 * Real.pi) ^ 2 := by
      have hsq : (Real.sqrt (2 * Real.pi)) ^ 4 = (2 * Real.pi) ^ 2 := by
        calc (Real.sqrt (2 * Real.pi)) ^ 4 = ((Real.sqrt (2 * Real.pi)) ^ 2) ^ 2 := by ring
          _ = (2 * Real.pi) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      rw [div_pow, mul_pow, hsq]; ring
    rw [hrhs, hlhs, hh4_nat, hA₁_eq]
    rw [div_le_iff₀ (sq_pos_of_pos (by positivity))]
    have h_num_bound : (256 / 81 : ℝ) * (3 * 38.139 * Real.sqrt (2 * Real.pi) * κ) ≤
        (256 / 81 : ℝ) * (3 * 38.139 * 2.5067 * κ) := by nlinarith
    have h_den_bound : 2.19 ^ 4 * κ * (6.283 : ℝ) ^ 2 ≤ 2.19 ^ 4 * κ * (2 * Real.pi) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hpi_lb.le 2) (by positivity)
    have h_num_const : (256 / 81 : ℝ) * (3 * 38.139 * 2.5067) ≤ 2.19 ^ 4 * 6.283 ^ 2 := by
      norm_num
    nlinarith [mul_le_mul_of_nonneg_right h_num_const hκ0.le]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h_pow4

/-- Exact global `4.12` constant check above the optimal threshold `κ > 0.00348`. -/
theorem kolm_kappa_rate_const_global {κ : ℝ} (hκ : 0.00348 < κ) :
    (1 : ℝ) ≤ 4.12 * κ ^ (1 / 4 : ℝ) := by
  have h1 : (1 : ℝ) ≤ 4.12 ^ 4 * 0.00348 := by norm_num
  have h2 : (1 : ℝ) < 4.12 ^ 4 * κ := by nlinarith
  have hκ0 : 0 < κ := by linarith
  have h_rpow : (1 : ℝ) ^ (1 / 4 : ℝ) ≤ (4.12 ^ 4 * κ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (by norm_num) h2.le (by norm_num)
  rw [Real.one_rpow, Real.mul_rpow (by norm_num) hκ0.le,
    ← Real.rpow_natCast 4.12 4, ← Real.rpow_mul (by norm_num)] at h_rpow
  simpa using h_rpow

/-- Exact third pseudo-moment Kolmogorov constant (`2.00`). -/
theorem kolm_lambda_rate_const {L : ℝ} (hL : 0 < L) :
    let A₃ : ℝ := 26.25
    let h : ℝ := (3 * A₃ * Real.sqrt (2 * Real.pi) * L) ^ (1 / 4 : ℝ)
    A₃ * L / h ^ 3 + h / Real.sqrt (2 * Real.pi) ≤ 2.00 * L ^ (1 / 4 : ℝ) := by
  intro A₃ h
  have hs2π_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hh_pos : 0 < h := Real.rpow_pos_of_pos (by positivity) _
  have hh4 : h ^ 4 = 3 * A₃ * Real.sqrt (2 * Real.pi) * L := by
    have hr := Real.rpow_mul (by positivity : 0 ≤ 3 * A₃ * Real.sqrt (2 * Real.pi) * L) (1 / 4 : ℝ) 4
    have h4eq : (1 / 4 : ℝ) * 4 = 1 := by norm_num
    rw [h4eq, Real.rpow_one] at hr
    simpa [h, Real.rpow_natCast] using hr.symm
  have h_eq : A₃ * L / h ^ 3 + h / Real.sqrt (2 * Real.pi) =
      (4 / 3 : ℝ) * h / Real.sqrt (2 * Real.pi) := by
    have hAL : A₃ * L = h ^ 4 / (3 * Real.sqrt (2 * Real.pi)) := by
      rw [hh4]; field_simp
    rw [hAL]
    field_simp
    ring
  rw [h_eq]
  -- Equivalence by raising positive quantities to the 4th power:
  -- `((4/3) * h / √(2π)) ^ 4 ≤ (2.00 * L ^ (1/4)) ^ 4`
  have h_pi_lb : 6.283 < 2 * Real.pi := by linarith [Real.pi_gt_d4]
  have hs2π_lb : 2.5065 < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [show (2.5065 : ℝ) ^ 2 < 6.283 by norm_num]
  have h_pow4 : ((4 / 3 : ℝ) * h / Real.sqrt (2 * Real.pi)) ^ 4 ≤ (2.00 * L ^ (1 / 4 : ℝ)) ^ 4 := by
    have hrhs : (2.00 * L ^ (1 / 4 : ℝ)) ^ 4 = 16 * L := by
      rw [mul_pow, ← Real.rpow_natCast (L ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hL.le]
      norm_num
    have hlhs : ((4 / 3 : ℝ) * h / Real.sqrt (2 * Real.pi)) ^ 4 =
        (256 / 81 : ℝ) * h ^ 4 / (2 * Real.pi) ^ 2 := by
      have hsq : (Real.sqrt (2 * Real.pi)) ^ 4 = (2 * Real.pi) ^ 2 := by
        calc (Real.sqrt (2 * Real.pi)) ^ 4 = ((Real.sqrt (2 * Real.pi)) ^ 2) ^ 2 := by ring
          _ = (2 * Real.pi) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      rw [div_pow, mul_pow, hsq]; ring
    rw [hrhs, hlhs, hh4]
    -- Need `(256 / 81) * (3 * 26.25 * √(2π) * L) / (2π)^2 ≤ 16 * L`
    -- Since `(2π) > 6.283` and `√(2π) < 2.5067`, LHS < ...
    have h_pi_ub : 2 * Real.pi < 6.2832 := by linarith [Real.pi_lt_d4]
    have hs2π_ub : Real.sqrt (2 * Real.pi) < 2.5067 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [show (6.2832 : ℝ) < 2.5067 ^ 2 by norm_num]
    rw [div_le_iff₀ (sq_pos_of_pos (by positivity))]
    dsimp [A₃]
    have h_num_bound : (256 / 81 : ℝ) * (3 * 26.25 * Real.sqrt (2 * Real.pi) * L) ≤
        (256 / 81 : ℝ) * (3 * 26.25 * 2.5067 * L) := by nlinarith
    have h_den_bound : 16 * L * (6.283 : ℝ) ^ 2 ≤ 16 * L * (2 * Real.pi) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h_pi_lb.le 2) (by positivity)
    have h_num_const : (256 / 81 : ℝ) * (3 * 26.25 * 2.5067) ≤ 16 * 6.283 ^ 2 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_right h_num_const hL.le]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h_pow4

/-- Exact Wasserstein constant check (`2.03` for `W_1 ≤ 2.03 * Λ^{1/3}`). -/
theorem wasserstein_lambda_rate_const {L : ℝ} (hL : 0 < L) :
    let h : ℝ := Real.exp (-(1 / 6 : ℝ)) * L ^ (1 / 3 : ℝ)
    (2 * Real.exp (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * h ^ 2)) * L +
      2 * h * Real.sqrt (2 / Real.pi) ≤ 2.03 * L ^ (1 / 3 : ℝ) := by
  intro h
  have hs2π_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  have h_simp :
      (2 * Real.exp (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * h ^ 2)) * L +
        2 * h * Real.sqrt (2 / Real.pi) =
      3 * Real.exp (-(1 / 6 : ℝ)) * Real.sqrt (2 / Real.pi) * L ^ (1 / 3 : ℝ) := by
    have hh3 : h ^ 3 = Real.exp (-(1 / 2 : ℝ)) * L := by
      dsimp [h]
      rw [mul_pow, ← Real.rpow_natCast (L ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hL.le]
      norm_num
      rw [← Real.exp_nat_mul]
      norm_num
    have hsqrt_rel : 1 / Real.sqrt (2 * Real.pi) = (1 / 2 : ℝ) * Real.sqrt (2 / Real.pi) := by
      have : Real.sqrt (2 / Real.pi) = 2 / Real.sqrt (2 * Real.pi) := by
        rw [show (2 : ℝ) / Real.pi = 2 ^ 2 / (2 * Real.pi) by ring,
          Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
      rw [this]; ring
    have hL_eq : Real.exp (-(1 / 2 : ℝ)) * L = h ^ 3 := hh3.symm
    calc (2 * Real.exp (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * h ^ 2)) * L +
          2 * h * Real.sqrt (2 / Real.pi)
        = (2 * (Real.exp (-(1 / 2 : ℝ)) * L)) / (Real.sqrt (2 * Real.pi) * h ^ 2) +
            2 * h * Real.sqrt (2 / Real.pi) := by ring
      _ = (2 * h ^ 3) / (Real.sqrt (2 * Real.pi) * h ^ 2) + 2 * h * Real.sqrt (2 / Real.pi) := by
            rw [hL_eq]
      _ = 2 * h * (1 / Real.sqrt (2 * Real.pi)) + 2 * h * Real.sqrt (2 / Real.pi) := by
            field_simp
      _ = 3 * h * Real.sqrt (2 / Real.pi) := by rw [hsqrt_rel]; ring
      _ = 3 * Real.exp (-(1 / 6 : ℝ)) * Real.sqrt (2 / Real.pi) * L ^ (1 / 3 : ℝ) := by
            dsimp [h]; ring
  rw [h_simp]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL.le _)
  -- Prove `3 * exp(-1/6) * sqrt(2/π) ≤ 2.03` by raising to power 6:
  -- `(3 * exp(-1/6) * sqrt(2/π))^6 = 3^6 * exp(-1) * (2/π)^3 ≤ 2.03^6`
  have h_pow6 : (3 * Real.exp (-(1 / 6 : ℝ)) * Real.sqrt (2 / Real.pi)) ^ 6 ≤ (2.03 : ℝ) ^ 6 := by
    have h_exp : Real.exp (-(1 / 6 : ℝ)) ^ 6 = Real.exp (-1) := by
      rw [← Real.exp_nat_mul]; norm_num
    have h_sq : Real.sqrt (2 / Real.pi) ^ 6 = (2 / Real.pi) ^ 3 := by
      calc Real.sqrt (2 / Real.pi) ^ 6 = (Real.sqrt (2 / Real.pi) ^ 2) ^ 3 := by ring
        _ = (2 / Real.pi) ^ 3 := by rw [Real.sq_sqrt (by positivity)]
    rw [mul_pow, mul_pow, h_exp, h_sq]
    have h_pi_lb : 3.1415 < Real.pi := Real.pi_gt_d4
    have h_exp_ub : Real.exp (-1) < 0.3678794412 := Real.exp_neg_one_lt_d9
    have h_div_ub : (2 / Real.pi) ^ 3 < (2 / 3.1415 : ℝ) ^ 3 := by
      have : 2 / Real.pi < 2 / 3.1415 := div_lt_div_of_pos_left (by norm_num) (by norm_num) h_pi_lb
      exact pow_lt_pow_left₀ this (by positivity) (by norm_num)
    have h_const : (3 : ℝ) ^ 6 * 0.3678794412 * (2 / 3.1415 : ℝ) ^ 3 ≤ (2.03 : ℝ) ^ 6 := by norm_num
    have h_mul1 : Real.exp (-1) * (2 / Real.pi) ^ 3 ≤ 0.3678794412 * (2 / 3.1415 : ℝ) ^ 3 :=
      mul_le_mul h_exp_ub.le h_div_ub.le (pow_nonneg (by positivity) 3) (by norm_num)
    nlinarith [h_const, h_mul1]
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h_pow6

#print axioms kolm_kappa_rate_const_tight
#print axioms kolm_kappa_rate_const_global
#print axioms kolm_lambda_rate_const
#print axioms wasserstein_lambda_rate_const

end Papers.Y2026RandomRotarTrotter
