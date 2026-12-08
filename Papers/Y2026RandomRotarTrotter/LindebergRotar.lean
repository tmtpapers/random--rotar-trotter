import Papers.Y2026RandomRotarTrotter.CoreLemmas

/-!
# Stage 1 Proofs: Lemma 1 (unit bounds for all `ε > 0`) and Lemma 2 (Lindeberg ⇒ Rotar)

Eliminates the remaining `sorry`s in `rotar_global_bound`, `rotar_chars_unit_bounds`, and
`rotar_char_equiv`.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace Papers.Y2026RandomRotarTrotter

/-- Deterministic unit-interval bounds `[0, 1]` for `rotarTruncated` and `rotarKappa` for any `ε > 0`. -/
theorem rotar_chars_unit_bounds_det {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : RotarSetup Ω μ) (m : ℕ) (hm : 1 ≤ m)
    (ε : ℝ) (hε : 0 < ε) :
    (0 ≤ rotarTruncated μ S.X S.σSq m ε ∧ rotarTruncated μ S.X S.σSq m ε ≤ 1) ∧
    (0 ≤ rotarKappa μ S.X S.σSq m ∧ rotarKappa μ S.X S.σSq m ≤ 1) := by
  have h1 := rotar_char_equiv_det_core μ S m hm zero_lt_one le_rfl
  refine ⟨⟨?_, ?_⟩, h1.2.1⟩
  · have hBm2_pos : 0 < varianceSum S.σSq m :=
      Finset.sum_pos (fun j hj => S.X_var_pos j (Finset.mem_Icc.mp hj).1)
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
    refine mul_nonneg (div_nonneg zero_le_one hBm2_pos.le) ?_
    refine Finset.sum_nonneg fun j _ => ?_
    exact setIntegral_nonneg (measurableSet_lt measurable_const continuous_abs.measurable)
      fun u _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  · have hBm2_pos : 0 < varianceSum S.σSq m :=
      Finset.sum_pos (fun j hj => S.X_var_pos j (Finset.mem_Icc.mp hj).1)
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
    rw [rotarTruncated]
    have hsum : ∑ j ∈ Finset.Icc 1 m,
        (∫ u in {u : ℝ | ε * stdSum S.σSq m < |u|},
          |u| * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u|) ≤
        varianceSum S.σSq m := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hgj := rotar_global_bound_core μ (S.X j) (S.X_measurable j) (S.X_memLp2 j hj1)
        (S.X_mean_zero j hj1) (S.X_var_pos j hj1)
      exact (setIntegral_le_integral hgj.1
        (ae_of_all _ fun u => mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans hgj.2
    calc (1 / varianceSum S.σSq m) * _ ≤ (1 / varianceSum S.σSq m) * varianceSum S.σSq m :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hBm2_pos.le)
      _ = 1 := one_div_mul_cancel hBm2_pos.ne'

/-- Unit-interval bounds `[0, 1]` for deterministic and random Rotar characteristics for any `ε > 0`. -/
theorem rotar_chars_unit_bounds_proof {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : RotarSetup Ω μ) (m n : ℕ) (hm : 1 ≤ m)
    (_hn : 1 ≤ n) (ε : ℝ) (hε : 0 < ε) :
    (0 ≤ rotarTruncated μ S.X S.σSq m ε ∧ rotarTruncated μ S.X S.σSq m ε ≤ 1) ∧
    (0 ≤ rotarKappa μ S.X S.σSq m ∧ rotarKappa μ S.X S.σSq m ≤ 1) ∧
    (0 ≤ rotarTruncatedRand μ S.X S.σSq (S.ν n) ε ∧
      rotarTruncatedRand μ S.X S.σSq (S.ν n) ε ≤ 1) ∧
    (0 ≤ rotarKappaRand μ S.X S.σSq (S.ν n) ∧
      rotarKappaRand μ S.X S.σSq (S.ν n) ≤ 1) := by
  have hdet_m := rotar_chars_unit_bounds_det μ S m hm ε hε
  have hdet_ω : ∀ ω : Ω,
      (0 ≤ rotarTruncated μ S.X S.σSq (S.ν n ω) ε ∧
        rotarTruncated μ S.X S.σSq (S.ν n ω) ε ≤ 1) ∧
      (0 ≤ rotarKappa μ S.X S.σSq (S.ν n ω) ∧
        rotarKappa μ S.X S.σSq (S.ν n ω) ≤ 1) :=
    fun ω => rotar_chars_unit_bounds_det μ S (S.ν n ω) (S.ν_pos n ω) ε hε
  have hR_int : Integrable (fun ω => rotarTruncated μ S.X S.σSq (S.ν n ω) ε) μ :=
    Integrable.of_bound
      (((measurable_of_countable fun k => rotarTruncated μ S.X S.σSq k ε).comp
        (S.ν_measurable n)).aestronglyMeasurable)
      1 (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hdet_ω ω).1.1]; exact (hdet_ω ω).1.2)
  have hK_int : Integrable (fun ω => rotarKappa μ S.X S.σSq (S.ν n ω)) μ :=
    Integrable.of_bound
      (((measurable_of_countable fun k => rotarKappa μ S.X S.σSq k).comp
        (S.ν_measurable n)).aestronglyMeasurable)
      1 (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (hdet_ω ω).2.1]; exact (hdet_ω ω).2.2)
  refine ⟨hdet_m.1, hdet_m.2, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact integral_nonneg fun ω => (hdet_ω ω).1.1
  · rw [rotarTruncatedRand]
    exact (integral_mono hR_int (integrable_const 1) fun ω => (hdet_ω ω).1.2).trans_eq (by simp)
  · exact integral_nonneg fun ω => (hdet_ω ω).2.1
  · rw [rotarKappaRand]
    exact (integral_mono hK_int (integrable_const 1) fun ω => (hdet_ω ω).2.2).trans_eq (by simp)

/-- Tail-moment bound for a nonnegative square-integrable random variable:
`∫_{u > a} u * P(Z > u) du ≤ (1/2) * ∫_{Z > a} Z^2 dμ`. -/
lemma nonneg_tail_integral_le_half_sq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : Ω → ℝ) (hZm : Measurable Z) (hZnn : ∀ ω, 0 ≤ Z ω)
    (hZ2 : MemLp Z 2 μ) {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi a, u * (μ {ω | u < Z ω}).toReal ≤
      (1 / 2 : ℝ) * ∫ ω in {ω | a < Z ω}, Z ω ^ 2 ∂μ := by
  let A : Set Ω := {ω | a < Z ω}
  have hAm : MeasurableSet A := measurableSet_lt measurable_const hZm
  let Z' : Ω → ℝ := A.indicator Z
  have hZ'm : Measurable Z' := hZm.indicator hAm
  have hZ'nn : ∀ ω, 0 ≤ Z' ω := fun ω => Set.indicator_nonneg (fun _ _ => hZnn _) ω
  have hZ'2 : MemLp Z' 2 μ := by
    refine hZ2.mono hZ'm.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (hZ'nn ω), Real.norm_of_nonneg (hZnn ω)]
    exact Set.indicator_le_self' (fun _ _ => hZnn _) ω
  have htail := nonneg_sq_eq_two_integral_tail μ Z' hZ'm hZ'nn hZ'2
  have h_eq_set : ∀ u ∈ Ioi a, {ω | u < Z ω} = {ω | u < Z' ω} := by
    intro u hu
    ext ω
    simp only [mem_ofPred_eq, Z']
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω]
    · rw [Set.indicator_of_notMem hω]
      constructor
      · intro huZ; exact absurd (lt_trans hu huZ) hω
      · intro hu0; exact absurd (lt_trans ha hu) (not_lt.mpr hu0.le)
  have h_eq_int :
      ∫ u in Ioi a, u * (μ {ω | u < Z ω}).toReal =
        ∫ u in Ioi a, u * (μ {ω | u < Z' ω}).toReal :=
    setIntegral_congr_fun measurableSet_Ioi fun u hu => by rw [h_eq_set u hu]
  have h_sub : Ioi a ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi ha.le
  have h_le :
      ∫ u in Ioi a, u * (μ {ω | u < Z' ω}).toReal ≤
        ∫ u in Ioi (0 : ℝ), u * (μ {ω | u < Z' ω}).toReal := by
    refine setIntegral_mono_set htail.1 ?_ (ae_of_all _ fun _ hx => h_sub hx)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (le_of_lt hu) ENNReal.toReal_nonneg
  have h_sq_eq : ∫ ω, Z' ω ^ 2 ∂μ = ∫ ω in A, Z ω ^ 2 ∂μ := by
    rw [← integral_indicator hAm]
    congr 1; ext ω
    by_cases hω : ω ∈ A
    · simp [Z', Set.indicator_of_mem hω]
    · simp [Z', Set.indicator_of_notMem hω]
  rw [h_eq_int]
  linarith [htail.2, h_le, h_sq_eq]

/-- Single-variable truncated Rotar integral bounded by half the truncated second moments of `X` and
its Gaussian counterpart `νG = N(0, σ^2)`. -/
lemma single_var_truncated_rotar_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ℝ) (hXm : Measurable X)
    (hX2 : MemLp X 2 μ) (hmean : ∫ ω, X ω ∂μ = 0)
    (hvar : 0 < ProbabilityTheory.variance X μ) {a : ℝ} (ha : 0 < a) :
    let σSq := ProbabilityTheory.variance X μ
    let σ := Real.sqrt σSq
    let νG := ProbabilityTheory.gaussianReal 0 ⟨σSq, hvar.le⟩
    ∫ u in {u : ℝ | a < |u|}, |u| * |cdfOf μ X u - gaussianVarCdf σ u| ≤
      (1 / 2 : ℝ) * (∫ ω in {ω | a < |X ω|}, X ω ^ 2 ∂μ) +
      (1 / 2 : ℝ) * (∫ x in {x : ℝ | a < |x|}, x ^ 2 ∂νG) := by
  intro σSq σ νG
  haveI : IsProbabilityMeasure νG :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨σSq, hvar.le⟩
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hv_eq : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) = ⟨σSq, hvar.le⟩ := by
    ext; exact Real.sq_sqrt hvar.le
  have hΦ : ∀ u : ℝ, gaussianVarCdf σ u = (νG (Iic u)).toReal := fun u => by
    rw [gaussianVarCdf_eq_gaussianReal_toReal hσ_pos u, hv_eq]
  have hglob := rotar_global_bound_core μ X hXm hX2 hmean hvar
  set f : ℝ → ℝ := fun u => |u| * |cdfOf μ X u - gaussianVarCdf σ u|
  have hf_int : Integrable f volume := hglob.1
  have hset_eq : {u : ℝ | a < |u|} = Ioi a ∪ Iio (-a) := by
    ext u
    simp only [mem_setOf_eq, mem_union, mem_Ioi, mem_Iio, lt_abs, lt_neg]
  have hdisj : Disjoint (Ioi a) (Iio (-a)) := by
    rw [Set.disjoint_left]
    intro u hu1 hu2
    simp only [mem_Ioi, mem_Iio] at hu1 hu2
    linarith
  rw [hset_eq, setIntegral_union hdisj measurableSet_Iio hf_int.integrableOn hf_int.integrableOn]
  -- Positive side: u > a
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
  let Gpos : ℝ → ℝ := fun x => max x 0
  let Gneg : ℝ → ℝ := fun x => max (-x) 0
  have hG2 : MemLp (id : ℝ → ℝ) 2 νG :=
    ProbabilityTheory.memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
  have hGpos_2 : MemLp Gpos 2 νG := by
    refine hG2.mono (measurable_id.max measurable_const).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp [Gpos, id_eq]
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
    · rw [max_eq_left h, abs_of_nonneg h]
  have hGneg_2 : MemLp Gneg 2 νG := by
    refine hG2.mono (measurable_id.neg.max measurable_const).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp [Gneg, id_eq]
    rcases le_total x 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h), abs_of_nonneg (neg_nonneg.mpr h), abs_of_nonpos h]
    · rw [max_eq_right (neg_nonpos.mpr h), abs_zero]; exact abs_nonneg _
  have h_pos_bound :
      ∫ u in Ioi a, f u ≤
        (∫ u in Ioi a, u * (μ {ω | u < Xpos ω}).toReal) +
        (∫ u in Ioi a, u * (νG {x | u < Gpos x}).toReal) := by
    have htX := (nonneg_sq_eq_two_integral_tail μ Xpos hXpos_m (fun _ => le_max_right _ _) hXpos_2).1
    have htG := (nonneg_sq_eq_two_integral_tail νG Gpos (measurable_id.max measurable_const)
      (fun _ => le_max_right _ _) hGpos_2).1
    have htX' : IntegrableOn (fun u => u * (μ {ω | u < Xpos ω}).toReal) (Ioi a) volume :=
      htX.mono_set (Ioi_subset_Ioi ha.le)
    have htG' : IntegrableOn (fun u => u * (νG {x | u < Gpos x}).toReal) (Ioi a) volume :=
      htG.mono_set (Ioi_subset_Ioi ha.le)
    rw [← integral_add htX' htG']
    refine integral_mono_ae hf_int.integrableOn (htX'.add htG') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := lt_trans ha hu
    have h1 : cdfOf μ X u ≤ 1 := by
      rw [cdfOf, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one)
    have h2 : gaussianVarCdf σ u ≤ 1 := by
      rw [hΦ u, ← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one)
    have h1_eq : 1 - cdfOf μ X u = (μ {ω | u < Xpos ω}).toReal := by
      have hcomp : {ω | u < X ω} = {ω | X ω ≤ u}ᶜ := by ext ω; simp
      have hpos_set : {ω | u < Xpos ω} = {ω | u < X ω} := by
        ext ω; simp only [mem_ofPred_eq, Xpos, lt_sup_iff]
        exact ⟨fun h => h.resolve_right (not_lt.mpr hu_pos.le), Or.inl⟩
      rw [hpos_set, hcomp, cdfOf,
        measure_compl (measurableSet_le hXm measurable_const) (measure_ne_top μ _),
        measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
    have h2_eq : 1 - gaussianVarCdf σ u = (νG {x | u < Gpos x}).toReal := by
      have hcomp : {x : ℝ | u < x} = (Iic u)ᶜ := by ext x; simp
      have hpos_set : {x : ℝ | u < Gpos x} = {x : ℝ | u < x} := by
        ext x; simp only [mem_ofPred_eq, Gpos, lt_sup_iff]
        exact ⟨fun h => h.resolve_right (not_lt.mpr hu_pos.le), Or.inl⟩
      rw [hΦ u, hpos_set, hcomp, measure_compl measurableSet_Iic (measure_ne_top νG _),
        measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
    have hdiff : |cdfOf μ X u - gaussianVarCdf σ u| ≤
        (1 - cdfOf μ X u) + (1 - gaussianVarCdf σ u) := by
      rw [abs_le]; constructor <;> linarith
    dsimp [f]
    rw [abs_of_pos hu_pos, ← mul_add, ← h1_eq, ← h2_eq]
    exact mul_le_mul_of_nonneg_left hdiff hu_pos.le
  -- Negative side: u < -a, change variable v = -u > a
  have h_neg_bound :
      ∫ u in Iio (-a), f u ≤
        (∫ v in Ioi a, v * (μ {ω | v < Xneg ω}).toReal) +
        (∫ v in Ioi a, v * (νG {x | v < Gneg x}).toReal) := by
    have hchg : ∫ u in Iio (-a), f u = ∫ v in Ioi a, f (-v) := by
      have hneg := Measure.integral_comp_mul_left (Set.indicator (Iio (-a)) f) (-1 : ℝ)
      simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi, ← hneg]
      congr 1; ext v
      by_cases hv : v ∈ Ioi a
      · have hmv : -v ∈ Iio (-a) := by simp only [mem_Ioi, mem_Iio] at hv ⊢; linarith
        rw [Set.indicator_of_mem hmv, Set.indicator_of_mem hv]
      · have hmv : -v ∉ Iio (-a) := by simp only [mem_Ioi, mem_Iio] at hv ⊢; linarith
        rw [Set.indicator_of_notMem hmv, Set.indicator_of_notMem hv]
    rw [hchg]
    have htX := (nonneg_sq_eq_two_integral_tail μ Xneg hXneg_m (fun _ => le_max_right _ _) hXneg_2).1
    have htG := (nonneg_sq_eq_two_integral_tail νG Gneg (measurable_id.neg.max measurable_const)
      (fun _ => le_max_right _ _) hGneg_2).1
    have htX' : IntegrableOn (fun v => v * (μ {ω | v < Xneg ω}).toReal) (Ioi a) volume :=
      htX.mono_set (Ioi_subset_Ioi ha.le)
    have htG' : IntegrableOn (fun v => v * (νG {x | v < Gneg x}).toReal) (Ioi a) volume :=
      htG.mono_set (Ioi_subset_Ioi ha.le)
    have hfneg_int : IntegrableOn (fun v => f (-v)) (Ioi a) volume := by
      have h1 : Integrable (fun v => f (-v)) volume := hf_int.comp_neg
      exact h1.integrableOn
    rw [← integral_add htX' htG']
    refine integral_mono_ae hfneg_int (htX'.add htG') ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      meas_le_ae_eq_meas_lt μ (volume.restrict (Ioi a)) Xneg,
      meas_le_ae_eq_meas_lt νG (volume.restrict (Ioi a)) Gneg] with v hv hmX hmG
    have hv_pos : 0 < v := lt_trans ha hv
    have hsetX : {ω | X ω ≤ -v} = {ω | v ≤ Xneg ω} := by
      ext ω; simp only [mem_ofPred_eq, Xneg, le_sup_iff, le_neg]
      exact ⟨Or.inl, fun h => h.resolve_right (not_le.mpr hv_pos)⟩
    have hsetG : Iic (-v) = {x : ℝ | v ≤ Gneg x} := by
      ext x; simp only [mem_Iic, mem_ofPred_eq, Gneg, le_sup_iff, le_neg]
      exact ⟨Or.inl, fun h => h.resolve_right (not_le.mpr hv_pos)⟩
    have hX_eq : cdfOf μ X (-v) = (μ {ω | v < Xneg ω}).toReal := by
      rw [cdfOf, hsetX, hmX]
    have hG_eq : gaussianVarCdf σ (-v) = (νG {x | v < Gneg x}).toReal := by
      rw [hΦ (-v), hsetG, hmG]
    dsimp [f]
    rw [abs_neg, abs_of_pos hv_pos, ← mul_add, hX_eq, hG_eq]
    refine mul_le_mul_of_nonneg_left ?_ hv_pos.le
    calc |(μ {ω | v < Xneg ω}).toReal - (νG {x | v < Gneg x}).toReal|
        ≤ |(μ {ω | v < Xneg ω}).toReal| + |(νG {x | v < Gneg x}).toReal| := abs_sub _ _
      _ = (μ {ω | v < Xneg ω}).toReal + (νG {x | v < Gneg x}).toReal := by
          rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
  -- Apply nonneg_tail_integral_le_half_sq to each of the 4 terms
  have h1 := nonneg_tail_integral_le_half_sq μ Xpos hXpos_m (fun _ => le_max_right _ _) hXpos_2 ha
  have h2 := nonneg_tail_integral_le_half_sq μ Xneg hXneg_m (fun _ => le_max_right _ _) hXneg_2 ha
  have h3 := nonneg_tail_integral_le_half_sq νG Gpos (measurable_id.max measurable_const)
    (fun _ => le_max_right _ _) hGpos_2 ha
  have h4 := nonneg_tail_integral_le_half_sq νG Gneg (measurable_id.neg.max measurable_const)
    (fun _ => le_max_right _ _) hGneg_2 ha
  -- Combine Xpos and Xneg truncated second moments
  have hX_comb :
      (∫ ω in {ω | a < Xpos ω}, Xpos ω ^ 2 ∂μ) +
      (∫ ω in {ω | a < Xneg ω}, Xneg ω ^ 2 ∂μ) =
        ∫ ω in {ω | a < |X ω|}, X ω ^ 2 ∂μ := by
    have hset1 : {ω | a < Xpos ω} = {ω | a < X ω} := by
      ext ω; simp only [mem_ofPred_eq, Xpos, lt_sup_iff]
      exact ⟨fun h => h.resolve_right (not_lt.mpr ha.le), Or.inl⟩
    have hset2 : {ω | a < Xneg ω} = {ω | X ω < -a} := by
      ext ω; simp only [mem_ofPred_eq, Xneg, lt_sup_iff, lt_neg]
      exact ⟨fun h => h.resolve_right (not_lt.mpr ha.le), Or.inl⟩
    have hI1 : ∫ ω in {ω | a < Xpos ω}, Xpos ω ^ 2 ∂μ = ∫ ω in {ω | a < X ω}, X ω ^ 2 ∂μ := by
      rw [hset1]
      exact setIntegral_congr_fun (measurableSet_lt measurable_const hXm) fun ω hω => by
        dsimp [Xpos]; rw [max_eq_left (lt_trans ha hω).le]
    have hI2 : ∫ ω in {ω | a < Xneg ω}, Xneg ω ^ 2 ∂μ = ∫ ω in {ω | X ω < -a}, X ω ^ 2 ∂μ := by
      rw [hset2]
      exact setIntegral_congr_fun (measurableSet_lt hXm measurable_const) fun ω hω => by
        dsimp [Xneg]
        have hω' : X ω < -a := hω
        have hneg : 0 ≤ -X ω := by linarith
        rw [max_eq_left hneg]; ring
    rw [hI1, hI2]
    have hunion : {ω | a < |X ω|} = {ω | a < X ω} ∪ {ω | X ω < -a} := by
      ext ω; simp only [mem_setOf_eq, mem_union, lt_abs, lt_neg]
    have hdisjX : Disjoint {ω | a < X ω} {ω | X ω < -a} := by
      rw [Set.disjoint_left]; intro ω h1 h2; simp only [mem_setOf_eq] at h1 h2; linarith
    have hXsq_int : Integrable (fun ω => X ω ^ 2) μ := hX2.integrable_sq
    rw [hunion, setIntegral_union hdisjX (measurableSet_lt hXm measurable_const)
      hXsq_int.integrableOn hXsq_int.integrableOn]
  -- Combine Gpos and Gneg truncated second moments
  have hG_comb :
      (∫ x in {x : ℝ | a < Gpos x}, Gpos x ^ 2 ∂νG) +
      (∫ x in {x : ℝ | a < Gneg x}, Gneg x ^ 2 ∂νG) =
        ∫ x in {x : ℝ | a < |x|}, x ^ 2 ∂νG := by
    have hset1 : {x : ℝ | a < Gpos x} = {x : ℝ | a < x} := by
      ext x; simp only [mem_ofPred_eq, Gpos, lt_sup_iff]
      exact ⟨fun h => h.resolve_right (not_lt.mpr ha.le), Or.inl⟩
    have hset2 : {x : ℝ | a < Gneg x} = {x : ℝ | x < -a} := by
      ext x; simp only [mem_ofPred_eq, Gneg, lt_sup_iff, lt_neg]
      exact ⟨fun h => h.resolve_right (not_lt.mpr ha.le), Or.inl⟩
    have hI1 : ∫ x in {x : ℝ | a < Gpos x}, Gpos x ^ 2 ∂νG = ∫ x in {x : ℝ | a < x}, x ^ 2 ∂νG := by
      rw [hset1]
      exact setIntegral_congr_fun (measurableSet_lt measurable_const measurable_id) fun x hx => by
        dsimp [Gpos]; rw [max_eq_left (lt_trans ha hx).le]
    have hI2 : ∫ x in {x : ℝ | a < Gneg x}, Gneg x ^ 2 ∂νG = ∫ x in {x : ℝ | x < -a}, x ^ 2 ∂νG := by
      rw [hset2]
      exact setIntegral_congr_fun (measurableSet_lt measurable_id measurable_const) fun x hx => by
        dsimp [Gneg]
        have hx' : x < -a := hx
        have hneg : 0 ≤ -x := by linarith
        rw [max_eq_left hneg]; ring
    rw [hI1, hI2]
    have hunion : {x : ℝ | a < |x|} = {x : ℝ | a < x} ∪ {x : ℝ | x < -a} := by
      ext x; simp only [mem_setOf_eq, mem_union, lt_abs, lt_neg]
    have hdisjG : Disjoint {x : ℝ | a < x} {x : ℝ | x < -a} := by
      rw [Set.disjoint_left]; intro x h1 h2; simp only [mem_setOf_eq] at h1 h2; linarith
    have hGsq_int : Integrable (fun x : ℝ => x ^ 2) νG := hG2.integrable_sq
    rw [hunion, setIntegral_union hdisjG (measurableSet_lt measurable_id measurable_const)
      hGsq_int.integrableOn hGsq_int.integrableOn]
  rw [← hset_eq]
  change (∫ u in Ioi a, f u) + (∫ u in Iio (-a), f u) ≤ _
  have h12 : (∫ u in Ioi a, u * (μ {ω | u < Xpos ω}).toReal) +
      (∫ v in Ioi a, v * (μ {ω | v < Xneg ω}).toReal) ≤
      (1 / 2 : ℝ) * (∫ ω in {ω | a < |X ω|}, X ω ^ 2 ∂μ) := by
    rw [← hX_comb]; linarith [h1, h2]
  have h34 : (∫ u in Ioi a, u * (νG {x | u < Gpos x}).toReal) +
      (∫ v in Ioi a, v * (νG {x | v < Gneg x}).toReal) ≤
      (1 / 2 : ℝ) * (∫ x in {x : ℝ | a < |x|}, x ^ 2 ∂νG) := by
    rw [← hG_comb]; linarith [h3, h4]
  linarith [h_pos_bound, h_neg_bound, h12, h34]

/-- Fourth-moment Markov bound for a centered Gaussian truncated second moment:
`∫_{|x| > a} x^2 dN(0, σ^2) ≤ (σ^4 / a^2) * C4`, where `C4 = ∫ z^4 dN(0, 1)`. -/
lemma gaussian_tail_sq_le_fourth_moment {σSq a : ℝ} (hσSq : 0 < σSq) (ha : 0 < a) :
    let νG := ProbabilityTheory.gaussianReal 0 ⟨σSq, hσSq.le⟩
    let C4 := ∫ z : ℝ, z ^ 4 ∂(ProbabilityTheory.gaussianReal 0 1)
    ∫ x in {x : ℝ | a < |x|}, x ^ 2 ∂νG ≤ (σSq ^ 2 / a ^ 2) * C4 := by
  intro νG C4
  have hσ_pos : 0 < Real.sqrt σSq := Real.sqrt_pos.mpr hσSq
  have hG4 : Integrable (fun x : ℝ => x ^ 4) νG := by
    have hmem : MemLp (id : ℝ → ℝ) 4 νG :=
      ProbabilityTheory.memLp_id_gaussianReal' 4 ENNReal.ofNat_ne_top
    have hint := hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    refine hint.congr (ae_of_all _ fun x => ?_)
    simp only [id_eq, Real.norm_eq_abs, ENNReal.toReal_ofNat]
    have : (4 : ℝ) = ((4 : ℕ) : ℝ) := by norm_num
    rw [this, Real.rpow_natCast, show |x| ^ 4 = x ^ 4 by
      have : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      rw [this, sq_abs]; ring]
  have hG2 : Integrable (fun x : ℝ => x ^ 2) νG :=
    (ProbabilityTheory.memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable_sq
  have h_markov :
      ∫ x in {x : ℝ | a < |x|}, x ^ 2 ∂νG ≤
        (1 / a ^ 2) * ∫ x : ℝ, x ^ 4 ∂νG := by
    have hle1 :
        ∫ x in {x : ℝ | a < |x|}, x ^ 2 ∂νG ≤
          ∫ x in {x : ℝ | a < |x|}, (1 / a ^ 2) * x ^ 4 ∂νG := by
      refine integral_mono_ae hG2.integrableOn (hG4.const_mul _).integrableOn ?_
      filter_upwards [ae_restrict_mem (measurableSet_lt measurable_const continuous_abs.measurable)]
        with x hx
      have hsq : a ^ 2 ≤ x ^ 2 := by
        have := sq_le_sq.mpr (show |a| ≤ |x| by rw [abs_of_pos ha]; exact hx.le)
        exact this
      have h1 : x ^ 2 * a ^ 2 ≤ x ^ 2 * x ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (sq_nonneg x)
      rw [one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos ha)]
      linarith [show x ^ 2 * x ^ 2 = x ^ 4 by ring]
    rw [integral_const_mul] at hle1
    exact hle1.trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hG4 (ae_of_all _ fun x => by positivity))
      (div_nonneg zero_le_one (sq_nonneg a)))
  -- Scale ∫ x^4 dN(0, σ^2) = σ^4 * C4
  have hscale : ∫ x : ℝ, x ^ 4 ∂νG = σSq ^ 2 * C4 := by
    have hmap : νG = (ProbabilityTheory.gaussianReal 0 1).map (fun z => Real.sqrt σSq * z) := by
      have h0 := (ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) (Real.sqrt σSq)).symm
      simp only [mul_zero, mul_one] at h0
      have hv : (⟨(Real.sqrt σSq) ^ 2, sq_nonneg _⟩ : ℝ≥0) = ⟨σSq, hσSq.le⟩ := by
        ext; exact Real.sq_sqrt hσSq.le
      dsimp only [νG]; rw [← hv]; exact h0
    rw [hmap, integral_map (by fun_prop) (by fun_prop)]
    have hpow : ∀ z : ℝ, (Real.sqrt σSq * z) ^ 4 = σSq ^ 2 * z ^ 4 := fun z => by
      have hs : (Real.sqrt σSq) ^ 2 = σSq := Real.sq_sqrt hσSq.le
      calc (Real.sqrt σSq * z) ^ 4 = ((Real.sqrt σSq) ^ 2) ^ 2 * z ^ 4 := by ring
        _ = σSq ^ 2 * z ^ 4 := by rw [hs]
    simp_rw [hpow]
    exact integral_const_mul (σSq ^ 2) _
  rw [hscale] at h_markov
  calc ∫ x in {x : ℝ | a < |x|}, x ^ 2 ∂νG
      ≤ (1 / a ^ 2) * (σSq ^ 2 * C4) := h_markov
    _ = (σSq ^ 2 / a ^ 2) * C4 := by ring

/-- Deterministic Lindeberg expression `L_m(ε)`. -/
def detLindeberg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (σSq : ℕ → ℝ) (m : ℕ) (ε : ℝ) : ℝ :=
  (1 / varianceSum σSq m) *
    ∑ j ∈ Finset.Icc 1 m,
      (∫ ω' in {ω' : Ω | ε * stdSum σSq m < |X j ω'|}, (X j ω') ^ 2 ∂μ)

/-- Deterministic Lindeberg expression lies in `[0, 1]`. -/
lemma detLindeberg_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : RotarSetup Ω μ) (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) :
    0 ≤ detLindeberg μ S.X S.σSq m ε ∧ detLindeberg μ S.X S.σSq m ε ≤ 1 := by
  have hBm2_pos : 0 < varianceSum S.σSq m :=
    Finset.sum_pos (fun j hj => S.X_var_pos j (Finset.mem_Icc.mp hj).1)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  constructor
  · refine mul_nonneg (div_nonneg zero_le_one hBm2_pos.le) ?_
    refine Finset.sum_nonneg fun j _ => ?_
    exact setIntegral_nonneg
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (S.X_measurable j)))
      fun ω _ => sq_nonneg _
  · rw [detLindeberg]
    have hsum : ∑ j ∈ Finset.Icc 1 m,
        (∫ ω' in {ω' : Ω | ε * stdSum S.σSq m < |S.X j ω'|}, (S.X j ω') ^ 2 ∂μ) ≤
        varianceSum S.σSq m := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hsq_int : Integrable (fun ω => (S.X j ω) ^ 2) μ := (S.X_memLp2 j hj1).integrable_sq
      have hvar_eq : ∫ ω, (S.X j ω) ^ 2 ∂μ = S.σSq j := by
        rw [RotarSetup.σSq, ProbabilityTheory.variance_eq_sub (S.X_memLp2 j hj1),
          S.X_mean_zero j hj1, zero_pow two_ne_zero, sub_zero]
        rfl
      exact (setIntegral_le_integral hsq_int (ae_of_all _ fun ω => sq_nonneg _)).trans_eq hvar_eq
    calc (1 / varianceSum S.σSq m) * _ ≤ (1 / varianceSum S.σSq m) * varianceSum S.σSq m :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hBm2_pos.le)
      _ = 1 := one_div_mul_cancel hBm2_pos.ne'

/-- Pointwise deterministic bound: for all `m ≥ 1`, `ε > 0`, `δ > 0`,
`R_m(ε) ≤ (1/2) L_m(ε) + (C4 / (2 ε^2)) (δ^2 + L_m(δ))`. -/
lemma rotarTruncated_le_lindeberg_det {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : RotarSetup Ω μ) (m : ℕ) (hm : 1 ≤ m)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    let C4 := ∫ z : ℝ, z ^ 4 ∂(ProbabilityTheory.gaussianReal 0 1)
    rotarTruncated μ S.X S.σSq m ε ≤
      (1 / 2 : ℝ) * detLindeberg μ S.X S.σSq m ε +
        (C4 / (2 * ε ^ 2)) * (δ ^ 2 + detLindeberg μ S.X S.σSq m δ) := by
  intro C4
  have hC4_nn : 0 ≤ C4 := integral_nonneg fun z => by positivity
  have hBm2_pos : 0 < varianceSum S.σSq m :=
    Finset.sum_pos (fun j hj => S.X_var_pos j (Finset.mem_Icc.mp hj).1)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  have hBm_pos : 0 < stdSum S.σSq m := Real.sqrt_pos.mpr hBm2_pos
  have ha_pos : 0 < ε * stdSum S.σSq m := mul_pos hε hBm_pos
  -- Feller-type upper bound on each σ_j^2 / B_m^2
  have hmax_var : ∀ j ∈ Finset.Icc 1 m,
      S.σSq j / varianceSum S.σSq m ≤ δ ^ 2 + detLindeberg μ S.X S.σSq m δ := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hsq_int : Integrable (fun ω => (S.X j ω) ^ 2) μ := (S.X_memLp2 j hj1).integrable_sq
    have hvar_eq : S.σSq j = ∫ ω, (S.X j ω) ^ 2 ∂μ := by
      rw [RotarSetup.σSq, ProbabilityTheory.variance_eq_sub (S.X_memLp2 j hj1),
        S.X_mean_zero j hj1, zero_pow two_ne_zero, sub_zero]
      rfl
    let E : Set Ω := {ω | δ * stdSum S.σSq m < |S.X j ω|}
    have hEm : MeasurableSet E :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (S.X_measurable j))
    have hsplit : ∫ ω, (S.X j ω) ^ 2 ∂μ =
        (∫ ω in E, (S.X j ω) ^ 2 ∂μ) + ∫ ω in Eᶜ, (S.X j ω) ^ 2 ∂μ :=
      (integral_add_compl hEm hsq_int).symm
    have hsmall : ∫ ω in Eᶜ, (S.X j ω) ^ 2 ∂μ ≤ δ ^ 2 * varianceSum S.σSq m := by
      have h1 : ∫ ω in Eᶜ, (S.X j ω) ^ 2 ∂μ ≤
          ∫ _ω in Eᶜ, δ ^ 2 * varianceSum S.σSq m ∂μ := by
        refine integral_mono_ae hsq_int.integrableOn (integrable_const _).integrableOn ?_
        filter_upwards [ae_restrict_mem hEm.compl] with ω hω
        have hle : |S.X j ω| ≤ δ * stdSum S.σSq m := not_lt.mp hω
        have hsq := sq_le_sq.mpr (show |S.X j ω| ≤ |δ * stdSum S.σSq m| by
          rw [abs_of_pos (mul_pos hδ hBm_pos)]; exact hle)
        calc (S.X j ω) ^ 2 ≤ (δ * stdSum S.σSq m) ^ 2 := hsq
          _ = δ ^ 2 * (stdSum S.σSq m) ^ 2 := by ring
          _ = δ ^ 2 * varianceSum S.σSq m := by rw [stdSum, Real.sq_sqrt hBm2_pos.le]
      refine h1.trans ?_
      rw [setIntegral_const, smul_eq_mul]
      calc (μ Eᶜ).toReal * (δ ^ 2 * varianceSum S.σSq m)
          ≤ 1 * (δ ^ 2 * varianceSum S.σSq m) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg δ) hBm2_pos.le)
            rw [← ENNReal.toReal_one]
            exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
        _ = δ ^ 2 * varianceSum S.σSq m := one_mul _
    have hbig : ∫ ω in E, (S.X j ω) ^ 2 ∂μ ≤
        varianceSum S.σSq m * detLindeberg μ S.X S.σSq m δ := by
      rw [detLindeberg, ← mul_assoc, mul_one_div_cancel hBm2_pos.ne', one_mul]
      exact Finset.single_le_sum (fun k _ =>
        setIntegral_nonneg
          (measurableSet_lt measurable_const (continuous_abs.measurable.comp (S.X_measurable k)))
          fun ω _ => sq_nonneg _) hj
    rw [div_le_iff₀ hBm2_pos]
    linarith
  -- Sum the single-variable bounds over j = 1..m
  have hterm : ∀ j ∈ Finset.Icc 1 m,
      (∫ u in {u : ℝ | ε * stdSum S.σSq m < |u|},
        |u| * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u|) ≤
      (1 / 2 : ℝ) * (∫ ω' in {ω' : Ω | ε * stdSum S.σSq m < |S.X j ω'|}, (S.X j ω') ^ 2 ∂μ) +
      (C4 / (2 * ε ^ 2)) * (δ ^ 2 + detLindeberg μ S.X S.σSq m δ) * S.σSq j := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hσj_pos : 0 < S.σSq j := S.X_var_pos j hj1
    have h1 := single_var_truncated_rotar_le μ (S.X j) (S.X_measurable j)
      (S.X_memLp2 j hj1) (S.X_mean_zero j hj1) hσj_pos ha_pos
    have h2 := gaussian_tail_sq_le_fourth_moment hσj_pos ha_pos
    have ha2 : (ε * stdSum S.σSq m) ^ 2 = ε ^ 2 * varianceSum S.σSq m := by
      rw [mul_pow, stdSum, Real.sq_sqrt hBm2_pos.le]
    have hG_bound :
        (1 / 2 : ℝ) * (S.σSq j ^ 2 / (ε * stdSum S.σSq m) ^ 2 * C4) ≤
          (C4 / (2 * ε ^ 2)) * (δ ^ 2 + detLindeberg μ S.X S.σSq m δ) * S.σSq j := by
      rw [ha2]
      have hratio : S.σSq j ^ 2 / (ε ^ 2 * varianceSum S.σSq m) =
          (S.σSq j / varianceSum S.σSq m) * (S.σSq j / ε ^ 2) := by ring
      rw [hratio]
      have hstep := mul_le_mul_of_nonneg_right (hmax_var j hj)
        (mul_nonneg (div_nonneg hσj_pos.le (sq_nonneg ε)) hC4_nn)
      have hstep2 := mul_le_mul_of_nonneg_left hstep (by norm_num : (0 : ℝ) ≤ 1 / 2)
      calc (1 / 2 : ℝ) * ((S.σSq j / varianceSum S.σSq m) * (S.σSq j / ε ^ 2) * C4)
          = (1 / 2 : ℝ) * ((S.σSq j / varianceSum S.σSq m) * ((S.σSq j / ε ^ 2) * C4)) := by ring
        _ ≤ (1 / 2 : ℝ) * ((δ ^ 2 + detLindeberg μ S.X S.σSq m δ) * ((S.σSq j / ε ^ 2) * C4)) := hstep2
        _ = (C4 / (2 * ε ^ 2)) * (δ ^ 2 + detLindeberg μ S.X S.σSq m δ) * S.σSq j := by ring
    dsimp only at h1 h2
    change ∫ u in {u : ℝ | ε * stdSum S.σSq m < |u|},
        |u| * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u| ≤
      (1 / 2 : ℝ) * (∫ ω' in {ω' : Ω | ε * stdSum S.σSq m < |S.X j ω'|}, (S.X j ω') ^ 2 ∂μ) +
      (1 / 2 : ℝ) * (∫ x in {x : ℝ | ε * stdSum S.σSq m < |x|}, x ^ 2 ∂ProbabilityTheory.gaussianReal 0 ⟨S.σSq j, hσj_pos.le⟩) at h1
    linarith [h1, h2, hG_bound]
  rw [rotarTruncated, detLindeberg]
  have hsum :
      ∑ j ∈ Finset.Icc 1 m,
        (∫ u in {u : ℝ | ε * stdSum S.σSq m < |u|},
          |u| * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u|) ≤
      (1 / 2 : ℝ) * (∑ j ∈ Finset.Icc 1 m,
        (∫ ω' in {ω' : Ω | ε * stdSum S.σSq m < |S.X j ω'|}, (S.X j ω') ^ 2 ∂μ)) +
      (C4 / (2 * ε ^ 2)) * (δ ^ 2 + detLindeberg μ S.X S.σSq m δ) * varianceSum S.σSq m := by
    calc _ ≤ ∑ j ∈ Finset.Icc 1 m,
            ((1 / 2 : ℝ) * (∫ ω' in {ω' : Ω | ε * stdSum S.σSq m < |S.X j ω'|}, (S.X j ω') ^ 2 ∂μ) +
              (C4 / (2 * ε ^ 2)) * (δ ^ 2 + detLindeberg μ S.X S.σSq m δ) * S.σSq j) :=
          Finset.sum_le_sum hterm
      _ = _ := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
  have hmul := mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hBm2_pos.le)
  calc (1 / varianceSum S.σSq m) * _
      ≤ (1 / varianceSum S.σSq m) * _ := hmul
    _ = (1 / 2 : ℝ) * ((1 / varianceSum S.σSq m) * ∑ j ∈ Finset.Icc 1 m,
          (∫ ω' in {ω' : Ω | ε * stdSum S.σSq m < |S.X j ω'|}, (S.X j ω') ^ 2 ∂μ)) +
        (C4 / (2 * ε ^ 2)) * (δ ^ 2 + detLindeberg μ S.X S.σSq m δ) := by
        rw [mul_add]
        congr 1
        · ring
        · field_simp [hBm2_pos.ne']

/-- Random Lindeberg condition implies the random Rotar condition. -/
theorem random_lindeberg_implies_rotar {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : RotarSetup Ω μ)
    (hL : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => randomLindebergExpr μ S.X S.σSq (S.ν n) ε) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => rotarTruncatedRand μ S.X S.σSq (S.ν n) ε) atTop (𝓝 0) := by
  intro ε hε
  set C4 : ℝ := ∫ z : ℝ, z ^ 4 ∂(ProbabilityTheory.gaussianReal 0 1)
  have hC4_nn : 0 ≤ C4 := integral_nonneg fun z => by positivity
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Choose δ > 0 so that (C4 / (2 ε^2)) * δ^2 < η / 3
  set K : ℝ := C4 / (2 * ε ^ 2)
  have hK_nn : 0 ≤ K := div_nonneg hC4_nn (by positivity)
  set δ : ℝ := Real.sqrt (η / (3 * (K + 1)))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hη (by linarith))
  have hδ_sq : K * δ ^ 2 < η / 3 := by
    rw [Real.sq_sqrt (div_pos hη (by linarith)).le]
    have hK_lt : K < K + 1 := by linarith
    calc K * (η / (3 * (K + 1)))
        < (K + 1) * (η / (3 * (K + 1))) :=
          mul_lt_mul_of_pos_right hK_lt (div_pos hη (by linarith))
      _ = η / 3 := by field_simp [show K + 1 ≠ 0 by linarith]
  have hLε := Metric.tendsto_atTop.mp (hL ε hε) (2 * η / 3) (by linarith)
  have hLδ := Metric.tendsto_atTop.mp (hL δ hδ_pos) (η / (3 * (K + 1))) (div_pos hη (by linarith))
  rcases hLε with ⟨N1, hN1⟩
  rcases hLδ with ⟨N2, hN2⟩
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hR_nn : 0 ≤ rotarTruncatedRand μ S.X S.σSq (S.ν n) ε := by
    exact integral_nonneg fun ω => (rotar_chars_unit_bounds_det μ S (S.ν n ω) (S.ν_pos n ω) ε hε).1.1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hR_nn]
  -- Integrate the deterministic bound over ω
  have hR_int : Integrable (fun ω => rotarTruncated μ S.X S.σSq (S.ν n ω) ε) μ :=
    Integrable.of_bound
      (((measurable_of_countable fun k => rotarTruncated μ S.X S.σSq k ε).comp
        (S.ν_measurable n)).aestronglyMeasurable)
      1 (ae_of_all _ fun ω => by
        have hb := (rotar_chars_unit_bounds_det μ S (S.ν n ω) (S.ν_pos n ω) ε hε).1
        rw [Real.norm_of_nonneg hb.1]; exact hb.2)
  have hL_int : ∀ γ : ℝ, Integrable (fun ω => detLindeberg μ S.X S.σSq (S.ν n ω) γ) μ := fun γ =>
    Integrable.of_bound
      (((measurable_of_countable fun k => detLindeberg μ S.X S.σSq k γ).comp
        (S.ν_measurable n)).aestronglyMeasurable)
      1 (ae_of_all _ fun ω => by
        have hb := detLindeberg_bounds μ S (S.ν n ω) (S.ν_pos n ω) γ
        rw [Real.norm_of_nonneg hb.1]; exact hb.2)
  have h_rand_bound :
      rotarTruncatedRand μ S.X S.σSq (S.ν n) ε ≤
        (1 / 2 : ℝ) * randomLindebergExpr μ S.X S.σSq (S.ν n) ε +
          K * δ ^ 2 + K * randomLindebergExpr μ S.X S.σSq (S.ν n) δ := by
    have hpt : ∀ ω : Ω,
        rotarTruncated μ S.X S.σSq (S.ν n ω) ε ≤
          (1 / 2 : ℝ) * detLindeberg μ S.X S.σSq (S.ν n ω) ε +
            K * δ ^ 2 + K * detLindeberg μ S.X S.σSq (S.ν n ω) δ := fun ω => by
      have h := rotarTruncated_le_lindeberg_det μ S (S.ν n ω) (S.ν_pos n ω) hε hδ_pos
      dsimp [K] at *
      linarith
    have hrhs_int : Integrable (fun ω =>
        (1 / 2 : ℝ) * detLindeberg μ S.X S.σSq (S.ν n ω) ε +
          K * δ ^ 2 + K * detLindeberg μ S.X S.σSq (S.ν n ω) δ) μ :=
      (((hL_int ε).const_mul (1 / 2)).add (integrable_const (K * δ ^ 2))).add ((hL_int δ).const_mul K)
    calc rotarTruncatedRand μ S.X S.σSq (S.ν n) ε
        ≤ ∫ ω, ((1 / 2 : ℝ) * detLindeberg μ S.X S.σSq (S.ν n ω) ε +
            K * δ ^ 2 + K * detLindeberg μ S.X S.σSq (S.ν n ω) δ) ∂μ :=
          integral_mono hR_int hrhs_int hpt
      _ = (1 / 2 : ℝ) * randomLindebergExpr μ S.X S.σSq (S.ν n) ε +
            K * δ ^ 2 + K * randomLindebergExpr μ S.X S.σSq (S.ν n) δ := by
          have hadd1 := integral_add
            (((hL_int ε).const_mul (1 / 2)).add (integrable_const (K * δ ^ 2)))
            ((hL_int δ).const_mul K)
          have hadd2 := integral_add ((hL_int ε).const_mul (1 / 2)) (integrable_const (K * δ ^ 2))
          dsimp only [Pi.add_apply] at hadd1 hadd2
          rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const]
          simp only [randomLindebergExpr, detLindeberg, smul_eq_mul, Measure.real_def,
            measure_univ, ENNReal.toReal_one, one_mul]
          rw [integral_const_mul]
  have h1 := hN1 n (le_trans (le_max_left _ _) hn)
  have h2 := hN2 n (le_trans (le_max_right _ _) hn)
  rw [Real.dist_eq, sub_zero] at h1 h2
  have h1' : randomLindebergExpr μ S.X S.σSq (S.ν n) ε < 2 * η / 3 :=
    (le_abs_self _).trans_lt h1
  have h2' : randomLindebergExpr μ S.X S.σSq (S.ν n) δ < η / (3 * (K + 1)) :=
    (le_abs_self _).trans_lt h2
  have hK2 : K * randomLindebergExpr μ S.X S.σSq (S.ν n) δ ≤ η / 3 := by
    calc K * randomLindebergExpr μ S.X S.σSq (S.ν n) δ
        ≤ K * (η / (3 * (K + 1))) := mul_le_mul_of_nonneg_left h2'.le hK_nn
      _ ≤ (K + 1) * (η / (3 * (K + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_pos hη (by linarith)).le
      _ = η / 3 := by field_simp [show K + 1 ≠ 0 by linarith]
  linarith

end Papers.Y2026RandomRotarTrotter
