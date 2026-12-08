import Papers.Y2026RandomRotarTrotter.CoreLemmas

/-!
# Stage 2A Proofs: Lemma 3 (`trotter_ibp_bound`)

Proves the integration-by-parts representation on `C_B^2(ℝ)` via FTC + Fubini (avoiding general
Lebesgue–Stieltjes machinery) and connects it with `ibp_deriv_remainder_cb2_core` and
`ibp_deriv_remainder_cb3_core` to obtain all three single-summand Trotter bounds.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace Papers.Y2026RandomRotarTrotter

/-- Pointwise FTC identity splitting `∫_0^y h(x) dx` into positive (`Ioi 0`) and negative (`Iio 0`)
set integrals for any continuous `h : ℝ → ℝ`. -/
lemma intervalIntegral_zero_eq_pos_sub_neg {h : ℝ → ℝ} (hh : Continuous h) (y : ℝ) :
    ∫ x in (0 : ℝ)..y, h x =
      (∫ x in Ioi (0 : ℝ), Set.indicator {x : ℝ | x < y} h x) -
      (∫ x in Iio (0 : ℝ), Set.indicator {x : ℝ | y ≤ x} h x) := by
  rcases le_total 0 y with hy | hy
  · -- y ≥ 0: negative integral is 0, positive integral is ∫_{0}^y h
    have hneg0 : ∫ x in Iio (0 : ℝ), Set.indicator {x : ℝ | y ≤ x} h x = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have hnot : ¬ (y ≤ x) := not_le.mpr (lt_of_lt_of_le hx hy)
      exact Set.indicator_of_notMem hnot _
    have hpos : ∫ x in Ioi (0 : ℝ), Set.indicator {x : ℝ | x < y} h x = ∫ x in (0 : ℝ)..y, h x := by
      rw [intervalIntegral.integral_of_le hy]
      have h1 : ∫ x in Ioi (0 : ℝ), Set.indicator {x : ℝ | x < y} h x =
          ∫ x in Ioi (0 : ℝ) ∩ {x : ℝ | x < y}, h x := by
        have hms : MeasurableSet {x : ℝ | x < y} := measurableSet_Iio
        rw [setIntegral_indicator hms]
      rw [h1]
      have hset : Ioi (0 : ℝ) ∩ {x : ℝ | x < y} = Ioo (0 : ℝ) y := by
        ext x; simp [mem_Ioi, mem_Ioo]
      rw [hset, integral_Ioc_eq_integral_Ioo]
    rw [hneg0, sub_zero, hpos]
  · -- y ≤ 0: positive integral is 0, negative integral is ∫_y^0 h
    have hpos0 : ∫ x in Ioi (0 : ℝ), Set.indicator {x : ℝ | x < y} h x = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
      have hnot : ¬ (x < y) := not_lt.mpr (le_trans hy (le_of_lt hx))
      exact Set.indicator_of_notMem hnot _
    have hneg : ∫ x in Iio (0 : ℝ), Set.indicator {x : ℝ | y ≤ x} h x = ∫ x in y..(0 : ℝ), h x := by
      rw [intervalIntegral.integral_of_le hy]
      have h1 : ∫ x in Iio (0 : ℝ), Set.indicator {x : ℝ | y ≤ x} h x =
          ∫ x in Iio (0 : ℝ) ∩ {x : ℝ | y ≤ x}, h x := by
        have hms : MeasurableSet {x : ℝ | y ≤ x} := measurableSet_Ici
        rw [setIntegral_indicator hms]
      rw [h1]
      have hset : Iio (0 : ℝ) ∩ {x : ℝ | y ≤ x} = Ico y (0 : ℝ) := by
        ext x; simp [mem_Iio, mem_Ico, and_comm]
      rw [hset, integral_Ioc_eq_integral_Ioo, integral_Ico_eq_integral_Ioo]
    rw [hpos0, zero_sub, hneg, intervalIntegral.integral_symm 0 y, neg_neg]

/-- Fubini representation of `𝔼[g(t + Y)] - g(t)` for a centered `L¹` random variable `Y` and
`g ∈ C_B^2(ℝ)`. -/
lemma trotterOp_sub_eq_tail_integrals {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hYm : Measurable Y) (hY1 : Integrable Y μ)
    (hmean : ∫ ω, Y ω ∂μ = 0) {g : ℝ → ℝ} (hg : IsCBr 2 g) (t : ℝ) :
    let h : ℝ → ℝ := fun x => iteratedDeriv 1 g (t + x) - iteratedDeriv 1 g t
    IntegrableOn (fun x => h x * (1 - cdfOf μ Y x)) (Ioi 0) volume ∧
    IntegrableOn (fun x => h x * cdfOf μ Y x) (Iio 0) volume ∧
    trotterOp μ Y g t - g t =
      (∫ x in Ioi (0 : ℝ), h x * (1 - cdfOf μ Y x)) -
      (∫ x in Iio (0 : ℝ), h x * cdfOf μ Y x) := by
  intro h
  have hCD2 : ContDiff ℝ 2 g := hg.1
  have h_cont_g : Continuous g := hCD2.continuous
  have h_cont_g1 : Continuous (iteratedDeriv 1 g) := hCD2.continuous_iteratedDeriv 1 (by norm_num)
  have h_cont_h : Continuous h := (h_cont_g1.comp (continuous_const.add continuous_id)).sub continuous_const
  obtain ⟨C0, hC0⟩ := (hg.2 0 (by norm_num)).2
  obtain ⟨C1, hC1⟩ := (hg.2 1 (by norm_num)).2
  have hC1_nn : 0 ≤ C1 := le_trans (abs_nonneg _) (hC1 0)
  have hh_bd : ∀ x : ℝ, |h x| ≤ 2 * C1 := fun x => by
    dsimp [h]
    calc |iteratedDeriv 1 g (t + x) - iteratedDeriv 1 g t|
        ≤ |iteratedDeriv 1 g (t + x)| + |iteratedDeriv 1 g t| := abs_sub _ _
      _ ≤ C1 + C1 := add_le_add (hC1 _) (hC1 _)
      _ = 2 * C1 := by ring
  -- FTC for each ω: g(t + Y ω) - g t - g'(t) * Y ω = ∫_0^{Y ω} h x dx
  have hFTC : ∀ y : ℝ, g (t + y) - g t - iteratedDeriv 1 g t * y = ∫ x in (0 : ℝ)..y, h x := by
    intro y
    let F : ℝ → ℝ := fun x => g (t + x) - iteratedDeriv 1 g t * x
    have hF_deriv : ∀ x ∈ uIcc (0 : ℝ) y, HasDerivAt F (h x) x := by
      intro x _
      have hg_diff : DifferentiableAt ℝ g (t + x) :=
        hCD2.differentiable (by norm_num) (t + x)
      have hdg : HasDerivAt g (iteratedDeriv 1 g (t + x)) (t + x) := by
        have := hg_diff.hasDerivAt
        rwa [iteratedDeriv_one]
      have hlin : HasDerivAt (fun z : ℝ => t + z) 1 x :=
        ((hasDerivAt_const x t).add (hasDerivAt_id' x)).congr_deriv (zero_add 1)
      have h1 : HasDerivAt (fun z : ℝ => g (t + z)) (iteratedDeriv 1 g (t + x)) x :=
        (hdg.comp x hlin).congr_deriv (mul_one _)
      have h2 : HasDerivAt (fun z : ℝ => iteratedDeriv 1 g t * z) (iteratedDeriv 1 g t) x := by
        simpa using (hasDerivAt_id x).const_mul (iteratedDeriv 1 g t)
      exact h1.sub h2
    have h_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (h_cont_h.intervalIntegrable 0 y)
    simp only [F, add_zero, mul_zero, sub_zero] at h_eq
    linarith
  -- Product integrability on Ω × Ioi 0 and Ω × Iio 0
  let νPos : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let νNeg : Measure ℝ := volume.restrict (Iio (0 : ℝ))
  let fPos : Ω × ℝ → ℝ := fun p => Set.indicator {x : ℝ | x < Y p.1} h p.2
  let fNeg : Ω × ℝ → ℝ := fun p => Set.indicator {x : ℝ | Y p.1 ≤ x} h p.2
  have hfPos_meas : Measurable fPos := by
    have hset : MeasurableSet {p : Ω × ℝ | p.2 < Y p.1} :=
      measurableSet_lt measurable_snd (hYm.comp measurable_fst)
    have heq : fPos = Set.indicator {p : Ω × ℝ | p.2 < Y p.1} (fun p => h p.2) := by
      ext ⟨ω, x⟩; simp [fPos, Set.indicator]
    rw [heq]
    exact (h_cont_h.measurable.comp measurable_snd).indicator hset
  have hfNeg_meas : Measurable fNeg := by
    have hset : MeasurableSet {p : Ω × ℝ | Y p.1 ≤ p.2} :=
      measurableSet_le (hYm.comp measurable_fst) measurable_snd
    have heq : fNeg = Set.indicator {p : Ω × ℝ | Y p.1 ≤ p.2} (fun p => h p.2) := by
      ext ⟨ω, x⟩; simp [fNeg, Set.indicator]
    rw [heq]
    exact (h_cont_h.measurable.comp measurable_snd).indicator hset
  have hfPos_int : Integrable fPos (μ.prod νPos) := by
    rw [integrable_prod_iff hfPos_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun ω => ?_, ?_⟩
    · have hbd_int : IntegrableOn (fun x => (2 * C1 : ℝ)) (Ioo 0 (max (Y ω) 0)) volume :=
        integrableOn_const (by simp [Real.volume_Ioo])
      refine Integrable.mono' (g := Set.indicator (Ioo 0 (max (Y ω) 0)) (fun _ => 2 * C1))
        (by
          have : Integrable (Set.indicator (Ioo 0 (max (Y ω) 0)) (fun _ => (2 * C1 : ℝ))) volume :=
            (integrable_indicator_iff measurableSet_Ioo).mpr hbd_int
          exact this.integrableOn)
        (by
          have hms : MeasurableSet {x : ℝ | x < Y ω} := measurableSet_Iio
          exact (h_cont_h.measurable.indicator hms).aestronglyMeasurable)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      dsimp [fPos]
      by_cases hxy : x < Y ω
      · have hxmem : x ∈ Ioo 0 (max (Y ω) 0) := ⟨hx, lt_of_lt_of_le hxy (le_max_left _ _)⟩
        rw [Set.indicator_of_mem hxy, Set.indicator_of_mem hxmem]
        simpa [Real.norm_eq_abs] using hh_bd x
      · rw [Set.indicator_of_notMem hxy]
        simpa [Real.norm_eq_abs] using Set.indicator_nonneg (fun _ _ => by linarith) x
    · have h_norm_le : ∀ ω : Ω, ∫ x, ‖fPos (ω, x)‖ ∂νPos ≤ (2 * C1) * max (Y ω) 0 := fun ω => by
        have h1 : ∀ x ∈ Ioi (0 : ℝ), ‖fPos (ω, x)‖ ≤
            Set.indicator (Ioo 0 (max (Y ω) 0)) (fun _ => 2 * C1) x := fun x hx => by
          dsimp [fPos]
          by_cases hxy : x < Y ω
          · have hxmem : x ∈ Ioo 0 (max (Y ω) 0) := ⟨hx, lt_of_lt_of_le hxy (le_max_left _ _)⟩
            rw [Set.indicator_of_mem hxy, Set.indicator_of_mem hxmem]
            simpa [Real.norm_eq_abs] using hh_bd x
          · rw [Set.indicator_of_notMem hxy]
            simpa [Real.norm_eq_abs] using Set.indicator_nonneg (fun _ _ => by linarith) x
        have hg_int : Integrable (Set.indicator (Ioo 0 (max (Y ω) 0)) (fun _ => (2 * C1 : ℝ))) νPos :=
          ((integrable_indicator_iff measurableSet_Ioo).mpr
            (integrableOn_const (by simp [Real.volume_Ioo]))).integrableOn
        have h_mono : ∫ x, ‖fPos (ω, x)‖ ∂νPos ≤
            ∫ x, Set.indicator (Ioo 0 (max (Y ω) 0)) (fun _ => (2 * C1 : ℝ)) x ∂νPos :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hg_int
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact h1 x hx)
        have h_eval : ∫ x, Set.indicator (Ioo 0 (max (Y ω) 0)) (fun _ => (2 * C1 : ℝ)) x ∂νPos =
            (2 * C1) * max (Y ω) 0 := by
          dsimp [νPos]
          rw [setIntegral_indicator measurableSet_Ioo]
          have hinter : Ioi (0 : ℝ) ∩ Ioo 0 (max (Y ω) 0) = Ioo 0 (max (Y ω) 0) :=
            Set.inter_eq_right.mpr fun x hx => hx.1
          rw [hinter, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal (le_max_right _ _), mul_comm]
        exact h_mono.trans_eq h_eval
      have hmax_int : Integrable (fun ω => (2 * C1) * max (Y ω) 0) μ :=
        (hY1.sup (integrable_const 0)).const_mul (2 * C1)
      refine hmax_int.mono' ?_ (ae_of_all _ fun ω => ?_)
      · exact (hfPos_meas.norm.aestronglyMeasurable).integral_prod_right'
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact h_norm_le ω
  have hfNeg_int : Integrable fNeg (μ.prod νNeg) := by
    rw [integrable_prod_iff hfNeg_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun ω => ?_, ?_⟩
    · have hbd_int : IntegrableOn (fun _ => (2 * C1 : ℝ)) (Ico (min (Y ω) 0) 0) volume :=
        integrableOn_const (by simp [Real.volume_Ico])
      refine Integrable.mono' (g := Set.indicator (Ico (min (Y ω) 0) 0) (fun _ => 2 * C1))
        (by
          have : Integrable (Set.indicator (Ico (min (Y ω) 0) 0) (fun _ => (2 * C1 : ℝ))) volume :=
            (integrable_indicator_iff measurableSet_Ico).mpr hbd_int
          exact this.integrableOn)
        (by
          have hms : MeasurableSet {x : ℝ | Y ω ≤ x} := measurableSet_Ici
          exact (h_cont_h.measurable.indicator hms).aestronglyMeasurable)
        ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
      dsimp [fNeg]
      by_cases hyx : Y ω ≤ x
      · have hxmem : x ∈ Ico (min (Y ω) 0) 0 := ⟨le_trans (min_le_left _ _) hyx, hx⟩
        rw [Set.indicator_of_mem hyx, Set.indicator_of_mem hxmem]
        simpa [Real.norm_eq_abs] using hh_bd x
      · rw [Set.indicator_of_notMem hyx]
        simpa [Real.norm_eq_abs] using Set.indicator_nonneg (fun _ _ => by linarith) x
    · have h_norm_le : ∀ ω : Ω, ∫ x, ‖fNeg (ω, x)‖ ∂νNeg ≤ (2 * C1) * (-min (Y ω) 0) := fun ω => by
        have h1 : ∀ x ∈ Iio (0 : ℝ), ‖fNeg (ω, x)‖ ≤
            Set.indicator (Ico (min (Y ω) 0) 0) (fun _ => 2 * C1) x := fun x hx => by
          dsimp [fNeg]
          by_cases hyx : Y ω ≤ x
          · have hxmem : x ∈ Ico (min (Y ω) 0) 0 := ⟨le_trans (min_le_left _ _) hyx, hx⟩
            rw [Set.indicator_of_mem hyx, Set.indicator_of_mem hxmem]
            simpa [Real.norm_eq_abs] using hh_bd x
          · rw [Set.indicator_of_notMem hyx]
            simpa [Real.norm_eq_abs] using Set.indicator_nonneg (fun _ _ => by linarith) x
        have hg_int : Integrable (Set.indicator (Ico (min (Y ω) 0) 0) (fun _ => (2 * C1 : ℝ))) νNeg :=
          ((integrable_indicator_iff measurableSet_Ico).mpr
            (integrableOn_const (by simp [Real.volume_Ico]))).integrableOn
        have h_mono : ∫ x, ‖fNeg (ω, x)‖ ∂νNeg ≤
            ∫ x, Set.indicator (Ico (min (Y ω) 0) 0) (fun _ => (2 * C1 : ℝ)) x ∂νNeg :=
          integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hg_int
            (by filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx; exact h1 x hx)
        have h_eval : ∫ x, Set.indicator (Ico (min (Y ω) 0) 0) (fun _ => (2 * C1 : ℝ)) x ∂νNeg =
            (2 * C1) * (-min (Y ω) 0) := by
          dsimp [νNeg]
          rw [setIntegral_indicator measurableSet_Ico]
          have hinter : Iio (0 : ℝ) ∩ Ico (min (Y ω) 0) 0 = Ico (min (Y ω) 0) 0 :=
            Set.inter_eq_right.mpr fun x hx => hx.2
          rw [hinter, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ico, zero_sub,
            ENNReal.toReal_ofReal (neg_nonneg.mpr (min_le_right _ _)), mul_comm]
        exact h_mono.trans_eq h_eval
      have hmin_int : Integrable (fun ω => (2 * C1) * (-min (Y ω) 0)) μ :=
        (hY1.inf (integrable_const 0)).neg.const_mul (2 * C1)
      refine hmin_int.mono' ?_ (ae_of_all _ fun ω => ?_)
      · exact (hfNeg_meas.norm.aestronglyMeasurable).integral_prod_right'
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact h_norm_le ω
  -- Evaluate inner μ-integrals after swapping
  have h_inner_pos : ∀ x : ℝ, ∫ ω, fPos (ω, x) ∂μ = h x * (1 - cdfOf μ Y x) := fun x => by
    have hset : {ω : Ω | x < Y ω} = {ω : Ω | Y ω ≤ x}ᶜ := by ext ω; simp
    have heq : (fun ω => fPos (ω, x)) = Set.indicator {ω : Ω | x < Y ω} (fun _ => h x) := by
      ext ω; simp [fPos, Set.indicator]
    rw [heq, integral_indicator (measurableSet_lt measurable_const hYm), setIntegral_const,
      smul_eq_mul, Measure.real_def, hset,
      measure_compl (measurableSet_le hYm measurable_const) (measure_ne_top μ _),
      measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one, cdfOf,
      mul_comm]
  have h_inner_neg : ∀ x : ℝ, ∫ ω, fNeg (ω, x) ∂μ = h x * cdfOf μ Y x := fun x => by
    have heq : (fun ω => fNeg (ω, x)) = Set.indicator {ω : Ω | Y ω ≤ x} (fun _ => h x) := by
      ext ω; simp [fNeg, Set.indicator]
    rw [heq, integral_indicator (measurableSet_le hYm measurable_const), setIntegral_const,
      smul_eq_mul, Measure.real_def, cdfOf, mul_comm]
  have hIntPos : IntegrableOn (fun x => h x * (1 - cdfOf μ Y x)) (Ioi 0) volume := by
    have h1 := hfPos_int.swap.integral_prod_left
    exact h1.congr (ae_of_all _ fun x => h_inner_pos x)
  have hIntNeg : IntegrableOn (fun x => h x * cdfOf μ Y x) (Iio 0) volume := by
    have h1 := hfNeg_int.swap.integral_prod_left
    exact h1.congr (ae_of_all _ fun x => h_inner_neg x)
  refine ⟨hIntPos, hIntNeg, ?_⟩
  have hgY_int : Integrable (fun ω => g (t + Y ω)) μ :=
    Integrable.of_bound ((h_cont_g.measurable.comp (measurable_const.add hYm)).aestronglyMeasurable)
      C0 (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC0 _)
  have h_lhs :
      trotterOp μ Y g t - g t =
        ∫ ω, (g (t + Y ω) - g t - iteratedDeriv 1 g t * Y ω) ∂μ := by
    have hsub1 := integral_sub (hgY_int.sub (integrable_const (g t))) (hY1.const_mul (iteratedDeriv 1 g t))
    have hsub2 := integral_sub hgY_int (integrable_const (g t))
    dsimp only [Pi.sub_apply] at hsub1 hsub2
    rw [hsub1, hsub2, integral_const_mul, hmean, mul_zero, sub_zero, integral_const]
    simp [trotterOp]
  rw [h_lhs]
  have h_pt : (fun ω => g (t + Y ω) - g t - iteratedDeriv 1 g t * Y ω) =
      fun ω => (∫ x, fPos (ω, x) ∂νPos) - (∫ x, fNeg (ω, x) ∂νNeg) := by
    ext ω
    rw [hFTC (Y ω), intervalIntegral_zero_eq_pos_sub_neg h_cont_h (Y ω)]
  rw [h_pt, integral_sub hfPos_int.integral_prod_left hfNeg_int.integral_prod_left]
  rw [integral_integral_swap hfPos_int]
  have hswapNeg : (∫ ω, ∫ x, fNeg (ω, x) ∂νNeg ∂μ) = ∫ x, ∫ ω, fNeg (ω, x) ∂μ ∂νNeg :=
    integral_integral_swap hfNeg_int
  rw [hswapNeg]
  simp_rw [h_inner_pos, h_inner_neg]
  rfl

/-- Second-moment Fubini identity: for any `Y ∈ L²(μ)`,
`(1/2) 𝔼[Y²] = ∫_{x > 0} x (1 - F_Y(x)) dx - ∫_{x < 0} x F_Y(x) dx`. -/
lemma half_second_moment_eq_tail_integrals {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Y : Ω → ℝ) (hYm : Measurable Y) (hY2 : MemLp Y 2 μ) :
    IntegrableOn (fun x : ℝ => x * (1 - cdfOf μ Y x)) (Ioi 0) volume ∧
    IntegrableOn (fun x : ℝ => x * cdfOf μ Y x) (Iio 0) volume ∧
    (1 / 2 : ℝ) * ∫ ω, Y ω ^ 2 ∂μ =
      (∫ x in Ioi (0 : ℝ), x * (1 - cdfOf μ Y x)) -
      (∫ x in Iio (0 : ℝ), x * cdfOf μ Y x) := by
  let Ypos : Ω → ℝ := fun ω => max (Y ω) 0
  let Yneg : Ω → ℝ := fun ω => max (-Y ω) 0
  have hYpos_m : Measurable Ypos := hYm.max measurable_const
  have hYneg_m : Measurable Yneg := hYm.neg.max measurable_const
  have hYpos_2 : MemLp Ypos 2 μ := by
    refine hY2.mono hYpos_m.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp [Ypos]
    rcases le_total (Y ω) 0 with h | h
    · rw [max_eq_right h, abs_zero]; exact abs_nonneg _
    · rw [max_eq_left h, abs_of_nonneg h]
  have hYneg_2 : MemLp Yneg 2 μ := by
    refine hY2.mono hYneg_m.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp [Yneg]
    rcases le_total (Y ω) 0 with h | h
    · rw [max_eq_left (neg_nonneg.mpr h), abs_of_nonneg (neg_nonneg.mpr h), abs_of_nonpos h]
    · rw [max_eq_right (neg_nonpos.mpr h), abs_zero]; exact abs_nonneg _
  have htailPos := nonneg_sq_eq_two_integral_tail μ Ypos hYpos_m (fun _ => le_max_right _ _) hYpos_2
  have htailNeg := nonneg_sq_eq_two_integral_tail μ Yneg hYneg_m (fun _ => le_max_right _ _) hYneg_2
  have hpos_ae :
      (fun x : ℝ => x * (1 - cdfOf μ Y x)) =ᵐ[volume.restrict (Ioi 0)]
        (fun x : ℝ => x * (μ {ω | x < Ypos ω}).toReal) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := hx
    have hcomp : {ω | x < Y ω} = {ω | Y ω ≤ x}ᶜ := by ext ω; simp
    have hset : {ω | x < Ypos ω} = {ω | x < Y ω} := by
      ext ω; simp only [mem_ofPred_eq, Ypos, lt_sup_iff]
      exact ⟨fun h => h.resolve_right (not_lt.mpr hx_pos.le), Or.inl⟩
    rw [hset, hcomp, cdfOf,
      measure_compl (measurableSet_le hYm measurable_const) (measure_ne_top μ _),
      measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one]
  have hneg_ae :
      (fun v : ℝ => v * cdfOf μ Y (-v)) =ᵐ[volume.restrict (Ioi 0)]
        (fun v : ℝ => v * (μ {ω | v < Yneg ω}).toReal) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      meas_le_ae_eq_meas_lt μ (volume.restrict (Ioi 0)) Yneg] with v hv hm
    have hv_pos : 0 < v := hv
    have hset : {ω | Y ω ≤ -v} = {ω | v ≤ Yneg ω} := by
      ext ω; simp only [mem_ofPred_eq, Yneg, le_sup_iff, le_neg]
      exact ⟨Or.inl, fun h => h.resolve_right (not_le.mpr hv_pos)⟩
    rw [cdfOf, hset, hm]
  have hIntPos : IntegrableOn (fun x : ℝ => x * (1 - cdfOf μ Y x)) (Ioi 0) volume :=
    htailPos.1.congr hpos_ae.symm
  have hIntNeg_v : IntegrableOn (fun v : ℝ => v * cdfOf μ Y (-v)) (Ioi 0) volume :=
    htailNeg.1.congr hneg_ae.symm
  have hIntNeg : IntegrableOn (fun x : ℝ => x * cdfOf μ Y x) (Iio 0) volume := by
    have h1 : Integrable (Set.indicator (Ioi (0 : ℝ)) (fun v : ℝ => (-v) * cdfOf μ Y (-v))) volume := by
      have hneg : IntegrableOn (fun v : ℝ => (-v) * cdfOf μ Y (-v)) (Ioi 0) volume := by
        have : (fun v : ℝ => (-v) * cdfOf μ Y (-v)) = fun v => -(v * cdfOf μ Y (-v)) := by
          ext v; ring
        rw [this]; exact hIntNeg_v.neg
      exact (integrable_indicator_iff measurableSet_Ioi).mpr hneg
    have h2 : Integrable (fun x : ℝ => Set.indicator (Ioi (0 : ℝ)) (fun v : ℝ => (-v) * cdfOf μ Y (-v)) (-x)) volume :=
      h1.comp_neg
    have h3 : (fun x : ℝ => Set.indicator (Ioi (0 : ℝ)) (fun v : ℝ => (-v) * cdfOf μ Y (-v)) (-x)) =
        Set.indicator (Iio (0 : ℝ)) (fun x : ℝ => x * cdfOf μ Y x) := by
      ext x
      by_cases hx : x ∈ Iio (0 : ℝ)
      · have hmx : -x ∈ Ioi (0 : ℝ) := by simp only [mem_Iio, mem_Ioi] at hx ⊢; linarith
        rw [Set.indicator_of_mem hmx, Set.indicator_of_mem hx, neg_neg]
      · have hmx : -x ∉ Ioi (0 : ℝ) := by simp only [mem_Iio, mem_Ioi] at hx ⊢; linarith
        rw [Set.indicator_of_notMem hmx, Set.indicator_of_notMem hx]
    rw [h3] at h2
    exact (integrable_indicator_iff measurableSet_Iio).mp h2
  refine ⟨hIntPos, hIntNeg, ?_⟩
  have hpos_val : ∫ x in Ioi (0 : ℝ), x * (1 - cdfOf μ Y x) = (1 / 2 : ℝ) * ∫ ω, Ypos ω ^ 2 ∂μ := by
    rw [integral_congr_ae hpos_ae]; linarith [htailPos.2]
  have hneg_val : ∫ x in Iio (0 : ℝ), x * cdfOf μ Y x = -(1 / 2 : ℝ) * ∫ ω, Yneg ω ^ 2 ∂μ := by
    have hchg : ∫ x in Iio (0 : ℝ), x * cdfOf μ Y x = ∫ v in Ioi (0 : ℝ), (-v) * cdfOf μ Y (-v) := by
      have hneg := Measure.integral_comp_mul_left
        (Set.indicator (Iio (0 : ℝ)) (fun x => x * cdfOf μ Y x)) (-1 : ℝ)
      simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi, ← hneg]
      congr 1; ext v
      by_cases hv : v ∈ Ioi (0 : ℝ)
      · have hmv : -v ∈ Iio (0 : ℝ) := by simp only [mem_Ioi, mem_Iio] at hv ⊢; linarith
        rw [Set.indicator_of_mem hmv, Set.indicator_of_mem hv]
      · have hmv : -v ∉ Iio (0 : ℝ) := by simp only [mem_Ioi, mem_Iio] at hv ⊢; linarith
        rw [Set.indicator_of_notMem hmv, Set.indicator_of_notMem hv]
    rw [hchg]
    have h1 : ∫ v in Ioi (0 : ℝ), (-v) * cdfOf μ Y (-v) = -∫ v in Ioi (0 : ℝ), v * cdfOf μ Y (-v) := by
      rw [← integral_neg]; congr 1; ext v; ring
    rw [h1, integral_congr_ae hneg_ae]
    linarith [htailNeg.2]
  have hsq : ∀ ω, Ypos ω ^ 2 + Yneg ω ^ 2 = Y ω ^ 2 := fun ω => by
    dsimp [Ypos, Yneg]
    rcases le_total (Y ω) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
  have hsum : ∫ ω, Y ω ^ 2 ∂μ = (∫ ω, Ypos ω ^ 2 ∂μ) + ∫ ω, Yneg ω ^ 2 ∂μ := by
    rw [← integral_add hYpos_2.integrable_sq hYneg_2.integrable_sq]
    congr 1; ext ω; exact (hsq ω).symm
  rw [hpos_val, hneg_val, hsum]; ring

/-- Complete proof of **Lemma 3** (`trotter_ibp_bound`). -/
theorem trotter_ibp_bound_proof {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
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
          (1 / 2 : ℝ) * supNorm (iteratedDeriv 3 g) * (rotarPseudoMoment3 μ X σ / a ^ 3)) := by
  intro σSq σ Y Ystar
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  -- Replace Xstar by a measurable version Xstar' =ᵐ Xstar
  let Xstar' : Ω → ℝ := hXstar.aemeasurable.mk Xstar
  have hXstar'_ae : Xstar =ᵐ[μ] Xstar' := hXstar.aemeasurable.ae_eq_mk
  have hXstar'_m : Measurable Xstar' := hXstar.aemeasurable.measurable_mk
  let Ystar' : Ω → ℝ := fun ω => Xstar' ω / a
  have hYstar'_m : Measurable Ystar' := hXstar'_m.div_const a
  have hYstar'_ae : Ystar =ᵐ[μ] Ystar' := by
    filter_upwards [hXstar'_ae] with ω hω; simp [Ystar, Ystar', hω]
  have hXstar'_map : μ.map Xstar' = ProbabilityTheory.gaussianReal 0 (Real.toNNReal σSq) :=
    (Measure.map_congr hXstar'_ae).symm.trans hXstar.map_eq
  have h_cdf_Ystar_eq : ∀ x : ℝ, cdfOf μ Ystar x = cdfOf μ Ystar' x := fun x => by
    rw [cdfOf, cdfOf]; congr 1
    refine measure_congr ?_
    filter_upwards [hYstar'_ae] with ω hω; simp [hω]
  have h_top_Ystar_eq : ∀ (g : ℝ → ℝ) (t : ℝ), trotterOp μ Ystar g t = trotterOp μ Ystar' g t :=
    fun g t => integral_congr_ae (by filter_upwards [hYstar'_ae] with ω hω; simp [hω])
  -- Scaling of CDFs: F_Y(x) = F_X(a * x) and F_{Ystar'}(x) = Φ_σ(a * x)
  have h_cdf_Y_scale : ∀ x : ℝ, cdfOf μ Y x = cdfOf μ X (a * x) := fun x => by
    rw [cdfOf, cdfOf]; congr 2; ext ω
    simp only [mem_ofPred_eq, Y, div_le_iff₀ ha, mul_comm x a]
  have h_cdf_Ystar_scale : ∀ x : ℝ, cdfOf μ Ystar' x = gaussianVarCdf σ (a * x) := fun x => by
    have hpre : {ω | Ystar' ω ≤ x} = Xstar' ⁻¹' Iic (a * x) := by
      ext ω; simp only [mem_ofPred_eq, mem_preimage, mem_Iic, Ystar', div_le_iff₀ ha, mul_comm x a]
    rw [cdfOf, hpre, ← Measure.map_apply hXstar'_m measurableSet_Iic, hXstar'_map]
    have hv : Real.toNNReal σSq = ⟨σ ^ 2, sq_nonneg σ⟩ := by
      ext; simp only [Real.coe_toNNReal σSq hvar.le, NNReal.coe_mk, σ]
      exact (Real.sq_sqrt hvar.le).symm
    rw [hv, gaussianVarCdf_eq_gaussianReal_toReal hσ_pos (a * x)]
  -- Moments of Y and Ystar'
  have hYm : Measurable Y := hXm.div_const a
  have hY2 : MemLp Y 2 μ := by
    have heq : Y = fun ω => (1 / a) * X ω := by ext ω; dsimp [Y]; ring
    rw [heq]; exact hX2.const_mul (1 / a)
  have hY1 : Integrable Y μ := (hY2.integrable one_le_two)
  have hY_mean : ∫ ω, Y ω ∂μ = 0 := by
    simp only [Y, div_eq_mul_inv, integral_mul_const, hmean, zero_mul]
  have hXstar'_2 : MemLp Xstar' 2 μ := by
    have hG2 : MemLp (id : ℝ → ℝ) 2 (ProbabilityTheory.gaussianReal 0 (Real.toNNReal σSq)) :=
      ProbabilityTheory.memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
    rw [← hXstar'_map] at hG2
    exact (memLp_map_measure_iff hG2.aestronglyMeasurable hXstar'_m.aemeasurable).mp hG2
  have hYstar'_2 : MemLp Ystar' 2 μ := by
    have heq : Ystar' = fun ω => (1 / a) * Xstar' ω := by ext ω; dsimp [Ystar']; ring
    rw [heq]; exact hXstar'_2.const_mul (1 / a)
  have hYstar'_1 : Integrable Ystar' μ := hYstar'_2.integrable one_le_two
  have hXstar'_mean : ∫ ω, Xstar' ω ∂μ = 0 := by
    have h1 : ∫ ω, Xstar' ω ∂μ = ∫ x : ℝ, x ∂(μ.map Xstar') :=
      (integral_map hXstar'_m.aemeasurable measurable_id.aestronglyMeasurable).symm
    rw [h1, hXstar'_map, ProbabilityTheory.integral_id_gaussianReal]
  have hYstar'_mean : ∫ ω, Ystar' ω ∂μ = 0 := by
    simp only [Ystar', div_eq_mul_inv, integral_mul_const, hXstar'_mean, zero_mul]
  have hY_sq : ∫ ω, Y ω ^ 2 ∂μ = σSq / a ^ 2 := by
    have hX_sq : ∫ ω, X ω ^ 2 ∂μ = σSq := by
      dsimp [σSq]
      rw [ProbabilityTheory.variance_eq_sub hX2, hmean, zero_pow two_ne_zero, sub_zero]; rfl
    have heq : (fun ω => Y ω ^ 2) = fun ω => X ω ^ 2 * (1 / a ^ 2) := by
      ext ω; dsimp [Y]; ring
    rw [heq, integral_mul_const, hX_sq]; ring
  have hYstar'_sq : ∫ ω, Ystar' ω ^ 2 ∂μ = σSq / a ^ 2 := by
    have hXstar'_sq : ∫ ω, Xstar' ω ^ 2 ∂μ = σSq := by
      have h1 : ∫ ω, Xstar' ω ^ 2 ∂μ = ∫ x : ℝ, x ^ 2 ∂(μ.map Xstar') :=
        (integral_map hXstar'_m.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
      rw [h1, hXstar'_map]
      have hvar_id := ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := Real.toNNReal σSq)
      have hsub := ProbabilityTheory.variance_eq_sub
        (ProbabilityTheory.memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top (μ := (0 : ℝ)) (v := Real.toNNReal σSq))
      simp only [Pi.pow_apply, id_eq] at hsub
      rw [hvar_id, ProbabilityTheory.integral_id_gaussianReal, zero_pow two_ne_zero, sub_zero] at hsub
      simp only [Real.coe_toNNReal σSq hvar.le] at hsub
      exact hsub.symm
    have heq : (fun ω => Ystar' ω ^ 2) = fun ω => Xstar' ω ^ 2 * (1 / a ^ 2) := by
      ext ω; dsimp [Ystar']; ring
    rw [heq, integral_mul_const, hXstar'_sq]; ring
  -- ∫_ℝ x (F_Y(x) - F_{Ystar'}(x)) dx = 0 and integrability of |x| |F_Y - F_{Ystar'}|
  have h_x_int_diff :
      Integrable (fun x : ℝ => x * (cdfOf μ Y x - cdfOf μ Ystar' x)) volume ∧
      ∫ x : ℝ, x * (cdfOf μ Y x - cdfOf μ Ystar' x) = 0 := by
    have hY_mom := half_second_moment_eq_tail_integrals μ Y hYm hY2
    have hYs_mom := half_second_moment_eq_tail_integrals μ Ystar' hYstar'_m hYstar'_2
    have hpos_int : IntegrableOn (fun x : ℝ => x * (cdfOf μ Y x - cdfOf μ Ystar' x)) (Ioi 0) volume := by
      have heq : (fun x : ℝ => x * (cdfOf μ Y x - cdfOf μ Ystar' x)) =
          fun x => x * (1 - cdfOf μ Ystar' x) - x * (1 - cdfOf μ Y x) := by ext x; ring
      rw [heq]; exact hYs_mom.1.sub hY_mom.1
    have hneg_int : IntegrableOn (fun x : ℝ => x * (cdfOf μ Y x - cdfOf μ Ystar' x)) (Iio 0) volume := by
      have heq : (fun x : ℝ => x * (cdfOf μ Y x - cdfOf μ Ystar' x)) =
          fun x => x * cdfOf μ Y x - x * cdfOf μ Ystar' x := by ext x; ring
      rw [heq]; exact hY_mom.2.1.sub hYs_mom.2.1
    have hae : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) =ᵐ[volume] univ := by
      have hc : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ = {0} := by
        ext x; simp [le_antisymm_iff]
      rw [ae_eq_set]
      refine ⟨by rw [Set.diff_univ]; simp, ?_⟩
      have hdiff : univ \ (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) = {0} := by
        rw [Set.diff_eq, Set.univ_inter, hc]
      rw [hdiff]; simp
    have hfull_int : Integrable (fun x : ℝ => x * (cdfOf μ Y x - cdfOf μ Ystar' x)) volume :=
      integrableOn_univ.mp ((integrableOn_congr_set_ae hae).mp (hpos_int.union hneg_int))
    refine ⟨hfull_int, ?_⟩
    have hsplit : ∫ x : ℝ, x * (cdfOf μ Y x - cdfOf μ Ystar' x) =
        (∫ x in Ioi (0 : ℝ), x * (cdfOf μ Y x - cdfOf μ Ystar' x)) +
        (∫ x in Iio (0 : ℝ), x * (cdfOf μ Y x - cdfOf μ Ystar' x)) := by
      rw [← setIntegral_univ, ← setIntegral_congr_set hae,
        setIntegral_union (by rw [Set.disjoint_left]; intro x h1 h2; simp only [mem_Ioi, mem_Iio] at h1 h2; linarith)
          measurableSet_Iio hpos_int hneg_int]
    rw [hsplit]
    have hp : ∫ x in Ioi (0 : ℝ), x * (cdfOf μ Y x - cdfOf μ Ystar' x) =
        (∫ x in Ioi (0 : ℝ), x * (1 - cdfOf μ Ystar' x)) -
        (∫ x in Ioi (0 : ℝ), x * (1 - cdfOf μ Y x)) := by
      rw [← integral_sub hYs_mom.1 hY_mom.1]; congr 1; ext x; ring
    have hn : ∫ x in Iio (0 : ℝ), x * (cdfOf μ Y x - cdfOf μ Ystar' x) =
        (∫ x in Iio (0 : ℝ), x * cdfOf μ Y x) -
        (∫ x in Iio (0 : ℝ), x * cdfOf μ Ystar' x) := by
      rw [← integral_sub hY_mom.2.1 hYs_mom.2.1]; congr 1; ext x; ring
    rw [hp, hn]
    linarith [hY_mom.2.2, hYs_mom.2.2, hY_sq, hYstar'_sq]
  -- Part 1: IBP identity
  have hPart1 : ∀ g : ℝ → ℝ, IsCBr 2 g → ∀ t : ℝ,
      trotterOp μ Y g t - trotterOp μ Ystar g t =
        - ∫ x : ℝ, (iteratedDeriv 1 g (t + x) - iteratedDeriv 1 g t - iteratedDeriv 2 g t * x) *
          (cdfOf μ Y x - cdfOf μ Ystar x) := by
    intro g hg t
    rw [h_top_Ystar_eq g t]
    simp_rw [h_cdf_Ystar_eq]
    have hY_rep := trotterOp_sub_eq_tail_integrals μ Y hYm hY1 hY_mean hg t
    have hYs_rep := trotterOp_sub_eq_tail_integrals μ Ystar' hYstar'_m hYstar'_1 hYstar'_mean hg t
    let h : ℝ → ℝ := fun x => iteratedDeriv 1 g (t + x) - iteratedDeriv 1 g t
    have hpos_int : IntegrableOn (fun x => h x * (cdfOf μ Y x - cdfOf μ Ystar' x)) (Ioi 0) volume := by
      have heq : (fun x => h x * (cdfOf μ Y x - cdfOf μ Ystar' x)) =
          fun x => h x * (1 - cdfOf μ Ystar' x) - h x * (1 - cdfOf μ Y x) := by ext x; ring
      rw [heq]; exact hYs_rep.1.sub hY_rep.1
    have hneg_int : IntegrableOn (fun x => h x * (cdfOf μ Y x - cdfOf μ Ystar' x)) (Iio 0) volume := by
      have heq : (fun x => h x * (cdfOf μ Y x - cdfOf μ Ystar' x)) =
          fun x => h x * cdfOf μ Y x - h x * cdfOf μ Ystar' x := by ext x; ring
      rw [heq]; exact hY_rep.2.1.sub hYs_rep.2.1
    have hae : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) =ᵐ[volume] univ := by
      have hc : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ = {0} := by
        ext x; simp [le_antisymm_iff]
      rw [ae_eq_set]
      refine ⟨by rw [Set.diff_univ]; simp, ?_⟩
      have hdiff : univ \ (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) = {0} := by
        rw [Set.diff_eq, Set.univ_inter, hc]
      rw [hdiff]; simp
    have hh_int : Integrable (fun x => h x * (cdfOf μ Y x - cdfOf μ Ystar' x)) volume :=
      integrableOn_univ.mp ((integrableOn_congr_set_ae hae).mp (hpos_int.union hneg_int))
    have h1 : trotterOp μ Y g t - trotterOp μ Ystar' g t =
        - ∫ x : ℝ, h x * (cdfOf μ Y x - cdfOf μ Ystar' x) := by
      have hsplit : ∫ x : ℝ, h x * (cdfOf μ Y x - cdfOf μ Ystar' x) =
          (∫ x in Ioi (0 : ℝ), h x * (cdfOf μ Y x - cdfOf μ Ystar' x)) +
          (∫ x in Iio (0 : ℝ), h x * (cdfOf μ Y x - cdfOf μ Ystar' x)) := by
        rw [← setIntegral_univ, ← setIntegral_congr_set hae,
          setIntegral_union (by rw [Set.disjoint_left]; intro x h1 h2; simp only [mem_Ioi, mem_Iio] at h1 h2; linarith)
            measurableSet_Iio hpos_int hneg_int]
      have hp : ∫ x in Ioi (0 : ℝ), h x * (cdfOf μ Y x - cdfOf μ Ystar' x) =
          (∫ x in Ioi (0 : ℝ), h x * (1 - cdfOf μ Ystar' x)) -
          (∫ x in Ioi (0 : ℝ), h x * (1 - cdfOf μ Y x)) := by
        rw [← integral_sub hYs_rep.1 hY_rep.1]; congr 1; ext x; ring
      have hn : ∫ x in Iio (0 : ℝ), h x * (cdfOf μ Y x - cdfOf μ Ystar' x) =
          (∫ x in Iio (0 : ℝ), h x * cdfOf μ Y x) -
          (∫ x in Iio (0 : ℝ), h x * cdfOf μ Ystar' x) := by
        rw [← integral_sub hY_rep.2.1 hYs_rep.2.1]; congr 1; ext x; ring
      linarith [hY_rep.2.2, hYs_rep.2.2, hsplit, hp, hn]
    have h2 : ∫ x : ℝ, (h x - iteratedDeriv 2 g t * x) * (cdfOf μ Y x - cdfOf μ Ystar' x) =
        ∫ x : ℝ, h x * (cdfOf μ Y x - cdfOf μ Ystar' x) := by
      have heq : (fun x => (h x - iteratedDeriv 2 g t * x) * (cdfOf μ Y x - cdfOf μ Ystar' x)) =
          fun x => h x * (cdfOf μ Y x - cdfOf μ Ystar' x) -
            iteratedDeriv 2 g t * (x * (cdfOf μ Y x - cdfOf μ Ystar' x)) := by ext x; ring
      rw [heq, integral_sub hh_int (h_x_int_diff.1.const_mul _), integral_const_mul,
        h_x_int_diff.2, mul_zero, sub_zero]
    rw [h1, ← h2]
  -- Global bound for X from CoreLemmas
  have hglobX := rotar_global_bound_core μ X hXm hX2 hmean hvar
  -- Change of variables helper: ∫ x, F (a * x) = (1 / a) * ∫ u, F u
  have h_abs_Y_int : Integrable (fun x : ℝ => |x| * |cdfOf μ Y x - cdfOf μ Ystar' x|) volume := by
    have heq : (fun x : ℝ => |x| * |cdfOf μ Y x - cdfOf μ Ystar' x|) =
        fun x => (1 / a) * (|a * x| * |cdfOf μ X (a * x) - gaussianVarCdf σ (a * x)|) := by
      ext x
      rw [h_cdf_Y_scale x, h_cdf_Ystar_scale x, abs_mul, abs_of_pos ha]
      field_simp [ha.ne']
    rw [heq]
    exact (hglobX.1.comp_mul_left' ha.ne').const_mul (1 / a)
  have h_abs_Y_val :
      ∫ x : ℝ, |x| * |cdfOf μ Y x - cdfOf μ Ystar' x| ≤ σSq / a ^ 2 := by
    have heq : (fun x : ℝ => |x| * |cdfOf μ Y x - cdfOf μ Ystar' x|) =
        fun x => (1 / a) * (|a * x| * |cdfOf μ X (a * x) - gaussianVarCdf σ (a * x)|) := by
      ext x
      rw [h_cdf_Y_scale x, h_cdf_Ystar_scale x, abs_mul, abs_of_pos ha]
      field_simp [ha.ne']
    rw [heq, integral_const_mul, Measure.integral_comp_mul_left
      (fun u => |u| * |cdfOf μ X u - gaussianVarCdf σ u|) a, abs_inv, abs_of_pos ha, smul_eq_mul]
    calc (1 / a) * (a⁻¹ * ∫ u : ℝ, |u| * |cdfOf μ X u - gaussianVarCdf σ u|)
        ≤ (1 / a) * (a⁻¹ * σSq) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hglobX.2 (inv_nonneg.mpr ha.le))
            (div_nonneg zero_le_one ha.le)
      _ = σSq / a ^ 2 := by field_simp [ha.ne']
  -- Helper: bound trotterDist by a uniform constant bound on |trotterOp Y - trotterOp Ystar|
  have h_ciSup_le : ∀ {f : ℝ → ℝ} {B : ℝ}, 0 ≤ B →
      (∀ t : ℝ, |trotterOp μ Y f t - trotterOp μ Ystar f t| ≤ B) →
      trotterDist μ Y Ystar f ≤ B := fun hB hpt => ciSup_le hpt
  refine ⟨hPart1, ?_, ?_, ?_⟩
  -- Part 2: C_B^2 bound
  · intro g hg ε hε
    have hmod_nn : 0 ≤ modCont (iteratedDeriv 2 g) ε := by
      obtain ⟨C2, hC2⟩ := (hg.2 2 (by norm_num)).2
      have hBdd : BddAbove {r : ℝ | ∃ u v : ℝ, |u - v| ≤ ε ∧
          r = |iteratedDeriv 2 g u - iteratedDeriv 2 g v|} := by
        refine ⟨2 * C2, ?_⟩
        rintro r ⟨u, v, _, rfl⟩
        calc |iteratedDeriv 2 g u - iteratedDeriv 2 g v|
            ≤ |iteratedDeriv 2 g u| + |iteratedDeriv 2 g v| := abs_sub _ _
          _ ≤ C2 + C2 := add_le_add (hC2 u) (hC2 v)
          _ = 2 * C2 := by ring
      have hmem : (0 : ℝ) ∈ {r : ℝ | ∃ u v : ℝ, |u - v| ≤ ε ∧
          r = |iteratedDeriv 2 g u - iteratedDeriv 2 g v|} :=
        ⟨0, 0, by simp [hε.le], by simp⟩
      exact le_csSup hBdd hmem
    have hsup1_nn : 0 ≤ supNorm (iteratedDeriv 1 g) := by
      obtain ⟨C1, hC1⟩ := (hg.2 1 (by norm_num)).2
      exact le_trans (abs_nonneg _) (le_ciSup ⟨C1, by rintro _ ⟨y, rfl⟩; exact hC1 y⟩ 0)
    have hsup2_nn : 0 ≤ supNorm (iteratedDeriv 2 g) := by
      obtain ⟨C2, hC2⟩ := (hg.2 2 (by norm_num)).2
      exact le_trans (abs_nonneg _) (le_ciSup ⟨C2, by rintro _ ⟨y, rfl⟩; exact hC2 y⟩ 0)
    have hRHS_nn : 0 ≤ modCont (iteratedDeriv 2 g) ε * (σSq / a ^ 2) +
        (2 * supNorm (iteratedDeriv 1 g) / ε + supNorm (iteratedDeriv 2 g)) *
          (1 / a ^ 2) *
          (∫ u in {u : ℝ | ε * a < |u|}, |u| * |cdfOf μ X u - gaussianVarCdf σ u|) := by
      have h1 : 0 ≤ modCont (iteratedDeriv 2 g) ε * (σSq / a ^ 2) := by positivity
      have h2 : 0 ≤ ∫ u in {u : ℝ | ε * a < |u|}, |u| * |cdfOf μ X u - gaussianVarCdf σ u| :=
        setIntegral_nonneg (measurableSet_lt measurable_const continuous_abs.measurable)
          fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
      have h3 : 0 ≤ 2 * supNorm (iteratedDeriv 1 g) / ε + supNorm (iteratedDeriv 2 g) := by positivity
      positivity
    refine h_ciSup_le hRHS_nn fun t => ?_
    rw [hPart1 g hg t, abs_neg]
    simp_rw [h_cdf_Ystar_eq]
    let A : Set ℝ := {x : ℝ | ε < |x|}
    have hAm : MeasurableSet A := measurableSet_lt measurable_const continuous_abs.measurable
    let K1 := modCont (iteratedDeriv 2 g) ε
    let K2 := 2 * supNorm (iteratedDeriv 1 g) / ε + supNorm (iteratedDeriv 2 g)
    let rem : ℝ → ℝ := fun x =>
      (iteratedDeriv 1 g (t + x) - iteratedDeriv 1 g t - iteratedDeriv 2 g t * x) *
        (cdfOf μ Y x - cdfOf μ Ystar' x)
    have hrem_bd : ∀ x : ℝ, |rem x| ≤
        K1 * (|x| * |cdfOf μ Y x - cdfOf μ Ystar' x|) +
        Set.indicator A (fun x => K2 * (|x| * |cdfOf μ Y x - cdfOf μ Ystar' x|)) x := fun x => by
      dsimp [rem]
      rw [abs_mul]
      have hcb2 := ibp_deriv_remainder_cb2_core hg hε t x
      by_cases hx : ε < |x|
      · rw [Set.indicator_of_mem hx]
        have h1 : 0 ≤ K1 * (|x| * |cdfOf μ Y x - cdfOf μ Ystar' x|) :=
          mul_nonneg hmod_nn (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        have h2 := mul_le_mul_of_nonneg_right (hcb2.2 hx) (abs_nonneg (cdfOf μ Y x - cdfOf μ Ystar' x))
        linarith
      · rw [Set.indicator_of_notMem hx, add_zero]
        have h2 := mul_le_mul_of_nonneg_right (hcb2.1 (not_lt.mp hx))
          (abs_nonneg (cdfOf μ Y x - cdfOf μ Ystar' x))
        linarith
    have hdom_int : Integrable (fun x : ℝ =>
        K1 * (|x| * |cdfOf μ Y x - cdfOf μ Ystar' x|) +
        Set.indicator A (fun x => K2 * (|x| * |cdfOf μ Y x - cdfOf μ Ystar' x|)) x) volume :=
      (h_abs_Y_int.const_mul K1).add ((h_abs_Y_int.const_mul K2).indicator hAm)
    have h_abs_le : |∫ x : ℝ, rem x| ≤
        ∫ x : ℝ, (K1 * (|x| * |cdfOf μ Y x - cdfOf μ Ystar' x|) +
          Set.indicator A (fun x => K2 * (|x| * |cdfOf μ Y x - cdfOf μ Ystar' x|)) x) := by
      refine (abs_integral_le_integral_abs).trans ?_
      refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hdom_int
        (ae_of_all _ hrem_bd)
    rw [integral_add (h_abs_Y_int.const_mul K1) ((h_abs_Y_int.const_mul K2).indicator hAm),
      integral_const_mul, integral_indicator hAm, integral_const_mul] at h_abs_le
    -- Change of variable on the tail integral over A = {|x| > ε}
    have htail_chg :
        ∫ x in A, |x| * |cdfOf μ Y x - cdfOf μ Ystar' x| =
          (1 / a ^ 2) * ∫ u in {u : ℝ | ε * a < |u|}, |u| * |cdfOf μ X u - gaussianVarCdf σ u| := by
      have h1 : ∀ x : ℝ, Set.indicator A (fun x => |x| * |cdfOf μ Y x - cdfOf μ Ystar' x|) x =
          (1 / a) * Set.indicator {u : ℝ | ε * a < |u|}
            (fun u => |u| * |cdfOf μ X u - gaussianVarCdf σ u|) (a * x) := fun x => by
        have hiff : x ∈ A ↔ a * x ∈ {u : ℝ | ε * a < |u|} := by
          simp only [A, mem_setOf_eq, abs_mul, abs_of_pos ha]
          rw [mul_comm ε a, mul_lt_mul_iff_right₀ ha]
        by_cases hx : x ∈ A
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mp hx),
            h_cdf_Y_scale x, h_cdf_Ystar_scale x, abs_mul, abs_of_pos ha]
          field_simp [ha.ne']
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hiff.mpr hx), mul_zero]
      rw [← integral_indicator hAm,
        show (fun x => Set.indicator A (fun x => |x| * |cdfOf μ Y x - cdfOf μ Ystar' x|) x) =
          fun x => (1 / a) * Set.indicator {u : ℝ | ε * a < |u|}
            (fun u => |u| * |cdfOf μ X u - gaussianVarCdf σ u|) (a * x) from funext h1,
        integral_const_mul, Measure.integral_comp_mul_left _ a, abs_inv, abs_of_pos ha, smul_eq_mul,
        integral_indicator (measurableSet_lt measurable_const continuous_abs.measurable)]
      field_simp [ha.ne']
    rw [htail_chg] at h_abs_le
    have h1 := mul_le_mul_of_nonneg_left h_abs_Y_val hmod_nn
    linarith
  -- Part 3: C_B^3 hybrid bound
  · intro g hg
    have hg2 : IsCBr 2 g := ⟨hg.1.of_le (by norm_num), fun k hk => hg.2 k (by omega)⟩
    have hsup1_nn : 0 ≤ supNorm (iteratedDeriv 1 g) := by
      obtain ⟨C1, hC1⟩ := (hg.2 1 (by norm_num)).2
      exact le_trans (abs_nonneg _) (le_ciSup ⟨C1, by rintro _ ⟨y, rfl⟩; exact hC1 y⟩ 0)
    have hsup2_nn : 0 ≤ supNorm (iteratedDeriv 2 g) := by
      obtain ⟨C2, hC2⟩ := (hg.2 2 (by norm_num)).2
      exact le_trans (abs_nonneg _) (le_ciSup ⟨C2, by rintro _ ⟨y, rfl⟩; exact hC2 y⟩ 0)
    have hsup3_nn : 0 ≤ supNorm (iteratedDeriv 3 g) := by
      obtain ⟨C3, hC3⟩ := (hg.2 3 (by norm_num)).2
      exact le_trans (abs_nonneg _) (le_ciSup ⟨C3, by rintro _ ⟨y, rfl⟩; exact hC3 y⟩ 0)
    let M := max (2 * supNorm (iteratedDeriv 1 g) + supNorm (iteratedDeriv 2 g))
        ((1 / 2 : ℝ) * supNorm (iteratedDeriv 3 g))
    have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
    have h_hyb_int : Integrable (fun x : ℝ => |x| * min |x| 1 * |cdfOf μ Y x - cdfOf μ Ystar' x|) volume := by
      refine h_abs_Y_int.mono' ?_ (ae_of_all _ fun x => ?_)
      · exact ((continuous_abs.measurable.mul (continuous_abs.measurable.min measurable_const)).aestronglyMeasurable).mul
          (by
            have h1 := h_abs_Y_int.aestronglyMeasurable
            -- Directly build measurability from monotone CDFs
            have hFY : Measurable (cdfOf μ Y) :=
              Measurable.ennreal_toReal (Monotone.measurable fun _ _ hst => measure_mono fun _ h => le_trans h hst)
            have hFYs : Measurable (cdfOf μ Ystar') :=
              Measurable.ennreal_toReal (Monotone.measurable fun _ _ hst => measure_mono fun _ h => le_trans h hst)
            exact (continuous_abs.measurable.comp (hFY.sub hFYs)).aestronglyMeasurable)
      · rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (le_min (abs_nonneg _) zero_le_one)) (abs_nonneg _))]
        calc |x| * min |x| 1 * |cdfOf μ Y x - cdfOf μ Ystar' x|
            ≤ |x| * 1 * |cdfOf μ Y x - cdfOf μ Ystar' x| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (abs_nonneg _)) (abs_nonneg _)
          _ = |x| * |cdfOf μ Y x - cdfOf μ Ystar' x| := by rw [mul_one]
    have h_hyb_chg :
        ∫ x : ℝ, |x| * min |x| 1 * |cdfOf μ Y x - cdfOf μ Ystar' x| =
          (1 / a ^ 2) * ∫ u : ℝ, |u| * min (|u| / a) 1 * |cdfOf μ X u - gaussianVarCdf σ u| := by
      have h1 : ∀ x : ℝ, |x| * min |x| 1 * |cdfOf μ Y x - cdfOf μ Ystar' x| =
          (1 / a) * (|a * x| * min (|a * x| / a) 1 * |cdfOf μ X (a * x) - gaussianVarCdf σ (a * x)|) := fun x => by
        rw [h_cdf_Y_scale x, h_cdf_Ystar_scale x, abs_mul, abs_of_pos ha, mul_div_cancel_left₀ _ ha.ne']
        field_simp [ha.ne']
      rw [show (fun x => |x| * min |x| 1 * |cdfOf μ Y x - cdfOf μ Ystar' x|) =
            fun x => (1 / a) * (|a * x| * min (|a * x| / a) 1 * |cdfOf μ X (a * x) - gaussianVarCdf σ (a * x)|)
            from funext h1,
        integral_const_mul, Measure.integral_comp_mul_left
          (fun u => |u| * min (|u| / a) 1 * |cdfOf μ X u - gaussianVarCdf σ u|) a,
        abs_inv, abs_of_pos ha, smul_eq_mul]
      field_simp [ha.ne']
    have hRHS_nn : 0 ≤ M * (1 / a ^ 2) *
        ∫ u : ℝ, |u| * min (|u| / a) 1 * |cdfOf μ X u - gaussianVarCdf σ u| := by
      have hint_nn : 0 ≤ ∫ u : ℝ, |u| * min (|u| / a) 1 * |cdfOf μ X u - gaussianVarCdf σ u| :=
        integral_nonneg fun u => mul_nonneg (mul_nonneg (abs_nonneg _)
          (le_min (div_nonneg (abs_nonneg _) ha.le) zero_le_one)) (abs_nonneg _)
      positivity
    refine h_ciSup_le hRHS_nn fun t => ?_
    rw [hPart1 g hg2 t, abs_neg]
    simp_rw [h_cdf_Ystar_eq]
    calc |∫ x : ℝ, (iteratedDeriv 1 g (t + x) - iteratedDeriv 1 g t - iteratedDeriv 2 g t * x) *
            (cdfOf μ Y x - cdfOf μ Ystar' x)|
        ≤ ∫ x : ℝ, |(iteratedDeriv 1 g (t + x) - iteratedDeriv 1 g t - iteratedDeriv 2 g t * x) *
            (cdfOf μ Y x - cdfOf μ Ystar' x)| := abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, M * (|x| * min |x| 1 * |cdfOf μ Y x - cdfOf μ Ystar' x|) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (h_hyb_int.const_mul M)
            (ae_of_all _ fun x => ?_)
          dsimp only
          rw [abs_mul]
          have hcb3 := (ibp_deriv_remainder_cb3_core hg t x).2
          have hmul := mul_le_mul_of_nonneg_right hcb3 (abs_nonneg (cdfOf μ Y x - cdfOf μ Ystar' x))
          linarith
      _ = M * ∫ x : ℝ, |x| * min |x| 1 * |cdfOf μ Y x - cdfOf μ Ystar' x| := integral_const_mul M _
      _ = M * (1 / a ^ 2) * ∫ u : ℝ, |u| * min (|u| / a) 1 * |cdfOf μ X u - gaussianVarCdf σ u| := by
          rw [h_hyb_chg]; ring
  -- Part 4: C_B^3 third pseudo-moment bound
  · intro hInt3 g hg
    have hg2 : IsCBr 2 g := ⟨hg.1.of_le (by norm_num), fun k hk => hg.2 k (by omega)⟩
    have hsup3_nn : 0 ≤ supNorm (iteratedDeriv 3 g) := by
      obtain ⟨C3, hC3⟩ := (hg.2 3 (by norm_num)).2
      exact le_trans (abs_nonneg _) (le_ciSup ⟨C3, by rintro _ ⟨y, rfl⟩; exact hC3 y⟩ 0)
    have h_sq_Y_int : Integrable (fun x : ℝ => x ^ 2 * |cdfOf μ Y x - cdfOf μ Ystar' x|) volume := by
      have heq : (fun x : ℝ => x ^ 2 * |cdfOf μ Y x - cdfOf μ Ystar' x|) =
          fun x => (1 / a ^ 2) * ((a * x) ^ 2 * |cdfOf μ X (a * x) - gaussianVarCdf σ (a * x)|) := by
        ext x; rw [h_cdf_Y_scale x, h_cdf_Ystar_scale x]; field_simp [ha.ne']
      rw [heq]
      exact (hInt3.comp_mul_left' ha.ne').const_mul (1 / a ^ 2)
    have h_sq_chg :
        ∫ x : ℝ, x ^ 2 * |cdfOf μ Y x - cdfOf μ Ystar' x| = rotarPseudoMoment3 μ X σ / a ^ 3 := by
      have heq : (fun x : ℝ => x ^ 2 * |cdfOf μ Y x - cdfOf μ Ystar' x|) =
          fun x => (1 / a ^ 2) * ((a * x) ^ 2 * |cdfOf μ X (a * x) - gaussianVarCdf σ (a * x)|) := by
        ext x; rw [h_cdf_Y_scale x, h_cdf_Ystar_scale x]; field_simp [ha.ne']
      rw [heq, integral_const_mul, Measure.integral_comp_mul_left
        (fun u => u ^ 2 * |cdfOf μ X u - gaussianVarCdf σ u|) a,
        abs_inv, abs_of_pos ha, smul_eq_mul, rotarPseudoMoment3]
      field_simp [ha.ne']
    have hRHS_nn : 0 ≤ (1 / 2 : ℝ) * supNorm (iteratedDeriv 3 g) * (rotarPseudoMoment3 μ X σ / a ^ 3) := by
      have hrho_nn : 0 ≤ rotarPseudoMoment3 μ X σ :=
        integral_nonneg fun u => mul_nonneg (sq_nonneg u) (abs_nonneg _)
      positivity
    refine h_ciSup_le hRHS_nn fun t => ?_
    rw [hPart1 g hg2 t, abs_neg]
    simp_rw [h_cdf_Ystar_eq]
    calc |∫ x : ℝ, (iteratedDeriv 1 g (t + x) - iteratedDeriv 1 g t - iteratedDeriv 2 g t * x) *
            (cdfOf μ Y x - cdfOf μ Ystar' x)|
        ≤ ∫ x : ℝ, |(iteratedDeriv 1 g (t + x) - iteratedDeriv 1 g t - iteratedDeriv 2 g t * x) *
            (cdfOf μ Y x - cdfOf μ Ystar' x)| := abs_integral_le_integral_abs
      _ ≤ ∫ x : ℝ, ((1 / 2 : ℝ) * supNorm (iteratedDeriv 3 g)) *
            (x ^ 2 * |cdfOf μ Y x - cdfOf μ Ystar' x|) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (h_sq_Y_int.const_mul _) (ae_of_all _ fun x => ?_)
          dsimp only
          rw [abs_mul]
          have hcb3 := (ibp_deriv_remainder_cb3_core hg t x).1
          have hmul := mul_le_mul_of_nonneg_right hcb3 (abs_nonneg (cdfOf μ Y x - cdfOf μ Ystar' x))
          linarith
      _ = ((1 / 2 : ℝ) * supNorm (iteratedDeriv 3 g)) *
            ∫ x : ℝ, x ^ 2 * |cdfOf μ Y x - cdfOf μ Ystar' x| := integral_const_mul _ _
      _ = (1 / 2 : ℝ) * supNorm (iteratedDeriv 3 g) * (rotarPseudoMoment3 μ X σ / a ^ 3) := by
          rw [h_sq_chg]

end Papers.Y2026RandomRotarTrotter
