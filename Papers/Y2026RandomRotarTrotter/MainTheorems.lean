import Papers.Y2026RandomRotarTrotter.TrotterTelescoping
import Papers.Y2026RandomRotarTrotter.GaussianSmoothingW1

/-!
# Stage 3B Proofs: Theorem 1 Part 2 (Random Rotar CLT) and Theorem 2 (Kolmogorov & `W_1` Rates)

Completes the proofs of:
- `random_rotar_clt_proof` (`ConvergesInDist` from `R_{ν_n}^{rand}(ε) → 0`)
- `random_rotar_kolmogorov_rate_proof` (explicit `4.12`, `2.19`, `2.00`, and `2.03` rates)
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace Papers.Y2026RandomRotarTrotter

/-! ### 1. Smoothness and `IsCBr` properties of Gaussian convolution -/

/-- Bounded continuous functions convolved with `normalPdf` belong to `C_B^2(ℝ)`. -/
lemma gaussConv_bounded_isCB2 {g : ℝ → ℝ} (hg_cont : Continuous g)
    {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ u : ℝ, |g u| ≤ M) {h : ℝ} (hh : 0 < h) :
    IsCBr 2 (fun y : ℝ => ∫ z : ℝ, g (y + h * z) * normalPdf z) := by
  have hlin : ∀ u : ℝ, |g u| ≤ M + 0 * |u| := fun u => by simpa using hg_bd u
  obtain ⟨hcd3, hid1, hid2, hid3⟩ := gaussConv_contDiff_three hg_cont hM le_rfl hlin hh
  set gh : ℝ → ℝ := fun y => ∫ z : ℝ, g (y + h * z) * normalPdf z
  -- Helper: bound |∫ g(y + h z) * (P z * normalPdf z)| ≤ M * ∫ |P z| * normalPdf z
  have hbound_P : ∀ (P : ℝ → ℝ) (C : ℝ), Continuous P → 0 ≤ C →
      (∃ k : ℕ, ∀ z : ℝ, |P z| ≤ C * (1 + |z| ^ k)) →
      ∃ B : ℝ, ∀ y : ℝ, |∫ z : ℝ, g (y + h * z) * (P z * normalPdf z)| ≤ B := by
    intro P C hPc hC ⟨k, hPb⟩
    have h0 := integrable_abs_pow_mul_exp_neg_sq (c := (1 / 2 : ℝ)) (by norm_num) 0
    have hk := integrable_abs_pow_mul_exp_neg_sq (c := (1 / 2 : ℝ)) (by norm_num) k
    have hdom_int : Integrable (fun z : ℝ => M * (C * (1 + |z| ^ k) * normalPdf z)) volume := by
      refine (((h0.add hk).const_mul (M * C / Real.sqrt (2 * Real.pi)))).mono'
        (by dsimp [normalPdf]; fun_prop) (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg hM (mul_nonneg (mul_nonneg hC (by positivity))
        (show 0 ≤ normalPdf z by dsimp [normalPdf]; positivity)))]
      dsimp only [normalPdf, Pi.add_apply]
      rw [pow_zero, one_mul, show -(1 / 2 : ℝ) * z ^ 2 = -z ^ 2 / 2 by ring]
      have : M * (C * (1 + |z| ^ k) * (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi))) =
          M * C / Real.sqrt (2 * Real.pi) * (Real.exp (-z ^ 2 / 2) + |z| ^ k * Real.exp (-z ^ 2 / 2)) := by ring
      linarith
    refine ⟨∫ z : ℝ, M * (C * (1 + |z| ^ k) * normalPdf z), fun y => ?_⟩
    calc |∫ z : ℝ, g (y + h * z) * (P z * normalPdf z)|
        ≤ ∫ z : ℝ, |g (y + h * z) * (P z * normalPdf z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ, M * (C * (1 + |z| ^ k) * normalPdf z) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hdom_int
            (ae_of_all _ fun z => ?_)
          dsimp only
          rw [abs_mul, abs_mul, abs_of_pos (show 0 < normalPdf z by dsimp [normalPdf]; positivity)]
          have h1 := mul_le_mul (hg_bd (y + h * z)) (hPb z) (abs_nonneg _) hM
          have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ normalPdf z by dsimp [normalPdf]; positivity)
          linarith
  have hbd0 : ∃ B0 : ℝ, ∀ y : ℝ, |gh y| ≤ B0 := by
    obtain ⟨B0, hB0⟩ := hbound_P (fun _ => 1) 1 continuous_const zero_le_one ⟨0, fun _ => by simp⟩
    exact ⟨B0, fun y => by simpa [gh] using hB0 y⟩
  have hbd1 : ∃ B1 : ℝ, ∀ y : ℝ, |iteratedDeriv 1 gh y| ≤ B1 := by
    obtain ⟨B, hB⟩ := hbound_P (fun z => z) 1 continuous_id zero_le_one ⟨1, fun z => by simp [abs_nonneg]⟩
    refine ⟨(1 / h) * B, fun y => ?_⟩
    rw [hid1, abs_mul, abs_of_pos (by positivity : 0 < 1 / h)]
    exact mul_le_mul_of_nonneg_left (hB y) (by positivity)
  have hbd2 : ∃ B2 : ℝ, ∀ y : ℝ, |iteratedDeriv 2 gh y| ≤ B2 := by
    obtain ⟨B, hB⟩ := hbound_P (fun z => z ^ 2 - 1) 1 (by fun_prop) zero_le_one
      ⟨2, fun z => by
        rw [one_mul]; calc |z ^ 2 - 1| ≤ |z ^ 2| + |1| := abs_sub _ _
          _ = 1 + |z| ^ 2 := by rw [abs_pow, abs_one, add_comm]⟩
    refine ⟨(1 / h ^ 2) * B, fun y => ?_⟩
    rw [hid2, abs_mul, abs_of_pos (by positivity : 0 < 1 / h ^ 2)]
    exact mul_le_mul_of_nonneg_left (hB y) (by positivity)
  have hbd3 : ∃ B3 : ℝ, ∀ y : ℝ, |iteratedDeriv 3 gh y| ≤ B3 := by
    obtain ⟨B, hB⟩ := hbound_P (fun z => z ^ 3 - 3 * z) 4 (by fun_prop) (by norm_num)
      ⟨3, fun z => by
        have h1 : |z| ≤ 1 + |z| ^ 3 := by
          rcases le_total |z| 1 with hz | hz
          · linarith [pow_nonneg (abs_nonneg z) 3]
          · have := pow_le_pow_right₀ hz (by norm_num : 1 ≤ 3); rw [pow_one] at this; linarith
        calc |z ^ 3 - 3 * z| ≤ |z ^ 3| + |3 * z| := abs_sub _ _
          _ = |z| ^ 3 + 3 * |z| := by rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
          _ ≤ 4 * (1 + |z| ^ 3) := by linarith⟩
    refine ⟨(1 / h ^ 3) * B, fun y => ?_⟩
    rw [hid3, abs_mul, abs_of_pos (by positivity : 0 < 1 / h ^ 3)]
    exact mul_le_mul_of_nonneg_left (hB y) (by positivity)
  -- Uniform continuity from bounded derivative
  have huc_of_bd_deriv : ∀ (f : ℝ → ℝ), Differentiable ℝ f →
      (∃ B : ℝ, ∀ y : ℝ, |deriv f y| ≤ B) → UniformContinuous f := by
    intro f hdiff ⟨B, hB⟩
    have hBnn : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
    have hlip : LipschitzWith ⟨B, hBnn⟩ f :=
      lipschitzWith_of_nnnorm_deriv_le hdiff fun y =>
        show (‖deriv f y‖₊ : ℝ) ≤ (⟨B, hBnn⟩ : ℝ≥0) from by
          simpa [Real.norm_eq_abs] using hB y
    exact hlip.uniformContinuous
  refine ⟨hcd3.of_le (by norm_num), fun k hk => ?_⟩
  interval_cases k
  · rw [iteratedDeriv_zero]
    exact ⟨huc_of_bd_deriv gh (hcd3.differentiable (by norm_num))
      (by simpa [iteratedDeriv_one] using hbd1), hbd0⟩
  · exact ⟨huc_of_bd_deriv (iteratedDeriv 1 gh) (hcd3.differentiable_iteratedDeriv 1 (by norm_num))
      (by simpa [iteratedDeriv_succ] using hbd2), hbd1⟩
  · exact ⟨huc_of_bd_deriv (iteratedDeriv 2 gh) (hcd3.differentiable_iteratedDeriv 2 (by norm_num))
      (by simpa [iteratedDeriv_succ] using hbd3), hbd2⟩

/-- Bounded `LipschitzWith 1` functions convolved with `normalPdf` belong to `C_B^3(ℝ)`. -/
lemma gaussConv_bounded_lip1_isCB3 {g : ℝ → ℝ} (hg : LipschitzWith 1 g)
    {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ u : ℝ, |g u| ≤ M) {h : ℝ} (hh : 0 < h) :
    IsCBr 3 (fun y : ℝ => ∫ z : ℝ, g (y + h * z) * normalPdf z) := by
  have hcb2 := gaussConv_bounded_isCB2 hg.continuous hM hg_bd hh
  have hlin : ∀ u : ℝ, |g u| ≤ M + 0 * |u| := fun u => by simpa using hg_bd u
  obtain ⟨hcd3, _, _, hid3⟩ := gaussConv_contDiff_three hg.continuous hM le_rfl hlin hh
  set gh : ℝ → ℝ := fun y => ∫ z : ℝ, g (y + h * z) * normalPdf z
  have hg_lip : ∀ x y : ℝ, |g x - g y| ≤ |x - y| := fun x y => by
    simpa [Real.dist_eq, NNReal.coe_one, one_mul] using hg.dist_le_mul x y
  -- gh3 is bounded and Lipschitz (since g is 1-Lipschitz)
  have hP3_int : Integrable (fun z : ℝ => |z ^ 3 - 3 * z| * normalPdf z) volume := by
    have h0 := integrable_abs_pow_mul_exp_neg_sq (c := (1 / 2 : ℝ)) (by norm_num) 0
    have h3 := integrable_abs_pow_mul_exp_neg_sq (c := (1 / 2 : ℝ)) (by norm_num) 3
    refine ((h0.add h3).const_mul (4 / Real.sqrt (2 * Real.pi))).mono'
      (by dsimp [normalPdf]; fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (show 0 ≤ normalPdf z by dsimp [normalPdf]; positivity))]
    have h1 : |z| ≤ 1 + |z| ^ 3 := by
      rcases le_total |z| 1 with hz | hz
      · linarith [pow_nonneg (abs_nonneg z) 3]
      · have := pow_le_pow_right₀ hz (by norm_num : 1 ≤ 3); rw [pow_one] at this; linarith
    have hle : |z ^ 3 - 3 * z| ≤ 4 * (1 + |z| ^ 3) := by
      calc |z ^ 3 - 3 * z| ≤ |z ^ 3| + |3 * z| := abs_sub _ _
        _ = |z| ^ 3 + 3 * |z| := by rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        _ ≤ 4 * (1 + |z| ^ 3) := by linarith
    dsimp only [normalPdf, Pi.add_apply]
    rw [pow_zero, one_mul, show -(1 / 2 : ℝ) * z ^ 2 = -z ^ 2 / 2 by ring]
    have hstep := mul_le_mul_of_nonneg_right hle
      (div_nonneg (Real.exp_pos (-z ^ 2 / 2)).le (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).le)
    have hfactor : 4 * (1 + |z| ^ 3) * (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) =
        4 / Real.sqrt (2 * Real.pi) * (Real.exp (-z ^ 2 / 2) + |z| ^ 3 * Real.exp (-z ^ 2 / 2)) := by ring
    exact hstep.trans_eq hfactor
  have h3_bd : ∃ B3 : ℝ, ∀ y : ℝ, |iteratedDeriv 3 gh y| ≤ B3 := by
    refine ⟨(1 / h ^ 3) * (M * ∫ z : ℝ, |z ^ 3 - 3 * z| * normalPdf z), fun y => ?_⟩
    rw [hid3, abs_mul, abs_of_pos (by positivity : 0 < 1 / h ^ 3)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc |∫ z : ℝ, g (y + h * z) * ((z ^ 3 - 3 * z) * normalPdf z)|
        ≤ ∫ z : ℝ, |g (y + h * z) * ((z ^ 3 - 3 * z) * normalPdf z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ, M * (|z ^ 3 - 3 * z| * normalPdf z) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hP3_int.const_mul M)
            (ae_of_all _ fun z => ?_)
          dsimp only
          rw [abs_mul, abs_mul, abs_of_pos (show 0 < normalPdf z by dsimp [normalPdf]; positivity)]
          exact mul_le_mul_of_nonneg_right (hg_bd _) (mul_nonneg (abs_nonneg _)
            (show 0 ≤ normalPdf z by dsimp [normalPdf]; positivity))
      _ = M * ∫ z : ℝ, |z ^ 3 - 3 * z| * normalPdf z := integral_const_mul M _
  have h3_uc : UniformContinuous (iteratedDeriv 3 gh) := by
    set L : ℝ := (1 / h ^ 3) * ∫ z : ℝ, |z ^ 3 - 3 * z| * normalPdf z
    have hL_nn : 0 ≤ L := mul_nonneg (by positivity) (integral_nonneg fun z =>
      mul_nonneg (abs_nonneg _) (show 0 ≤ normalPdf z by dsimp [normalPdf]; positivity))
    have hlip : LipschitzWith ⟨L, hL_nn⟩ (iteratedDeriv 3 gh) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      change |iteratedDeriv 3 gh x - iteratedDeriv 3 gh y| ≤ L * |x - y|
      rw [hid3, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / h ^ 3)]
      have hint_x : ∀ w : ℝ, Integrable (fun z : ℝ => g (w + h * z) * ((z ^ 3 - 3 * z) * normalPdf z)) volume :=
        fun w => (hP3_int.const_mul M).mono'
          (((hg.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
            (by dsimp [normalPdf]; fun_prop)).aestronglyMeasurable)
          (ae_of_all _ fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (show 0 < normalPdf z by dsimp [normalPdf]; positivity)]
            exact mul_le_mul_of_nonneg_right (hg_bd _) (mul_nonneg (abs_nonneg _)
              (show 0 ≤ normalPdf z by dsimp [normalPdf]; positivity)))
      have hsub := integral_sub (hint_x x) (hint_x y)
      rw [← hsub]
      have hle : |∫ z : ℝ, (g (x + h * z) * ((z ^ 3 - 3 * z) * normalPdf z) -
          g (y + h * z) * ((z ^ 3 - 3 * z) * normalPdf z))| ≤
          |x - y| * ∫ z : ℝ, |z ^ 3 - 3 * z| * normalPdf z := by
        calc _ ≤ ∫ z : ℝ, |g (x + h * z) * ((z ^ 3 - 3 * z) * normalPdf z) -
                g (y + h * z) * ((z ^ 3 - 3 * z) * normalPdf z)| := abs_integral_le_integral_abs
          _ ≤ ∫ z : ℝ, |x - y| * (|z ^ 3 - 3 * z| * normalPdf z) := by
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hP3_int.const_mul |x - y|)
                (ae_of_all _ fun z => ?_)
              dsimp only
              have heq : g (x + h * z) * ((z ^ 3 - 3 * z) * normalPdf z) -
                  g (y + h * z) * ((z ^ 3 - 3 * z) * normalPdf z) =
                  (g (x + h * z) - g (y + h * z)) * ((z ^ 3 - 3 * z) * normalPdf z) := by ring
              rw [heq, abs_mul, abs_mul, abs_of_pos (show 0 < normalPdf z by dsimp [normalPdf]; positivity)]
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _)
                (show 0 ≤ normalPdf z by dsimp [normalPdf]; positivity))
              simpa [add_sub_add_right_eq_sub] using hg_lip (x + h * z) (y + h * z)
          _ = |x - y| * ∫ z : ℝ, |z ^ 3 - 3 * z| * normalPdf z := integral_const_mul _ _
      calc (1 / h ^ 3) * |∫ z : ℝ, _| ≤ (1 / h ^ 3) * (|x - y| * ∫ z : ℝ, |z ^ 3 - 3 * z| * normalPdf z) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = L * |x - y| := by dsimp [L]; ring
    exact hlip.uniformContinuous
  refine ⟨hcd3, fun k hk => ?_⟩
  by_cases hk2 : k ≤ 2
  · exact hcb2.2 k hk2
  · have hk3 : k = 3 := by omega
    subst hk3; exact ⟨h3_uc, h3_bd⟩

/-! ### 2. Theorem 1 Part 2: Random Rotar CLT (`ConvergesInDist`) -/

/-- **Theorem 1 (Part 2)**: The random Rotar condition implies convergence in distribution
`S_{ν_n} / B_{ν_n} →^d N(0, 1)`. -/
theorem random_rotar_clt_proof {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : RotarSetup Ω μ) (Xstar : Ω → ℝ)
    (hXstar : ProbabilityTheory.HasLaw Xstar (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)) μ)
    (hR : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => rotarTruncatedRand μ S.X S.σSq (S.ν n) ε) atTop (𝓝 0)) :
    ConvergesInDist μ (fun n => normalizedRandomSum S.X S.σSq (S.ν n)) Xstar := by
  intro f hf_cont ⟨M, hM_bd⟩
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hM_bd 0)
  rw [Metric.tendsto_atTop]
  intro η hη
  -- Step 1: Choose R ≥ 1 large enough that 2 * M / R^2 < η / 8
  set R : ℝ := max 1 (Real.sqrt (16 * (M + 1) / η))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hR_tail : 2 * M / R ^ 2 < η / 8 := by
    have h1 : 16 * (M + 1) / η ≤ R ^ 2 := by
      have hle : Real.sqrt (16 * (M + 1) / η) ≤ R := le_max_right _ _
      have hsq : (Real.sqrt (16 * (M + 1) / η)) ^ 2 ≤ R ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hR_pos]; exact hle)
      rwa [Real.sq_sqrt (div_nonneg (by linarith) hη.le)] at hsq
    rw [div_lt_iff₀ (sq_pos_of_pos hR_pos)]
    have h2 : 2 * M < 2 * (M + 1) := by linarith
    have h3 : 2 * (M + 1) = (η / 8) * (16 * (M + 1) / η) := by field_simp [hη.ne']; ring
    have h4 : (η / 8) * (16 * (M + 1) / η) ≤ (η / 8) * R ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith
  -- Step 2: Construct compactly supported continuous cutoff f_cut
  have hpsi_cont : Continuous psi7Cutoff := psi7_isCBr_and_supNorms_core.1.1.continuous
  obtain ⟨_, hpsi_bd⟩ := psi7_antitone_and_bounds
  let χ : ℝ → ℝ := fun x => psi7Cutoff (x - R) * psi7Cutoff (-x - R)
  have hχ_cont : Continuous χ :=
    (hpsi_cont.comp (continuous_id.sub continuous_const)).mul
      (hpsi_cont.comp (continuous_neg.sub continuous_const))
  have hχ_01 : ∀ x : ℝ, 0 ≤ χ x ∧ χ x ≤ 1 := fun x => by
    have h1 := hpsi_bd (x - R); have h2 := hpsi_bd (-x - R)
    exact ⟨mul_nonneg h1.1 h2.1, mul_le_one₀ h1.2 h2.1 h2.2⟩
  have hχ_one : ∀ x : ℝ, |x| ≤ R → χ x = 1 := fun x hx => by
    have hx1 : x - R ≤ 0 := by linarith [le_abs_self x]
    have hx2 : -x - R ≤ 0 := by linarith [neg_le_abs x]
    simp only [χ, psi7Cutoff, if_pos hx1, if_pos hx2, mul_one]
  have hχ_zero : ∀ x : ℝ, R + 1 ≤ |x| → χ x = 0 := fun x hx => by
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx
      have h1 : ¬ (x - R ≤ 0) := by linarith
      have h2 : 1 ≤ x - R := by linarith
      simp only [χ, psi7Cutoff, if_neg h1, if_pos h2, zero_mul]
    · rw [abs_of_neg hx0] at hx
      have h1 : ¬ (-x - R ≤ 0) := by linarith
      have h2 : 1 ≤ -x - R := by linarith
      simp only [χ, psi7Cutoff, if_neg h1, if_pos h2, mul_zero]
  let f_cut : ℝ → ℝ := fun x => f x * χ x
  have hfcut_cont : Continuous f_cut := hf_cont.mul hχ_cont
  have hfcut_bd : ∀ x : ℝ, |f_cut x| ≤ M := fun x => by
    rw [abs_mul, abs_of_nonneg (hχ_01 x).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hχ_01 x).2 |>.trans (hM_bd x)
  have hfcut_uc : UniformContinuous f_cut := by
    have hsupp : HasCompactSupport f_cut := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(R + 1)) (b := R + 1)) ?_
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hnot
      have hgt : R + 1 < |x| := by
        rw [mem_Icc] at hnot; push Not at hnot
        rcases le_or_gt 0 x with h | h
        · rw [abs_of_nonneg h]; exact hnot (by linarith)
        · rw [abs_of_neg h]; by_contra hle; push Not at hle; exact absurd (hnot (by linarith)) (by linarith)
      exact hx (by simp [f_cut, hχ_zero x hgt.le])
    exact hsupp.uniformContinuous_of_continuous hfcut_cont
  -- Step 3: Gaussian mollification f_sm ∈ C_B^2(ℝ) approximating f_cut uniformly within η / 8
  have h_moll : ∃ δ : ℝ, 0 < δ ∧
      ∀ y : ℝ, |(∫ z : ℝ, f_cut (y + δ * z) * normalPdf z) - f_cut y| ≤ η / 8 := by
    -- Choose K ≥ 1 so that 2 * M * ∫_{|z| > K} normalPdf z ≤ η / 16 (using Markov: ∫_{|z| > K} φ ≤ 1 / K^2)
    set K : ℝ := max 1 (Real.sqrt (32 * (M + 1) / η))
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    obtain ⟨ρ, hρ_pos, hρ_uc⟩ := Metric.uniformContinuous_iff.mp hfcut_uc (η / 16) (by linarith)
    set δ : ℝ := ρ / (2 * K)
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, fun y => ?_⟩
    have hpdf_int : Integrable normalPdf volume := by
      have : normalPdf = ProbabilityTheory.gaussianPDFReal 0 1 := funext normalPdf_eq_gaussianPDFReal
      rw [this]; exact ProbabilityTheory.integrable_gaussianPDFReal 0 1
    have hφ_cont : Continuous normalPdf :=
      (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2)).div_const _
    have hconv_int : Integrable (fun z : ℝ => f_cut (y + δ * z) * normalPdf z) volume :=
      (hpdf_int.const_mul M).mono'
        ((hfcut_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).mul hφ_cont).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < normalPdf z by dsimp [normalPdf]; positivity)]
          exact mul_le_mul_of_nonneg_right (hfcut_bd _) (show 0 ≤ normalPdf z by dsimp [normalPdf]; positivity))
    have hfcut_y : f_cut y = ∫ z : ℝ, f_cut y * normalPdf z := by
      rw [integral_const_mul, integral_normalPdf, mul_one]
    conv_lhs => rw [hfcut_y]
    have hsub := integral_sub hconv_int (hpdf_int.const_mul (f_cut y))
    rw [← hsub]
    let B : Set ℝ := {z : ℝ | |z| ≤ K}
    have hBm : MeasurableSet B := measurableSet_le continuous_abs.measurable measurable_const
    have hdiff_int : Integrable (fun z : ℝ => |f_cut (y + δ * z) - f_cut y| * normalPdf z) volume :=
      (hpdf_int.const_mul (2 * M)).mono'
        ((continuous_abs.comp ((hfcut_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).sub continuous_const)).mul
          hφ_cont).aestronglyMeasurable
        (ae_of_all _ fun z => by
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (show 0 ≤ normalPdf z by dsimp [normalPdf]; positivity))]
          refine mul_le_mul_of_nonneg_right ?_ (show 0 ≤ normalPdf z by dsimp [normalPdf]; positivity)
          calc |f_cut (y + δ * z) - f_cut y| ≤ |f_cut (y + δ * z)| + |f_cut y| := abs_sub _ _
            _ ≤ M + M := add_le_add (hfcut_bd _) (hfcut_bd _)
            _ = 2 * M := by ring)
    have hstep1 : |∫ z : ℝ, (f_cut (y + δ * z) * normalPdf z - f_cut y * normalPdf z)| ≤
        ∫ z : ℝ, |f_cut (y + δ * z) - f_cut y| * normalPdf z := by
      calc _ ≤ ∫ z : ℝ, |f_cut (y + δ * z) * normalPdf z - f_cut y * normalPdf z| :=
            abs_integral_le_integral_abs
        _ = ∫ z : ℝ, |f_cut (y + δ * z) - f_cut y| * normalPdf z := by
            congr 1; ext z
            rw [← sub_mul, abs_mul, abs_of_pos (show 0 < normalPdf z by dsimp [normalPdf]; positivity)]
    refine hstep1.trans ?_
    rw [← integral_add_compl hBm hdiff_int]
    -- Inside B = {|z| ≤ K}: |δ z| ≤ ρ/2 < ρ, so |f_cut(y + δ z) - f_cut(y)| ≤ η / 16
    have hIn : ∫ z in B, |f_cut (y + δ * z) - f_cut y| * normalPdf z ≤ η / 16 := by
      calc ∫ z in B, |f_cut (y + δ * z) - f_cut y| * normalPdf z
          ≤ ∫ z in B, (η / 16) * normalPdf z := by
            refine integral_mono_ae hdiff_int.integrableOn (hpdf_int.const_mul _).integrableOn ?_
            filter_upwards [ae_restrict_mem hBm] with z hz
            have hdist : dist (y + δ * z) y < ρ := by
              rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ_pos]
              have h1 : δ * |z| ≤ δ * K := mul_le_mul_of_nonneg_left hz hδ_pos.le
              have h2 : δ * K = ρ / 2 := by dsimp [δ]; field_simp [hK_pos.ne']
              linarith
            have hlt := hρ_uc hdist
            rw [Real.dist_eq] at hlt
            exact mul_le_mul_of_nonneg_right hlt.le (show 0 ≤ normalPdf z by dsimp [normalPdf]; positivity)
        _ = (η / 16) * ∫ z in B, normalPdf z := integral_const_mul _ _
        _ ≤ (η / 16) * ∫ z : ℝ, normalPdf z :=
            mul_le_mul_of_nonneg_left (setIntegral_le_integral hpdf_int
              (ae_of_all _ fun z => show 0 ≤ normalPdf z by dsimp [normalPdf]; positivity)) (by positivity)
        _ = η / 16 := by rw [integral_normalPdf, mul_one]
    -- Outside B = {|z| > K}: |f_cut(y + δ z) - f_cut(y)| ≤ 2 M, and ∫_{|z| > K} φ(z) ≤ (1/K^2) ∫ z^2 φ(z) = 1/K^2
    have hOut : ∫ z in Bᶜ, |f_cut (y + δ * z) - f_cut y| * normalPdf z ≤ η / 16 := by
      have hz2_int : Integrable (fun z : ℝ => z ^ 2 * normalPdf z) volume := by
        have h2 := integrable_abs_pow_mul_exp_neg_sq (c := (1 / 2 : ℝ)) (by norm_num) 2
        refine (h2.div_const (Real.sqrt (2 * Real.pi))).congr (ae_of_all _ fun z => ?_)
        dsimp [normalPdf]; rw [sq_abs, show -(1 / 2 : ℝ) * z ^ 2 = -z ^ 2 / 2 by ring]; ring
      have hz2_eq : ∫ z : ℝ, z ^ 2 * normalPdf z = 1 := by
        have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
        have hsub := ProbabilityTheory.variance_eq_sub
          (ProbabilityTheory.memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
        simp only [Pi.pow_apply, id_eq] at hsub
        rw [hvar, ProbabilityTheory.integral_id_gaussianReal, zero_pow two_ne_zero, sub_zero,
          NNReal.coe_one] at hsub
        rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
          integral_withDensity_eq_integral_toReal_smul (ProbabilityTheory.measurable_gaussianPDF 0 1)
            (ae_of_all _ fun _ => ProbabilityTheory.gaussianPDF_lt_top)] at hsub
        have heq : (fun z : ℝ => (ProbabilityTheory.gaussianPDF 0 1 z).toReal • z ^ 2) =
            fun z => z ^ 2 * normalPdf z := by
          ext z; rw [ProbabilityTheory.toReal_gaussianPDF, ← normalPdf_eq_gaussianPDFReal, smul_eq_mul, mul_comm]
        rw [heq] at hsub; exact hsub.symm
      have htail : ∫ z in Bᶜ, normalPdf z ≤ 1 / K ^ 2 := by
        calc ∫ z in Bᶜ, normalPdf z
            ≤ ∫ z in Bᶜ, (1 / K ^ 2) * (z ^ 2 * normalPdf z) := by
              refine integral_mono_ae hpdf_int.integrableOn (hz2_int.const_mul _).integrableOn ?_
              filter_upwards [ae_restrict_mem hBm.compl] with z hz
              have hgt : K < |z| := not_le.mp hz
              have hsq : K ^ 2 ≤ z ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hK_pos]; exact hgt.le)
              have h1 : normalPdf z ≤ (z ^ 2 / K ^ 2) * normalPdf z :=
                le_mul_of_one_le_left (show 0 ≤ normalPdf z by dsimp [normalPdf]; positivity)
                  ((one_le_div (sq_pos_of_pos hK_pos)).mpr hsq)
              linarith [show (z ^ 2 / K ^ 2) * normalPdf z = (1 / K ^ 2) * (z ^ 2 * normalPdf z) by ring]
          _ = (1 / K ^ 2) * ∫ z in Bᶜ, z ^ 2 * normalPdf z := integral_const_mul _ _
          _ ≤ (1 / K ^ 2) * ∫ z : ℝ, z ^ 2 * normalPdf z :=
              mul_le_mul_of_nonneg_left (setIntegral_le_integral hz2_int
                (ae_of_all _ fun z => mul_nonneg (sq_nonneg z) (show 0 ≤ normalPdf z by dsimp [normalPdf]; positivity)))
                (by positivity)
          _ = 1 / K ^ 2 := by rw [hz2_eq, mul_one]
      have hK_bd : 2 * M / K ^ 2 ≤ η / 16 := by
        have h1 : 32 * (M + 1) / η ≤ K ^ 2 := by
          have hle : Real.sqrt (32 * (M + 1) / η) ≤ K := le_max_right _ _
          have hsq : (Real.sqrt (32 * (M + 1) / η)) ^ 2 ≤ K ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hK_pos]; exact hle)
          rwa [Real.sq_sqrt (div_nonneg (by linarith) hη.le)] at hsq
        rw [div_le_iff₀ (sq_pos_of_pos hK_pos)]
        have h2 : 2 * M ≤ 2 * (M + 1) := by linarith
        have h3 : 2 * (M + 1) = (η / 16) * (32 * (M + 1) / η) := by field_simp [hη.ne']; ring
        have h4 : (η / 16) * (32 * (M + 1) / η) ≤ (η / 16) * K ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        linarith
      calc ∫ z in Bᶜ, |f_cut (y + δ * z) - f_cut y| * normalPdf z
          ≤ ∫ z in Bᶜ, (2 * M) * normalPdf z := by
            refine integral_mono_ae hdiff_int.integrableOn (hpdf_int.const_mul _).integrableOn
              (ae_of_all _ fun z => ?_)
            refine mul_le_mul_of_nonneg_right ?_ (show 0 ≤ normalPdf z by dsimp [normalPdf]; positivity)
            calc |f_cut (y + δ * z) - f_cut y| ≤ |f_cut (y + δ * z)| + |f_cut y| := abs_sub _ _
              _ ≤ M + M := add_le_add (hfcut_bd _) (hfcut_bd _)
              _ = 2 * M := by ring
        _ = (2 * M) * ∫ z in Bᶜ, normalPdf z := integral_const_mul _ _
        _ ≤ (2 * M) * (1 / K ^ 2) := mul_le_mul_of_nonneg_left htail (by positivity)
        _ = 2 * M / K ^ 2 := by ring
        _ ≤ η / 16 := hK_bd
    linarith
  obtain ⟨δ, hδ_pos, hδ_approx⟩ := h_moll
  let f_sm : ℝ → ℝ := fun y => ∫ z : ℝ, f_cut (y + δ * z) * normalPdf z
  have hfsm_cb2 : IsCBr 2 f_sm := gaussConv_bounded_isCB2 hfcut_cont hM_nn hfcut_bd hδ_pos
  -- Step 4: Choose ε > 0 so modCont (iteratedDeriv 2 f_sm) ε ≤ η / 8
  obtain ⟨ε, hε_pos, hε_uc⟩ := Metric.uniformContinuous_iff.mp (hfsm_cb2.2 2 (by norm_num)).1 (η / 8) (by linarith)
  have hmod_le : modCont (iteratedDeriv 2 f_sm) (ε / 2) ≤ η / 8 := by
    refine csSup_le ⟨0, 0, 0, by simp [(half_pos hε_pos).le], by simp⟩ ?_
    rintro r ⟨u, v, huv, rfl⟩
    have hlt : dist u v < ε := by rw [Real.dist_eq]; linarith
    exact le_of_lt (by simpa [Real.dist_eq] using hε_uc hlt)
  -- Step 5: Choose N so that C_fsm * R_{ν_n}^{rand}(ε / 2) < η / 8 for n ≥ max 1 N
  set C_fsm : ℝ := 2 * supNorm (iteratedDeriv 1 f_sm) / (ε / 2) + supNorm (iteratedDeriv 2 f_sm)
  have hCfsm_nn : 0 ≤ C_fsm := by
    obtain ⟨C1, hC1⟩ := (hfsm_cb2.2 1 (by norm_num)).2
    obtain ⟨C2, hC2⟩ := (hfsm_cb2.2 2 (by norm_num)).2
    have h1 : 0 ≤ supNorm (iteratedDeriv 1 f_sm) :=
      le_trans (abs_nonneg _) (le_ciSup ⟨C1, by rintro _ ⟨y, rfl⟩; exact hC1 y⟩ 0)
    have h2 : 0 ≤ supNorm (iteratedDeriv 2 f_sm) :=
      le_trans (abs_nonneg _) (le_ciSup ⟨C2, by rintro _ ⟨y, rfl⟩; exact hC2 y⟩ 0)
    positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hR (ε / 2) (by linarith))
    (η / (8 * (C_fsm + 1))) (div_pos hη (by linarith))
  refine ⟨max 1 N, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnN : N ≤ n := le_trans (le_max_right _ _) hn
  set Wn := normalizedRandomSum S.X S.σSq (S.ν n)
  -- Tail approximation helper: if ∫ Z^2 = 1 and Z is aemeasurable, then |∫ f(Z) - ∫ f_sm(Z)| ≤ 2M/R^2 + η/8
  have h_approx_rv : ∀ (Z : Ω → ℝ), AEMeasurable Z μ → Integrable (fun ω => Z ω ^ 2) μ →
      ∫ ω, Z ω ^ 2 ∂μ = 1 →
      |(∫ ω, f (Z ω) ∂μ) - (∫ ω, f_sm (Z ω) ∂μ)| ≤ 2 * M / R ^ 2 + η / 8 := by
    intro Z hZm hZ2 hZ2_eq
    have hfZ : Integrable (fun ω => f (Z ω)) μ :=
      Integrable.of_bound (hf_cont.measurable.comp_aemeasurable hZm).aestronglyMeasurable M
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hM_bd _)
    have hfcutZ : Integrable (fun ω => f_cut (Z ω)) μ :=
      Integrable.of_bound (hfcut_cont.measurable.comp_aemeasurable hZm).aestronglyMeasurable M
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hfcut_bd _)
    obtain ⟨Csm, hCsm⟩ := (hfsm_cb2.2 0 (by norm_num)).2
    have hfsmZ : Integrable (fun ω => f_sm (Z ω)) μ :=
      Integrable.of_bound (hfsm_cb2.1.continuous.measurable.comp_aemeasurable hZm).aestronglyMeasurable Csm
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; simpa [iteratedDeriv_zero] using hCsm _)
    have h1 : |(∫ ω, f (Z ω) ∂μ) - (∫ ω, f_cut (Z ω) ∂μ)| ≤ 2 * M / R ^ 2 := by
      rw [← integral_sub hfZ hfcutZ]
      calc |∫ ω, (f (Z ω) - f_cut (Z ω)) ∂μ|
          ≤ ∫ ω, |f (Z ω) - f_cut (Z ω)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ ω, (2 * M / R ^ 2) * Z ω ^ 2 ∂μ := by
            refine integral_mono (hfZ.sub hfcutZ).abs (hZ2.const_mul _) fun ω => ?_
            by_cases hRω : |Z ω| ≤ R
            · simp [f_cut, hχ_one (Z ω) hRω]; positivity
            · push Not at hRω
              have hsq : R ^ 2 ≤ Z ω ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hR_pos]; exact hRω.le)
              have hdiff : |f (Z ω) - f_cut (Z ω)| ≤ 2 * M := by
                calc |f (Z ω) - f_cut (Z ω)| ≤ |f (Z ω)| + |f_cut (Z ω)| := abs_sub _ _
                  _ ≤ M + M := add_le_add (hM_bd _) (hfcut_bd _)
                  _ = 2 * M := by ring
              have hmul : 2 * M ≤ (2 * M / R ^ 2) * Z ω ^ 2 := by
                have h1' : 1 ≤ Z ω ^ 2 / R ^ 2 := (one_le_div (sq_pos_of_pos hR_pos)).mpr hsq
                have h2' := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ 2 * M)
                linarith [show 2 * M * (Z ω ^ 2 / R ^ 2) = (2 * M / R ^ 2) * Z ω ^ 2 by ring]
              exact hdiff.trans hmul
        _ = 2 * M / R ^ 2 := by rw [integral_const_mul, hZ2_eq, mul_one]
    have h2 : |(∫ ω, f_cut (Z ω) ∂μ) - (∫ ω, f_sm (Z ω) ∂μ)| ≤ η / 8 := by
      rw [← integral_sub hfcutZ hfsmZ]
      calc |∫ ω, (f_cut (Z ω) - f_sm (Z ω)) ∂μ|
          ≤ ∫ ω, |f_cut (Z ω) - f_sm (Z ω)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ω, (η / 8) ∂μ := integral_mono (hfcutZ.sub hfsmZ).abs (integrable_const _) fun ω => by
            rw [abs_sub_comm]; exact hδ_approx (Z ω)
        _ = η / 8 := by simp [Measure.real_def]
    calc |(∫ ω, f (Z ω) ∂μ) - (∫ ω, f_sm (Z ω) ∂μ)|
        ≤ |(∫ ω, f (Z ω) ∂μ) - (∫ ω, f_cut (Z ω) ∂μ)| +
          |(∫ ω, f_cut (Z ω) ∂μ) - (∫ ω, f_sm (Z ω) ∂μ)| := abs_sub_le _ _ _
      _ ≤ 2 * M / R ^ 2 + η / 8 := add_le_add h1 h2
  -- Apply h_approx_rv to Wn and Xstar
  have hWn_m : Measurable Wn :=
    measurable_nat_indexed (S.ν_measurable n)
      (F := fun m ω => partialSum S.X m ω / stdSum S.σSq m) fun m =>
        (Finset.measurable_sum (Finset.Icc 1 m) fun j _ => S.X_measurable j).div_const (stdSum S.σSq m)
  obtain ⟨hWn_2, hWn_sq⟩ := normalizedRandomSum_second_moment μ S n
  have hXs_2 : Integrable (fun ω => Xstar ω ^ 2) μ := by
    have hG2 : MemLp (id : ℝ → ℝ) 2 (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)) :=
      ProbabilityTheory.memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top
    rw [← hXstar.map_eq] at hG2
    exact ((memLp_map_measure_iff hG2.aestronglyMeasurable hXstar.aemeasurable).mp hG2).integrable_sq
  have hXs_sq : ∫ ω, Xstar ω ^ 2 ∂μ = 1 := by
    have h1 : ∫ ω, Xstar ω ^ 2 ∂μ = ∫ x : ℝ, x ^ 2 ∂(μ.map Xstar) :=
      (integral_map hXstar.aemeasurable (continuous_pow 2).aestronglyMeasurable).symm
    rw [h1, hXstar.map_eq]
    have hvar := ProbabilityTheory.variance_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    have hsub := ProbabilityTheory.variance_eq_sub
      (ProbabilityTheory.memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top (μ := (0 : ℝ)) (v := (1 : ℝ≥0)))
    simp only [Pi.pow_apply, id_eq] at hsub
    rw [hvar, ProbabilityTheory.integral_id_gaussianReal, zero_pow two_ne_zero, sub_zero,
      NNReal.coe_one] at hsub
    exact hsub.symm
  have hA1 := h_approx_rv Wn hWn_m.aemeasurable hWn_2 hWn_sq
  have hA2 := h_approx_rv Xstar hXstar.aemeasurable hXs_2 hXs_sq
  -- Apply Theorem 1 quantitative C_B^2 bound to f_sm at t = 0
  have hT1 := (random_rotar_trotter_rate_quant μ S Xstar hXstar n hn1).1 f_sm hfsm_cb2 (ε / 2) (by linarith)
  have hBdd_dT : BddAbove (range fun t : ℝ => |trotterOp μ Wn f_sm t - trotterOp μ Xstar f_sm t|) := by
    obtain ⟨Csm, hCsm⟩ := (hfsm_cb2.2 0 (by norm_num)).2
    have hCsm_nn : 0 ≤ Csm := le_trans (abs_nonneg _) (hCsm 0)
    refine ⟨2 * Csm, ?_⟩
    rintro _ ⟨t, rfl⟩
    calc |trotterOp μ Wn f_sm t - trotterOp μ Xstar f_sm t|
        ≤ |trotterOp μ Wn f_sm t| + |trotterOp μ Xstar f_sm t| := abs_sub _ _
      _ ≤ Csm + Csm := add_le_add
          (trotterOp_abs_le μ Wn hCsm_nn (by simpa [iteratedDeriv_zero] using hCsm) t)
          (trotterOp_abs_le μ Xstar hCsm_nn (by simpa [iteratedDeriv_zero] using hCsm) t)
      _ = 2 * Csm := by ring
  have hT1_0 : |(∫ ω, f_sm (Wn ω) ∂μ) - (∫ ω, f_sm (Xstar ω) ∂μ)| ≤
      modCont (iteratedDeriv 2 f_sm) (ε / 2) + C_fsm * rotarTruncatedRand μ S.X S.σSq (S.ν n) (ε / 2) := by
    have hle := (le_ciSup hBdd_dT 0).trans hT1
    simpa [trotterOp, zero_add, C_fsm] using hle
  have hRn := hN n hnN
  rw [Real.dist_eq, sub_zero] at hRn
  have hRn' : rotarTruncatedRand μ S.X S.σSq (S.ν n) (ε / 2) < η / (8 * (C_fsm + 1)) :=
    (le_abs_self _).trans_lt hRn
  have hCRn : C_fsm * rotarTruncatedRand μ S.X S.σSq (S.ν n) (ε / 2) ≤ η / 8 := by
    calc C_fsm * rotarTruncatedRand μ S.X S.σSq (S.ν n) (ε / 2)
        ≤ C_fsm * (η / (8 * (C_fsm + 1))) := mul_le_mul_of_nonneg_left hRn'.le hCfsm_nn
      _ ≤ (C_fsm + 1) * (η / (8 * (C_fsm + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_pos hη (by linarith)).le
      _ = η / 8 := by field_simp [show C_fsm + 1 ≠ 0 by linarith]
  rw [Real.dist_eq]
  have htri : |(∫ ω, f (Wn ω) ∂μ) - (∫ ω, f (Xstar ω) ∂μ)| ≤
      |(∫ ω, f (Wn ω) ∂μ) - (∫ ω, f_sm (Wn ω) ∂μ)| +
      |(∫ ω, f_sm (Wn ω) ∂μ) - (∫ ω, f_sm (Xstar ω) ∂μ)| +
      |(∫ ω, f_sm (Xstar ω) ∂μ) - (∫ ω, f (Xstar ω) ∂μ)| := by
    calc _ ≤ |(∫ ω, f (Wn ω) ∂μ) - (∫ ω, f_sm (Wn ω) ∂μ)| +
            |(∫ ω, f_sm (Wn ω) ∂μ) - (∫ ω, f (Xstar ω) ∂μ)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith [abs_sub_le (∫ ω, f_sm (Wn ω) ∂μ) (∫ ω, f_sm (Xstar ω) ∂μ) (∫ ω, f (Xstar ω) ∂μ)]
  rw [abs_sub_comm (∫ ω, f_sm (Xstar ω) ∂μ)] at htri
  linarith

/-! ### 3. Theorem 2: Explicit Kolmogorov and `1`-Wasserstein rates -/

/-- Scaling derivatives of `f_h(y) = psi7Cutoff (y / h)` for `h > 0`. -/
lemma psi7_scaled_isCB3_and_norms {h : ℝ} (hh : 0 < h) :
    let fh : ℝ → ℝ := fun y => psi7Cutoff (y / h)
    IsCBr 3 fh ∧
    supNorm (iteratedDeriv 1 fh) = (35 / 16 : ℝ) / h ∧
    supNorm (iteratedDeriv 2 fh) < 7.514 / h ^ 2 ∧
    supNorm (iteratedDeriv 3 fh) = (105 / 2 : ℝ) / h ^ 3 := by
  intro fh
  obtain ⟨hpsi_cb3, h1, h2, h3⟩ := psi7_isCBr_and_supNorms_core
  -- iteratedDeriv k (fun y => f (y / h)) y = h⁻¹^k * iteratedDeriv k f (y / h)
  have hiter : ∀ k : ℕ, k ≤ 3 → ∀ y : ℝ,
      iteratedDeriv k fh y = (1 / h) ^ k * iteratedDeriv k psi7Cutoff (y / h) := by
    intro k hk
    induction k with
    | zero => intro y; simp [fh, iteratedDeriv_zero]
    | succ k ih =>
      intro y
      have hprev : iteratedDeriv k fh = fun x => (1 / h) ^ k * iteratedDeriv k psi7Cutoff (x / h) :=
        funext (ih (by omega))
      rw [iteratedDeriv_succ, hprev]
      have hdiff : DifferentiableAt ℝ (iteratedDeriv k psi7Cutoff) (y / h) :=
        hpsi_cb3.1.differentiable_iteratedDeriv k (by norm_cast) (y / h)
      have hd_psi : HasDerivAt (iteratedDeriv k psi7Cutoff) (iteratedDeriv (k + 1) psi7Cutoff (y / h)) (y / h) := by
        have := hdiff.hasDerivAt; rwa [← iteratedDeriv_succ] at this
      have hlin : HasDerivAt (fun x : ℝ => x / h) (1 / h) y := by
        simpa [one_div] using (hasDerivAt_id y).div_const h
      have hcomp := (hd_psi.comp y hlin).const_mul ((1 / h) ^ k)
      exact hcomp.deriv.trans (by rw [pow_succ]; ring)
  have hcd3 : ContDiff ℝ 3 fh :=
    hpsi_cb3.1.comp (contDiff_id.div_const h)
  have hsup_scale : ∀ k : ℕ, k ≤ 3 →
      supNorm (iteratedDeriv k fh) = supNorm (iteratedDeriv k psi7Cutoff) / h ^ k := by
    intro k hk
    have heq : (fun y : ℝ => |iteratedDeriv k fh y|) =
        fun y => (1 / h ^ k) * |iteratedDeriv k psi7Cutoff (y / h)| := by
      ext y; rw [hiter k hk y, abs_mul, abs_of_pos (by positivity : 0 < (1 / h) ^ k), one_div_pow]
    have hrange : range (fun y : ℝ => |iteratedDeriv k psi7Cutoff (y / h)|) =
        range (fun u : ℝ => |iteratedDeriv k psi7Cutoff u|) := by
      ext r; constructor
      · rintro ⟨y, rfl⟩; exact ⟨y / h, rfl⟩
      · rintro ⟨u, rfl⟩; exact ⟨u * h, by dsimp only; rw [mul_div_cancel_right₀ u hh.ne']⟩
    rw [supNorm, heq]
    change ⨆ y : ℝ, (1 / h ^ k) * |iteratedDeriv k psi7Cutoff (y / h)| = _
    rw [← Real.mul_iSup_of_nonneg (by positivity)]
    have hci : (⨆ y : ℝ, |iteratedDeriv k psi7Cutoff (y / h)|) = supNorm (iteratedDeriv k psi7Cutoff) := by
      rw [supNorm, iSup, iSup, hrange]
    rw [hci]; ring
  refine ⟨⟨hcd3, fun k hk => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨huc, C, hC⟩ := hpsi_cb3.2 k hk
    have h_eq : iteratedDeriv k fh = fun y => (1 / h) ^ k * iteratedDeriv k psi7Cutoff (y / h) :=
      funext (hiter k hk)
    rw [h_eq]
    have huc_div : UniformContinuous (fun y : ℝ => y / h) := by
      have hlip : LipschitzWith ⟨1 / h, by positivity⟩ (fun y : ℝ => y / h) :=
        LipschitzWith.of_dist_le_mul fun x y => by
          change |x / h - y / h| ≤ (1 / h) * |x - y|
          rw [← sub_div, abs_div, abs_of_pos hh]; ring_nf; rfl
      exact hlip.uniformContinuous
    have huc_mul : UniformContinuous (fun z : ℝ => (1 / h) ^ k * z) := by
      have hlip : LipschitzWith ⟨(1 / h) ^ k, by positivity⟩ (fun z : ℝ => (1 / h) ^ k * z) :=
        LipschitzWith.of_dist_le_mul fun x y => by
          change |(1 / h) ^ k * x - (1 / h) ^ k * y| ≤ (1 / h) ^ k * |x - y|
          rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < (1 / h) ^ k)]
      exact hlip.uniformContinuous
    refine ⟨huc_mul.comp (huc.comp huc_div), (1 / h) ^ k * C, fun y => ?_⟩
    rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / h) ^ k)]
    exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
  · rw [hsup_scale 1 (by norm_num), h1, pow_one]
  · rw [hsup_scale 2 (by norm_num)]
    exact div_lt_div_of_pos_right h2 (sq_pos_of_pos hh)
  · rw [hsup_scale 3 (by norm_num), h3]

/-- Helper for Theorem 2 (`W_1` bound): `W_1(W_n, X^*) ≤ 2.03 * Λ_{ν_n}^{1/3}` via `g_M`
truncation and dominated convergence. -/
lemma wasserstein1_lambda_rate_proof {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : RotarSetup Ω μ) (Xstar : Ω → ℝ)
    (hXstar : ProbabilityTheory.HasLaw Xstar (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)) μ)
    (n : ℕ) (hn : 1 ≤ n)
    (hInt3 : ∀ j : ℕ, 1 ≤ j →
      Integrable (fun u : ℝ => u ^ 2 * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u|))
    (hIntΛ : Integrable (fun ω => (1 / (stdSum S.σSq (S.ν n ω)) ^ 3) *
      (∑ j ∈ Finset.Icc 1 (S.ν n ω),
        rotarPseudoMoment3 μ (S.X j) (Real.sqrt (S.σSq j)))) μ) :
    wasserstein1Dist μ (normalizedRandomSum S.X S.σSq (S.ν n)) Xstar ≤
      2.03 * (rotarLambdaRand μ S.X S.σSq (S.ν n)) ^ (1 / 3 : ℝ) := by
  set W := normalizedRandomSum S.X S.σSq (S.ν n)
  set L := rotarLambdaRand μ S.X S.σSq (S.ν n)
  have hWm : Measurable W :=
    measurable_nat_indexed (S.ν_measurable n)
      (F := fun m ω => partialSum S.X m ω / stdSum S.σSq m) fun m =>
        (Finset.measurable_sum (Finset.Icc 1 m) fun j _ => S.X_measurable j).div_const (stdSum S.σSq m)
  have hT1 := (random_rotar_trotter_rate_quant μ S Xstar hXstar n hn).2.2 hInt3 hIntΛ
  have hL_nn : 0 ≤ L := integral_nonneg fun ω => by
    have hBm2_pos : 0 < varianceSum S.σSq (S.ν n ω) :=
      Finset.sum_pos (fun j hj => S.X_var_pos j (Finset.mem_Icc.mp hj).1)
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, S.ν_pos n ω⟩⟩
    have hBm_pos : 0 < stdSum S.σSq (S.ν n ω) := Real.sqrt_pos.mpr hBm2_pos
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
      integral_nonneg fun u => mul_nonneg (sq_nonneg u) (abs_nonneg _))
  have hW_int : Integrable W μ := by
    obtain ⟨hW2, _⟩ := normalizedRandomSum_second_moment μ S n
    exact ((memLp_two_iff_integrable_sq hWm.aestronglyMeasurable).mpr hW2).integrable one_le_two
  have hXs_int : Integrable Xstar μ := by
    have h1 : Integrable (id : ℝ → ℝ) (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)) :=
      (ProbabilityTheory.memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable one_le_two
    rw [← hXstar.map_eq] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable hXstar.aemeasurable).mp h1
  have hXs_abs : ∫ ω', |Xstar ω'| ∂μ = Real.sqrt (2 / Real.pi) := by
    rw [← integral_map hXstar.aemeasurable continuous_abs.aestronglyMeasurable, hXstar.map_eq,
      ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (ProbabilityTheory.measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => ProbabilityTheory.gaussianPDF_lt_top)]
    have heq : (fun z : ℝ => (ProbabilityTheory.gaussianPDF 0 1 z).toReal • |z|) =
        fun z => |z| * normalPdf z := by
      ext z; rw [ProbabilityTheory.toReal_gaussianPDF, ← normalPdf_eq_gaussianPDFReal, smul_eq_mul, mul_comm]
    rw [heq, integral_abs_mul_normalPdf]
  -- Elementary 1-Lipschitz property of clamp_M(u) = max (-M) (min M u)
  have hclamp_lip : ∀ (M : ℕ) (a b : ℝ),
      |max (-(M : ℝ)) (min (M : ℝ) a) - max (-(M : ℝ)) (min (M : ℝ) b)| ≤ |a - b| := by
    intro M a b
    have hmin : |min (M : ℝ) a - min (M : ℝ) b| ≤ |a - b| := by
      rcases le_total (M : ℝ) a with ha | ha <;> rcases le_total (M : ℝ) b with hb | hb
      · rw [min_eq_left ha, min_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left ha, min_eq_right hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right ha, min_eq_left hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right ha, min_eq_right hb]
    have hmax : ∀ u v : ℝ, |max (-(M : ℝ)) u - max (-(M : ℝ)) v| ≤ |u - v| := fun u v => by
      rcases le_total (-(M : ℝ)) u with hu | hu <;> rcases le_total (-(M : ℝ)) v with hv | hv
      · rw [max_eq_right hu, max_eq_right hv]
      · rw [max_eq_right hu, max_eq_left hv, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left hu, max_eq_right hv, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
    exact (hmax _ _).trans hmin
  have hW1_h : ∀ {h : ℝ}, 0 < h →
      wasserstein1Dist μ W Xstar ≤
        (2 * Real.exp (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * h ^ 2)) * L +
          2 * h * Real.sqrt (2 / Real.pi) := by
    intro h hh
    have hsm := wasserstein1_smoothing_bound μ Xstar hXstar W hW_int hh
    refine hsm.trans (add_le_add_left ?_ _)
    have hne : {r : ℝ | ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
        r = |(∫ ω, (∫ ω', g (W ω + h * Xstar ω') ∂μ) ∂μ) -
             (∫ ω, (∫ ω', g (Xstar ω + h * Xstar ω') ∂μ) ∂μ)|}.Nonempty :=
      ⟨0, fun _ => 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩
    refine csSup_le hne ?_
    rintro r ⟨g, hg, rfl⟩
    have hg_lip : ∀ x y : ℝ, |g x - g y| ≤ |x - y| := fun x y => by
      simpa [Real.dist_eq, NNReal.coe_one, one_mul] using hg.dist_le_mul x y
    let gM : ℕ → ℝ → ℝ := fun M x => max (-(M : ℝ)) (min (M : ℝ) (g x))
    have hgM_lip : ∀ M : ℕ, LipschitzWith 1 (gM M) := fun M =>
      LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
        simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
          (hclamp_lip M (g x) (g y)).trans (hg_lip x y)
    have hgM_bd : ∀ (M : ℕ) (u : ℝ), |gM M u| ≤ (M : ℝ) := fun M u => by
      rw [abs_le]; dsimp [gM]
      exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
    have hgM_le_g : ∀ (M : ℕ) (u : ℝ), |gM M u| ≤ |g u| := fun M u => by
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      dsimp [gM]
      rw [abs_le]; constructor
      · exact le_max_of_le_right (le_min (by linarith [abs_nonneg (g u)]) (neg_abs_le (g u)))
      · exact max_le (by linarith [abs_nonneg (g u)]) ((min_le_right _ _).trans (le_abs_self (g u)))
    let ghM : ℕ → ℝ → ℝ := fun M y => ∫ ω', gM M (y + h * Xstar ω') ∂μ
    let gh : ℝ → ℝ := fun y => ∫ ω', g (y + h * Xstar ω') ∂μ
    have hbound_M : ∀ M : ℕ, |(∫ ω, ghM M (W ω) ∂μ) - (∫ ω, ghM M (Xstar ω) ∂μ)| ≤
        (2 * Real.exp (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * h ^ 2)) * L := by
      intro M
      have heq_conv : ghM M = fun y => ∫ z : ℝ, gM M (y + h * z) * normalPdf z := by
        ext y; dsimp [ghM]
        have hcont : Continuous (fun z : ℝ => gM M (y + h * z)) :=
          (hgM_lip M).continuous.comp (continuous_const.add (continuous_const.mul continuous_id))
        rw [← integral_map hXstar.aemeasurable hcont.aestronglyMeasurable, hXstar.map_eq,
          ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
          integral_withDensity_eq_integral_toReal_smul (ProbabilityTheory.measurable_gaussianPDF 0 1)
            (ae_of_all _ fun _ => ProbabilityTheory.gaussianPDF_lt_top)]
        congr 1; ext z
        rw [ProbabilityTheory.toReal_gaussianPDF, ← normalPdf_eq_gaussianPDFReal, smul_eq_mul, mul_comm]
      have hcb3 : IsCBr 3 (ghM M) := by
        rw [heq_conv]
        exact gaussConv_bounded_lip1_isCB3 (hgM_lip M) (Nat.cast_nonneg M) (hgM_bd M) hh
      have hd3 := (gaussConv_lip1_bounds μ Xstar hXstar (gM M) (hgM_lip M) hh).2.2.2
      have hdT := hT1 (ghM M) hcb3
      have hBdd_dT : BddAbove (range fun t : ℝ => |trotterOp μ W (ghM M) t - trotterOp μ Xstar (ghM M) t|) := by
        obtain ⟨C0, hC0⟩ := (hcb3.2 0 (by norm_num)).2
        have hC0_nn : 0 ≤ C0 := le_trans (abs_nonneg _) (hC0 0)
        refine ⟨2 * C0, ?_⟩
        rintro _ ⟨t, rfl⟩
        calc |trotterOp μ W (ghM M) t - trotterOp μ Xstar (ghM M) t|
            ≤ |trotterOp μ W (ghM M) t| + |trotterOp μ Xstar (ghM M) t| := abs_sub _ _
          _ ≤ C0 + C0 := add_le_add
              (trotterOp_abs_le μ W hC0_nn (by simpa [iteratedDeriv_zero] using hC0) t)
              (trotterOp_abs_le μ Xstar hC0_nn (by simpa [iteratedDeriv_zero] using hC0) t)
          _ = 2 * C0 := by ring
      have h0 : |(∫ ω, ghM M (W ω) ∂μ) - (∫ ω, ghM M (Xstar ω) ∂μ)| ≤
          (1 / 2 : ℝ) * supNorm (iteratedDeriv 3 (ghM M)) * L := by
        simpa [trotterOp, zero_add] using (le_ciSup hBdd_dT 0).trans hdT
      refine h0.trans ?_
      have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd3 (by norm_num : (0 : ℝ) ≤ 1 / 2)) hL_nn
      linarith [show (1 / 2 : ℝ) * (4 * Real.exp (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * h ^ 2)) * L =
        (2 * Real.exp (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * h ^ 2)) * L by ring]
    have hghM_pt : ∀ y : ℝ, Tendsto (fun M => ghM M y) atTop (𝓝 (gh y)) := by
      intro y
      refine tendsto_integral_of_dominated_convergence
        (bound := fun ω' => |g 0| + |y| + h * |Xstar ω'|) ?_ ?_ ?_ ?_
      · exact fun M => ((hgM_lip M).continuous.measurable.comp_aemeasurable
          (aemeasurable_const.add (hXstar.aemeasurable.const_mul h))).aestronglyMeasurable
      · exact (integrable_const (|g 0| + |y|)).add (hXs_int.abs.const_mul h)
      · intro M
        refine ae_of_all _ fun ω' => ?_
        rw [Real.norm_eq_abs]
        have h1 := hgM_le_g M (y + h * Xstar ω')
        have h2 := hg_lip (y + h * Xstar ω') 0; rw [sub_zero] at h2
        have h3 : |g (y + h * Xstar ω')| - |g 0| ≤ |g (y + h * Xstar ω') - g 0| := abs_sub_abs_le_abs_sub _ _
        have h4 : |y + h * Xstar ω'| ≤ |y| + h * |Xstar ω'| := by
          calc |y + h * Xstar ω'| ≤ |y| + |h * Xstar ω'| := abs_add_le _ _
            _ = |y| + h * |Xstar ω'| := by rw [abs_mul, abs_of_pos hh]
        linarith
      · refine ae_of_all _ fun ω' => ?_
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |g (y + h * Xstar ω')|) fun M hM => ?_
        have hle : |g (y + h * Xstar ω')| ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM)
        dsimp [gM]
        rw [min_eq_right ((le_abs_self _).trans hle), max_eq_right (by linarith [neg_le_abs (g (y + h * Xstar ω'))])]
    have hghM_dom : ∀ (M : ℕ) (y : ℝ), |ghM M y| ≤ |g 0| + |y| + h * Real.sqrt (2 / Real.pi) := by
      intro M y
      have hdom_int : Integrable (fun ω' => |g 0| + |y| + h * |Xstar ω'|) μ :=
        (integrable_const (|g 0| + |y|)).add (hXs_int.abs.const_mul h)
      calc |ghM M y| ≤ ∫ ω', |gM M (y + h * Xstar ω')| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ ω', (|g 0| + |y| + h * |Xstar ω'|) ∂μ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hdom_int
              (ae_of_all _ fun ω' => ?_)
            have h1 := hgM_le_g M (y + h * Xstar ω')
            have h2 := hg_lip (y + h * Xstar ω') 0; rw [sub_zero] at h2
            have h3 : |g (y + h * Xstar ω')| - |g 0| ≤ |g (y + h * Xstar ω') - g 0| := abs_sub_abs_le_abs_sub _ _
            have h4 : |y + h * Xstar ω'| ≤ |y| + h * |Xstar ω'| := by
              calc |y + h * Xstar ω'| ≤ |y| + |h * Xstar ω'| := abs_add_le _ _
                _ = |y| + h * |Xstar ω'| := by rw [abs_mul, abs_of_pos hh]
            linarith
        _ = |g 0| + |y| + h * Real.sqrt (2 / Real.pi) := by
            have hadd := integral_add (integrable_const (|g 0| + |y|)) (hXs_int.abs.const_mul h)
            rw [hadd, integral_const, integral_const_mul, hXs_abs]
            simp [Measure.real_def]
    have h_outer : ∀ (Z : Ω → ℝ), Integrable Z μ →
        Tendsto (fun M => ∫ ω, ghM M (Z ω) ∂μ) atTop (𝓝 (∫ ω, gh (Z ω) ∂μ)) := by
      intro Z hZ
      refine tendsto_integral_of_dominated_convergence
        (bound := fun ω => |g 0| + |Z ω| + h * Real.sqrt (2 / Real.pi)) ?_ ?_ ?_ ?_
      · intro M
        have hcont : Continuous (ghM M) := (gaussConv_lip1_bounds μ Xstar hXstar (gM M) (hgM_lip M) hh).1.continuous
        exact (hcont.measurable.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
      · exact ((integrable_const |g 0|).add hZ.abs).add (integrable_const _)
      · exact fun M => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hghM_dom M (Z ω)
      · exact ae_of_all _ fun ω => hghM_pt (Z ω)
    have htend : Tendsto (fun M => |(∫ ω, ghM M (W ω) ∂μ) - (∫ ω, ghM M (Xstar ω) ∂μ)|) atTop
        (𝓝 |(∫ ω, gh (W ω) ∂μ) - (∫ ω, gh (Xstar ω) ∂μ)|) :=
      ((h_outer W hW_int).sub (h_outer Xstar hXs_int)).abs
    exact le_of_tendsto htend (Eventually.of_forall hbound_M)
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · rw [← hL0, Real.zero_rpow (by norm_num), mul_zero]
    by_contra hgt; push Not at hgt
    set h := wasserstein1Dist μ W Xstar / (4 * Real.sqrt (2 / Real.pi))
    have hh_pos : 0 < h := by positivity
    have hle := hW1_h hh_pos
    rw [← hL0, mul_zero, zero_add] at hle
    have heq : 2 * h * Real.sqrt (2 / Real.pi) = wasserstein1Dist μ W Xstar / 2 := by
      dsimp [h]; field_simp [(Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)).ne']; ring
    linarith
  · set h := Real.exp (-(1 / 6 : ℝ)) * L ^ (1 / 3 : ℝ)
    have hh_pos : 0 < h := by dsimp [h]; positivity
    exact (hW1_h hh_pos).trans (wasserstein_lambda_rate_const hL_pos)

/-- **Theorem 2 (`thm:kolmogorov_wasserstein_rates`)**: complete proof of all 4 explicit rates. -/
theorem random_rotar_kolmogorov_rate_proof {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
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
        2.03 * (rotarLambdaRand μ S.X S.σSq (S.ν n)) ^ (1 / 3 : ℝ)) := by
  intro W
  have hWm : Measurable W :=
    measurable_nat_indexed (S.ν_measurable n)
      (F := fun m ω => partialSum S.X m ω / stdSum S.σSq m) fun m =>
        (Finset.measurable_sum (Finset.Icc 1 m) fun j _ => S.X_measurable j).div_const (stdSum S.σSq m)
  have hT1 := random_rotar_trotter_rate_quant μ S Xstar hXstar n hn
  set κ := rotarKappaRand μ S.X S.σSq (S.ν n)
  have hκ_nn : 0 ≤ κ := (rotar_char_equiv_rand_core μ S).1 n hn 1 zero_lt_one le_rfl |>.2.1.1
  -- Trivial Kolmogorov bound Δ ≤ 1
  have hkolm_le_one : kolmogorovDist μ W Xstar ≤ 1 := by
    refine ciSup_le fun x => ?_
    have hW0 : 0 ≤ cdfOf μ W x := ENNReal.toReal_nonneg
    have hW1 : cdfOf μ W x ≤ 1 := by
      rw [cdfOf, ← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have hX0 : 0 ≤ cdfOf μ Xstar x := ENNReal.toReal_nonneg
    have hX1 : cdfOf μ Xstar x ≤ 1 := by
      rw [cdfOf, ← ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    rw [abs_le]; constructor <;> linarith
  -- Master Kolmogorov bound via ψ_7(y/h) for any 0 < h ≤ 1
  set A₁ : ℝ := 2 * (35 / 16 : ℝ) + 7.514 + (1 / 2 : ℝ) * (105 / 2)
  have hkolm_h : ∀ {h : ℝ}, 0 < h → h ≤ 1 →
      kolmogorovDist μ W Xstar ≤ A₁ * κ / h ^ 3 + h / Real.sqrt (2 * Real.pi) := by
    intro h hh hh1
    obtain ⟨hfh_cb3, hs1, hs2, hs3⟩ := psi7_scaled_isCB3_and_norms hh
    have hsm := trotter_kolmogorov_smoothing_core μ Xstar hXstar W hWm hh
    have hdT := hT1.2.1 (fun y => psi7Cutoff (y / h)) hfh_cb3
    have hM_le : max (2 * supNorm (iteratedDeriv 1 (fun y => psi7Cutoff (y / h))) +
        supNorm (iteratedDeriv 2 (fun y => psi7Cutoff (y / h))))
        ((1 / 2 : ℝ) * supNorm (iteratedDeriv 3 (fun y => psi7Cutoff (y / h)))) ≤ A₁ / h ^ 3 := by
      have hh2_ge : h ^ 3 ≤ h ^ 2 := by nlinarith [sq_nonneg h]
      have hh1_ge : h ^ 3 ≤ h := by nlinarith [sq_nonneg h]
      have hinv1 : 1 / h ≤ 1 / h ^ 3 := div_le_div_of_nonneg_left zero_le_one (by positivity) hh1_ge
      have hinv2 : 1 / h ^ 2 ≤ 1 / h ^ 3 := div_le_div_of_nonneg_left zero_le_one (by positivity) hh2_ge
      refine max_le ?_ ?_
      · rw [hs1]
        have h1' : 2 * ((35 / 16 : ℝ) / h) ≤ 2 * (35 / 16 : ℝ) / h ^ 3 := by
          have := mul_le_mul_of_nonneg_left hinv1 (by norm_num : (0 : ℝ) ≤ 2 * (35 / 16))
          linarith [show 2 * (35 / 16 : ℝ) * (1 / h) = 2 * ((35 / 16 : ℝ) / h) by ring,
            show 2 * (35 / 16 : ℝ) * (1 / h ^ 3) = 2 * (35 / 16 : ℝ) / h ^ 3 by ring]
        have h2' : supNorm (iteratedDeriv 2 (fun y => psi7Cutoff (y / h))) ≤ 7.514 / h ^ 3 := by
          have := mul_le_mul_of_nonneg_left hinv2 (by norm_num : (0 : ℝ) ≤ 7.514)
          linarith [show (7.514 : ℝ) * (1 / h ^ 2) = 7.514 / h ^ 2 by ring,
            show (7.514 : ℝ) * (1 / h ^ 3) = 7.514 / h ^ 3 by ring]
        have h3' : 0 ≤ (1 / 2 : ℝ) * (105 / 2) / h ^ 3 := by positivity
        dsimp [A₁]; linarith [show (2 * (35 / 16 : ℝ) + 7.514 + 1 / 2 * (105 / 2)) / h ^ 3 =
          2 * (35 / 16 : ℝ) / h ^ 3 + 7.514 / h ^ 3 + 1 / 2 * (105 / 2) / h ^ 3 by ring]
      · rw [hs3]; dsimp [A₁]
        have h1' : 0 ≤ (2 * (35 / 16 : ℝ) + 7.514) / h ^ 3 := by positivity
        linarith [show (2 * (35 / 16 : ℝ) + 7.514 + 1 / 2 * (105 / 2)) / h ^ 3 =
          (2 * (35 / 16 : ℝ) + 7.514) / h ^ 3 + 1 / 2 * ((105 / 2) / h ^ 3) by ring]
    have hstep := mul_le_mul_of_nonneg_right hM_le hκ_nn
    linarith [show A₁ / h ^ 3 * κ = A₁ * κ / h ^ 3 by ring]
  -- Tight bound for κ ≤ 0.00348 (covers both 0.0034 and the gap up to 0.00348!)
  have htight_0034 : κ ≤ 0.0034 → kolmogorovDist μ W Xstar ≤ 2.19 * κ ^ (1 / 4 : ℝ) := by
    intro hκ_le
    rcases eq_or_lt_of_le hκ_nn with hκ0 | hκ_pos
    · rw [← hκ0, Real.zero_rpow (by norm_num), mul_zero]
      by_contra hgt; push Not at hgt
      set h := min 1 ((kolmogorovDist μ W Xstar / 2) * Real.sqrt (2 * Real.pi))
      have hh_pos : 0 < h := lt_min zero_lt_one (by positivity)
      have hh1 : h ≤ 1 := min_le_left _ _
      have hle := hkolm_h hh_pos hh1
      rw [← hκ0, mul_zero, zero_div, zero_add] at hle
      have hle2 : h / Real.sqrt (2 * Real.pi) ≤ kolmogorovDist μ W Xstar / 2 := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
        exact min_le_right _ _
      linarith
    · obtain ⟨hh_pos, hh1, hconst⟩ := kolm_kappa_rate_const_tight hκ_pos hκ_le
      exact (hkolm_h hh_pos hh1).trans hconst
  refine ⟨?_, htight_0034, ?_⟩
  -- Part 1: Global 4.12 * κ^{1/4}
  · by_cases hκ1 : κ ≤ 0.0034
    · exact (htight_0034 hκ1).trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hκ_nn _))
    · push Not at hκ1
      by_cases hκ2 : 0.00348 < κ
      · exact hkolm_le_one.trans (kolm_kappa_rate_const_global hκ2)
      · push Not at hκ2
        -- Gap 0.0034 < κ ≤ 0.00348: h = 1 gives A₁ * κ + 1 / √(2π) ≤ 4.12 * κ^{1/4}
        have h1 := hkolm_h zero_lt_one le_rfl
        have hκ_pos : 0 < κ := by linarith
        have hpi_lb : 6.283 < 2 * Real.pi := by linarith [Real.pi_gt_d4]
        have hs2π_lb : 2.5065 < Real.sqrt (2 * Real.pi) := by
          rw [Real.lt_sqrt (by norm_num)]; linarith [show (2.5065 : ℝ) ^ 2 < 6.283 by norm_num]
        have h1_div : 1 / Real.sqrt (2 * Real.pi) < 0.4 := by
          rw [div_lt_iff₀ (Real.sqrt_pos.mpr (by positivity))]; linarith
        have hA1_eq : A₁ = 38.139 := by dsimp [A₁]; norm_num
        have hlhs_lt : A₁ * κ / 1 ^ 3 + 1 / Real.sqrt (2 * Real.pi) < 0.6 := by
          rw [hA1_eq, one_pow, div_one]; linarith
        have hrhs_ge : (0.6 : ℝ) ≤ 4.12 * κ ^ (1 / 4 : ℝ) := by
          have hpow : (0.6 : ℝ) ^ 4 ≤ (4.12 * κ ^ (1 / 4 : ℝ)) ^ 4 := by
            rw [mul_pow, ← Real.rpow_natCast (κ ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hκ_pos.le]
            norm_num; nlinarith
          exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hpow
        linarith
  -- Part 3: Third pseudo-moment Kolmogorov (2.00) and Wasserstein (2.03)
  · intro hInt3 hIntΛ
    set L := rotarLambdaRand μ S.X S.σSq (S.ν n)
    have hL_nn : 0 ≤ L := integral_nonneg fun ω => by
      have hBm2_pos : 0 < varianceSum S.σSq (S.ν n ω) :=
        Finset.sum_pos (fun j hj => S.X_var_pos j (Finset.mem_Icc.mp hj).1)
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, S.ν_pos n ω⟩⟩
      have hBm_pos : 0 < stdSum S.σSq (S.ν n ω) := Real.sqrt_pos.mpr hBm2_pos
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
        integral_nonneg fun u => mul_nonneg (sq_nonneg u) (abs_nonneg _))
    constructor
    -- 3a: Kolmogorov ≤ 2.00 * L^{1/4}
    · have hkolm_L : ∀ {h : ℝ}, 0 < h →
          kolmogorovDist μ W Xstar ≤ 26.25 * L / h ^ 3 + h / Real.sqrt (2 * Real.pi) := by
        intro h hh
        obtain ⟨hfh_cb3, _, _, hs3⟩ := psi7_scaled_isCB3_and_norms hh
        have hsm := trotter_kolmogorov_smoothing_core μ Xstar hXstar W hWm hh
        have hdT := hT1.2.2 hInt3 hIntΛ (fun y => psi7Cutoff (y / h)) hfh_cb3
        rw [hs3] at hdT
        linarith [show (1 / 2 : ℝ) * (105 / 2 / h ^ 3) * L = 26.25 * L / h ^ 3 by ring]
      rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
      · rw [← hL0, Real.zero_rpow (by norm_num), mul_zero]
        by_contra hgt; push Not at hgt
        set h := (kolmogorovDist μ W Xstar / 2) * Real.sqrt (2 * Real.pi)
        have hh_pos : 0 < h := by positivity
        have hle := hkolm_L hh_pos
        rw [← hL0, mul_zero, zero_div, zero_add] at hle
        have heq : h / Real.sqrt (2 * Real.pi) = kolmogorovDist μ W Xstar / 2 := by
          dsimp [h]; field_simp [(Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne']
        linarith
      · set h := (3 * (26.25 : ℝ) * Real.sqrt (2 * Real.pi) * L) ^ (1 / 4 : ℝ)
        have hh_pos : 0 < h := Real.rpow_pos_of_pos (by positivity) _
        exact (hkolm_L hh_pos).trans (kolm_lambda_rate_const hL_pos)
    -- 3b: Wasserstein ≤ 2.03 * L^{1/3} (using truncation g_M + DCT)
    · exact wasserstein1_lambda_rate_proof μ S Xstar hXstar n hn hInt3 hIntΛ

/-- Unconditional `1`-Wasserstein rate in terms of `κ_ν^rand` (no finite third-moment assumption):
`W_1(W, X*) ≤ 2.79 * (κ_ν^rand)^{1/3}` globally, and `≤ 2.03 * (κ_ν^rand)^{1/3}` whenever
`κ_ν^rand ≤ 0.059`. -/
theorem wasserstein1_kappa_rate_proof {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : RotarSetup Ω μ) (Xstar : Ω → ℝ)
    (hXstar : ProbabilityTheory.HasLaw Xstar (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)) μ)
    (n : ℕ) (hn : 1 ≤ n) :
    let W := normalizedRandomSum S.X S.σSq (S.ν n)
    (wasserstein1Dist μ W Xstar ≤
      2.79 * (rotarKappaRand μ S.X S.σSq (S.ν n)) ^ (1 / 3 : ℝ)) ∧
    (rotarKappaRand μ S.X S.σSq (S.ν n) ≤ 0.059 →
      wasserstein1Dist μ W Xstar ≤
        2.03 * (rotarKappaRand μ S.X S.σSq (S.ν n)) ^ (1 / 3 : ℝ)) := by
  intro W
  set κ := rotarKappaRand μ S.X S.σSq (S.ν n)
  have hT1_all := random_rotar_trotter_rate_quant μ S Xstar hXstar n hn
  have hT1 := hT1_all.2.1
  have hκ_nn : 0 ≤ κ := integral_nonneg fun ω => by
    unfold rotarKappa
    have hBm2_pos : 0 < varianceSum S.σSq (S.ν n ω) :=
      Finset.sum_pos (fun j hj => S.X_var_pos j (Finset.mem_Icc.mp hj).1)
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, S.ν_pos n ω⟩⟩
    have hBm_pos : 0 < stdSum S.σSq (S.ν n ω) := Real.sqrt_pos.mpr hBm2_pos
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
      integral_nonneg fun u => mul_nonneg (mul_nonneg (abs_nonneg u)
        (le_min (by positivity) zero_le_one)) (abs_nonneg _))
  have hWm : Measurable W :=
    measurable_nat_indexed (S.ν_measurable n)
      (F := fun m ω => partialSum S.X m ω / stdSum S.σSq m) fun m =>
        (Finset.measurable_sum (Finset.Icc 1 m) fun j _ => S.X_measurable j).div_const (stdSum S.σSq m)
  have hW_mem2 : MemLp W 2 μ :=
    (memLp_two_iff_integrable_sq hWm.aestronglyMeasurable).mpr (normalizedRandomSum_second_moment μ S n).1
  have hW_sq : ∫ ω, (W ω) ^ 2 ∂μ = 1 := (normalizedRandomSum_second_moment μ S n).2
  have hW_int : Integrable W μ := hW_mem2.integrable one_le_two
  have hXs_int : Integrable Xstar μ := by
    have h1 : Integrable (id : ℝ → ℝ) (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)) :=
      (ProbabilityTheory.memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable one_le_two
    rw [← hXstar.map_eq] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable hXstar.aemeasurable).mp h1
  have hXs_abs : ∫ ω, |Xstar ω| ∂μ = Real.sqrt (2 / Real.pi) := by
    have hcont : Continuous (fun z : ℝ => |z|) := continuous_abs
    rw [← integral_map hXstar.aemeasurable hcont.aestronglyMeasurable, hXstar.map_eq,
      ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (ProbabilityTheory.measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => ProbabilityTheory.gaussianPDF_lt_top)]
    have heq : (fun z : ℝ => (ProbabilityTheory.gaussianPDF 0 1 z).toReal • |z|) =
        (fun z : ℝ => |z| * normalPdf z) := by
      ext z; rw [ProbabilityTheory.toReal_gaussianPDF, ← normalPdf_eq_gaussianPDFReal, smul_eq_mul, mul_comm]
    rw [heq]; exact integral_abs_mul_normalPdf
  have hclamp_lip : ∀ (M : ℕ) (u v : ℝ),
      |max (-(M : ℝ)) (min (M : ℝ) u) - max (-(M : ℝ)) (min (M : ℝ) v)| ≤ |u - v| := by
    intro M u v
    have hmin : |min (M : ℝ) u - min (M : ℝ) v| ≤ |u - v| := by
      rcases le_total (M : ℝ) u with hu | hu <;> rcases le_total (M : ℝ) v with hv | hv
      · rw [min_eq_left hu, min_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
      · rw [min_eq_left hu, min_eq_right hv, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right hu, min_eq_left hv, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [min_eq_right hu, min_eq_right hv]
    have hmax : ∀ a b : ℝ, |max (-(M : ℝ)) a - max (-(M : ℝ)) b| ≤ |a - b| := by
      intro a b
      rcases le_total (-(M : ℝ)) a with ha | ha <;> rcases le_total (-(M : ℝ)) b with hb | hb
      · rw [max_eq_right ha, max_eq_right hb]
      · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
      · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
    exact (hmax _ _).trans hmin
  have hW1_h : ∀ {h : ℝ}, 0 < h →
      wasserstein1Dist μ W Xstar ≤
        max (2 + Real.sqrt (2 / Real.pi) / h)
          (2 * Real.exp (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * h ^ 2)) * κ +
          2 * h * Real.sqrt (2 / Real.pi) := by
    intro h hh
    have hsm := wasserstein1_smoothing_bound μ Xstar hXstar W hW_int hh
    refine hsm.trans (add_le_add_left ?_ _)
    have hne : {r : ℝ | ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
        r = |(∫ ω, (∫ ω', g (W ω + h * Xstar ω') ∂μ) ∂μ) -
             (∫ ω, (∫ ω', g (Xstar ω + h * Xstar ω') ∂μ) ∂μ)|}.Nonempty :=
      ⟨0, fun _ => 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩
    refine csSup_le hne ?_
    rintro r ⟨g, hg, rfl⟩
    have hg_lip : ∀ x y : ℝ, |g x - g y| ≤ |x - y| := fun x y => by
      simpa [Real.dist_eq, NNReal.coe_one, one_mul] using hg.dist_le_mul x y
    let gM : ℕ → ℝ → ℝ := fun M x => max (-(M : ℝ)) (min (M : ℝ) (g x))
    have hgM_lip : ∀ M : ℕ, LipschitzWith 1 (gM M) := fun M =>
      LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
        simpa [Real.dist_eq, NNReal.coe_one, one_mul] using
          (hclamp_lip M (g x) (g y)).trans (hg_lip x y)
    have hgM_bd : ∀ (M : ℕ) (u : ℝ), |gM M u| ≤ (M : ℝ) := fun M u => by
      rw [abs_le]; dsimp [gM]
      exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩
    have hgM_le_g : ∀ (M : ℕ) (u : ℝ), |gM M u| ≤ |g u| := fun M u => by
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      dsimp [gM]
      rw [abs_le]; constructor
      · exact le_max_of_le_right (le_min (by linarith [abs_nonneg (g u)]) (neg_abs_le (g u)))
      · exact max_le (by linarith [abs_nonneg (g u)]) ((min_le_right _ _).trans (le_abs_self (g u)))
    let ghM : ℕ → ℝ → ℝ := fun M y => ∫ ω', gM M (y + h * Xstar ω') ∂μ
    let gh : ℝ → ℝ := fun y => ∫ ω', g (y + h * Xstar ω') ∂μ
    have hbound_M : ∀ M : ℕ, |(∫ ω, ghM M (W ω) ∂μ) - (∫ ω, ghM M (Xstar ω) ∂μ)| ≤
        max (2 + Real.sqrt (2 / Real.pi) / h)
          (2 * Real.exp (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * h ^ 2)) * κ := by
      intro M
      have heq_conv : ghM M = fun y => ∫ z : ℝ, gM M (y + h * z) * normalPdf z := by
        ext y; dsimp [ghM]
        have hcont : Continuous (fun z : ℝ => gM M (y + h * z)) :=
          (hgM_lip M).continuous.comp (continuous_const.add (continuous_const.mul continuous_id))
        rw [← integral_map hXstar.aemeasurable hcont.aestronglyMeasurable, hXstar.map_eq,
          ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
          integral_withDensity_eq_integral_toReal_smul (ProbabilityTheory.measurable_gaussianPDF 0 1)
            (ae_of_all _ fun _ => ProbabilityTheory.gaussianPDF_lt_top)]
        congr 1; ext z
        rw [ProbabilityTheory.toReal_gaussianPDF, ← normalPdf_eq_gaussianPDFReal, smul_eq_mul, mul_comm]
      have hcb3 : IsCBr 3 (ghM M) := by
        rw [heq_conv]
        exact gaussConv_bounded_lip1_isCB3 (hgM_lip M) (Nat.cast_nonneg M) (hgM_bd M) hh
      have hbounds := gaussConv_lip1_bounds μ Xstar hXstar (gM M) (hgM_lip M) hh
      have hd1 := hbounds.2.1
      have hd2 := hbounds.2.2.1
      have hd3 := hbounds.2.2.2
      have hdT := hT1 (ghM M) hcb3
      have hBdd_dT : BddAbove (range fun t : ℝ => |trotterOp μ W (ghM M) t - trotterOp μ Xstar (ghM M) t|) := by
        obtain ⟨C0, hC0⟩ := (hcb3.2 0 (by norm_num)).2
        have hC0_nn : 0 ≤ C0 := le_trans (abs_nonneg _) (hC0 0)
        refine ⟨2 * C0, ?_⟩
        rintro _ ⟨t, rfl⟩
        calc |trotterOp μ W (ghM M) t - trotterOp μ Xstar (ghM M) t|
            ≤ |trotterOp μ W (ghM M) t| + |trotterOp μ Xstar (ghM M) t| := abs_sub _ _
          _ ≤ C0 + C0 := add_le_add
              (trotterOp_abs_le μ W hC0_nn (by simpa [iteratedDeriv_zero] using hC0) t)
              (trotterOp_abs_le μ Xstar hC0_nn (by simpa [iteratedDeriv_zero] using hC0) t)
          _ = 2 * C0 := by ring
      have h0 : |(∫ ω, ghM M (W ω) ∂μ) - (∫ ω, ghM M (Xstar ω) ∂μ)| ≤
          max (2 * supNorm (iteratedDeriv 1 (ghM M)) + supNorm (iteratedDeriv 2 (ghM M)))
            ((1 / 2 : ℝ) * supNorm (iteratedDeriv 3 (ghM M))) * κ := by
        simpa [trotterOp, zero_add] using (le_ciSup hBdd_dT 0).trans hdT
      refine h0.trans (mul_le_mul_of_nonneg_right ?_ hκ_nn)
      refine max_le_max (by linarith) ?_
      have hstep := mul_le_mul_of_nonneg_left hd3 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith [show (1 / 2 : ℝ) * (4 * Real.exp (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * h ^ 2)) =
        2 * Real.exp (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * h ^ 2) by ring]
    have hghM_pt : ∀ y : ℝ, Tendsto (fun M => ghM M y) atTop (𝓝 (gh y)) := by
      intro y
      refine tendsto_integral_of_dominated_convergence
        (bound := fun ω' => |g 0| + |y| + h * |Xstar ω'|) ?_ ?_ ?_ ?_
      · exact fun M => ((hgM_lip M).continuous.measurable.comp_aemeasurable
          (aemeasurable_const.add (hXstar.aemeasurable.const_mul h))).aestronglyMeasurable
      · exact (integrable_const (|g 0| + |y|)).add (hXs_int.abs.const_mul h)
      · intro M
        refine ae_of_all _ fun ω' => ?_
        rw [Real.norm_eq_abs]
        have h1 := hgM_le_g M (y + h * Xstar ω')
        have h2 := hg_lip (y + h * Xstar ω') 0; rw [sub_zero] at h2
        have h3 : |g (y + h * Xstar ω')| - |g 0| ≤ |g (y + h * Xstar ω') - g 0| := abs_sub_abs_le_abs_sub _ _
        have h4 : |y + h * Xstar ω'| ≤ |y| + h * |Xstar ω'| := by
          calc |y + h * Xstar ω'| ≤ |y| + |h * Xstar ω'| := abs_add_le _ _
            _ = |y| + h * |Xstar ω'| := by rw [abs_mul, abs_of_pos hh]
        linarith
      · refine ae_of_all _ fun ω' => ?_
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |g (y + h * Xstar ω')|) fun M hM => ?_
        have hle : |g (y + h * Xstar ω')| ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM)
        dsimp [gM]
        rw [min_eq_right ((le_abs_self _).trans hle), max_eq_right (by linarith [neg_le_abs (g (y + h * Xstar ω'))])]
    have hghM_dom : ∀ (M : ℕ) (y : ℝ), |ghM M y| ≤ |g 0| + |y| + h * Real.sqrt (2 / Real.pi) := by
      intro M y
      have hdom_int : Integrable (fun ω' => |g 0| + |y| + h * |Xstar ω'|) μ :=
        (integrable_const (|g 0| + |y|)).add (hXs_int.abs.const_mul h)
      calc |ghM M y| ≤ ∫ ω', |gM M (y + h * Xstar ω')| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ ω', (|g 0| + |y| + h * |Xstar ω'|) ∂μ := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hdom_int
              (ae_of_all _ fun ω' => ?_)
            have h1 := hgM_le_g M (y + h * Xstar ω')
            have h2 := hg_lip (y + h * Xstar ω') 0; rw [sub_zero] at h2
            have h3 : |g (y + h * Xstar ω')| - |g 0| ≤ |g (y + h * Xstar ω') - g 0| := abs_sub_abs_le_abs_sub _ _
            have h4 : |y + h * Xstar ω'| ≤ |y| + h * |Xstar ω'| := by
              calc |y + h * Xstar ω'| ≤ |y| + |h * Xstar ω'| := abs_add_le _ _
                _ = |y| + h * |Xstar ω'| := by rw [abs_mul, abs_of_pos hh]
            linarith
        _ = |g 0| + |y| + h * Real.sqrt (2 / Real.pi) := by
            have hadd := integral_add (integrable_const (|g 0| + |y|)) (hXs_int.abs.const_mul h)
            rw [hadd, integral_const, integral_const_mul, hXs_abs]
            simp [Measure.real_def]
    have h_outer : ∀ (Z : Ω → ℝ), Integrable Z μ →
        Tendsto (fun M => ∫ ω, ghM M (Z ω) ∂μ) atTop (𝓝 (∫ ω, gh (Z ω) ∂μ)) := by
      intro Z hZ
      refine tendsto_integral_of_dominated_convergence
        (bound := fun ω => |g 0| + |Z ω| + h * Real.sqrt (2 / Real.pi)) ?_ ?_ ?_ ?_
      · intro M
        have hcont : Continuous (ghM M) := (gaussConv_lip1_bounds μ Xstar hXstar (gM M) (hgM_lip M) hh).1.continuous
        exact (hcont.measurable.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
      · exact ((integrable_const |g 0|).add hZ.abs).add (integrable_const _)
      · exact fun M => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hghM_dom M (Z ω)
      · exact ae_of_all _ fun ω => hghM_pt (Z ω)
    have htend : Tendsto (fun M => |(∫ ω, ghM M (W ω) ∂μ) - (∫ ω, ghM M (Xstar ω) ∂μ)|) atTop
        (𝓝 |(∫ ω, gh (W ω) ∂μ) - (∫ ω, gh (Xstar ω) ∂μ)|) :=
      ((h_outer W hW_int).sub (h_outer Xstar hXs_int)).abs
    exact le_of_tendsto htend (Eventually.of_forall hbound_M)
  -- Elementary numeric bounds from Real.pi and Real.exp
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hsqrt2pi_lt : Real.sqrt (2 * Real.pi) < 2.5067 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  have hsqrt2pi_gt : (2.5065 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hsqrt2divpi_lt : Real.sqrt (2 / Real.pi) < 0.7979 := by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]; nlinarith
  have hexp_half_gt : (0.6065 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
    have hsq : (0.6065 : ℝ) ^ 2 < (Real.exp (-(1 / 2 : ℝ))) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
      exact lt_trans (by norm_num) Real.exp_neg_one_gt_d9
    nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]
  have hexp_half_lt : Real.exp (-(1 / 2 : ℝ)) < 0.6066 := by
    have hsq : (Real.exp (-(1 / 2 : ℝ))) ^ 2 < (0.6066 : ℝ) ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
      exact lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
    nlinarith [Real.exp_pos (-(1 / 2 : ℝ))]
  have hexp_sixth_lt : Real.exp (-(1 / 6 : ℝ)) < 0.8465 := by
    have h6 : (Real.exp (-(1 / 6 : ℝ))) ^ 6 < (0.8465 : ℝ) ^ 6 := by
      rw [← Real.exp_nat_mul]; norm_num
      exact lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
    by_contra hge; push Not at hge
    have h6' : (0.8465 : ℝ) ^ 6 ≤ (Real.exp (-(1 / 6 : ℝ))) ^ 6 := pow_le_pow_left₀ (by norm_num) hge 6
    linarith
  -- Tight regime helper: κ ≤ 0.059 ⇒ W₁ ≤ 2.03 * κ^{1/3}
  have htight : κ ≤ 0.059 → wasserstein1Dist μ W Xstar ≤ 2.03 * κ ^ (1 / 3 : ℝ) := by
    intro hκ_le
    rcases eq_or_lt_of_le hκ_nn with hκ0 | hκ_pos
    · rw [← hκ0, Real.zero_rpow (by norm_num), mul_zero]
      by_contra hgt; push Not at hgt
      set h := wasserstein1Dist μ W Xstar / (4 * Real.sqrt (2 / Real.pi))
      have hh_pos : 0 < h := by positivity
      have hle := hW1_h hh_pos
      rw [← hκ0, mul_zero, zero_add] at hle
      have heq : 2 * h * Real.sqrt (2 / Real.pi) = wasserstein1Dist μ W Xstar / 2 := by
        dsimp [h]; field_simp [(Real.sqrt_pos.mpr (div_pos two_pos Real.pi_pos)).ne']; ring
      linarith
    · set h := Real.exp (-(1 / 6 : ℝ)) * κ ^ (1 / 3 : ℝ)
      have hh_pos : 0 < h := by dsimp [h]; positivity
      have hκ_cbrt_le : κ ^ (1 / 3 : ℝ) ≤ 0.3893 := by
        have h3 : (κ ^ (1 / 3 : ℝ)) ^ 3 ≤ (0.3893 : ℝ) ^ 3 := by
          have hpow : (κ ^ (1 / 3 : ℝ)) ^ 3 = κ := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hκ_pos.le]; norm_num
          rw [hpow]; linarith
        by_contra hgt; push Not at hgt
        have h3' : (0.3893 : ℝ) ^ 3 < (κ ^ (1 / 3 : ℝ)) ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
        linarith
      have hh_lt : h < 0.33 := by
        dsimp [h]
        have h1 : Real.exp (-(1 / 6 : ℝ)) * κ ^ (1 / 3 : ℝ) < 0.8465 * 0.3893 := by
          nlinarith [Real.exp_pos (-(1 / 6 : ℝ)), Real.rpow_pos_of_pos hκ_pos (1 / 3 : ℝ)]
        linarith
      have hmax_eq : max (2 + Real.sqrt (2 / Real.pi) / h)
          (2 * Real.exp (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * h ^ 2)) =
          2 * Real.exp (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * h ^ 2) := by
        refine max_eq_right ?_
        have hden : 0 < Real.sqrt (2 * Real.pi) * h ^ 2 := by positivity
        rw [le_div_iff₀ hden]
        have hmul : (2 + Real.sqrt (2 / Real.pi) / h) * (Real.sqrt (2 * Real.pi) * h ^ 2) =
            Real.sqrt (2 * Real.pi) * (2 * h ^ 2 + Real.sqrt (2 / Real.pi) * h) := by
          field_simp [hh_pos.ne']
        rw [hmul]
        have hinner : 2 * h ^ 2 + Real.sqrt (2 / Real.pi) * h < 0.4812 := by
          nlinarith [Real.sqrt_nonneg (2 / Real.pi)]
        nlinarith [Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)]
      have hle := hW1_h hh_pos
      rw [hmax_eq] at hle
      exact hle.trans (wasserstein_lambda_rate_const hκ_pos)
  refine ⟨?_, htight⟩
  by_cases h1 : κ ≤ 0.059
  · exact (htight h1).trans (mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hκ_nn _))
  · push Not at h1
    have hκ_pos : 0 < κ := lt_trans (by norm_num) h1
    by_cases h2 : κ ≤ 0.27
    · have hle := hW1_h (h := (1 / 2 : ℝ)) (by norm_num)
      have hmax_le : max (2 + Real.sqrt (2 / Real.pi) / (1 / 2 : ℝ))
          (2 * Real.exp (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * (1 / 2 : ℝ) ^ 2)) ≤ 3.5958 := by
        refine max_le (by linarith) ?_
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hlin : wasserstein1Dist μ W Xstar ≤ 3.5958 * κ + 0.7979 := by
        have hstep1 : max (2 + Real.sqrt (2 / Real.pi) / (1 / 2 : ℝ))
            (2 * Real.exp (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * (1 / 2 : ℝ) ^ 2)) * κ ≤
            3.5958 * κ := mul_le_mul_of_nonneg_right hmax_le hκ_pos.le
        linarith
      set t := κ ^ (1 / 3 : ℝ)
      have ht_pos : 0 < t := Real.rpow_pos_of_pos hκ_pos (1 / 3 : ℝ)
      have ht_cube : t ^ 3 = κ := by
        dsimp [t]; rw [← Real.rpow_natCast, ← Real.rpow_mul hκ_pos.le]; norm_num
      have ht_ge : (0.389 : ℝ) ≤ t := by
        by_contra hlt; push Not at hlt
        have : t ^ 3 < (0.389 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt ht_pos.le (by norm_num)
        linarith
      have ht_le : t ≤ 0.647 := by
        by_contra hgt; push Not at hgt
        have : (0.647 : ℝ) ^ 3 < t ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
        linarith
      have hcubic : (t - 0.389) * (t - 0.647) * (t + 1.036) ≤ 0 := by
        have h1' : 0 ≤ (t - 0.389) * (0.647 - t) := mul_nonneg (by linarith) (by linarith)
        nlinarith
      nlinarith
    · push Not at h2
      have htriv : wasserstein1Dist μ W Xstar ≤ 1 + Real.sqrt (2 / Real.pi) := by
        have hW_abs : ∫ ω, |W ω| ∂μ ≤ 1 := by
          have hdom : Integrable (fun ω => (1 + (W ω) ^ 2) / 2) μ :=
            ((integrable_const (1 : ℝ)).add (hW_mem2.integrable_sq)).div_const 2
          have h1' : ∫ ω, |W ω| ∂μ ≤ ∫ ω, (1 + (W ω) ^ 2) / 2 ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hdom
              (ae_of_all _ fun ω => by nlinarith [sq_nonneg (|W ω| - 1), sq_abs (W ω)])
          have h2' : ∫ ω, (1 + (W ω) ^ 2) / 2 ∂μ = 1 := by
            rw [integral_div, integral_add (integrable_const (1 : ℝ)) (hW_mem2.integrable_sq),
              integral_const, hW_sq]
            simp [Measure.real_def]
          linarith
        unfold wasserstein1Dist
        have hne : {r : ℝ | ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
            r = |(∫ ω, g (W ω) ∂μ) - (∫ ω, g (Xstar ω) ∂μ)|}.Nonempty :=
          ⟨0, fun _ => 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩
        refine csSup_le hne ?_
        rintro r ⟨g, hg, rfl⟩
        have hg_lip : ∀ x y : ℝ, |g x - g y| ≤ |x - y| := fun x y => by
          simpa [Real.dist_eq, NNReal.coe_one, one_mul] using hg.dist_le_mul x y
        have h_int_g : ∀ (Z : Ω → ℝ), Integrable Z μ → Integrable (fun ω => g (Z ω)) μ := by
          intro Z hZ
          refine ((integrable_const |g 0|).add hZ.abs).mono'
            ((hg.continuous.measurable.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable)
            (ae_of_all _ fun ω => ?_)
          rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
          have hlip0 := hg_lip (Z ω) 0; rw [sub_zero] at hlip0
          have htri := abs_sub_abs_le_abs_sub (g (Z ω)) (g 0)
          linarith
        have hshift : (∫ ω, g (W ω) ∂μ) - (∫ ω, g (Xstar ω) ∂μ) =
            (∫ ω, (g (W ω) - g 0) ∂μ) - (∫ ω, (g (Xstar ω) - g 0) ∂μ) := by
          rw [integral_sub (h_int_g W hW_int) (integrable_const (g 0)),
            integral_sub (h_int_g Xstar hXs_int) (integrable_const (g 0)),
            integral_const]
          ring
        rw [hshift]
        have hA : |∫ ω, (g (W ω) - g 0) ∂μ| ≤ ∫ ω, |W ω| ∂μ :=
          (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            hW_int.abs (ae_of_all _ fun ω => by simpa [sub_zero] using hg_lip (W ω) 0))
        have hB : |∫ ω, (g (Xstar ω) - g 0) ∂μ| ≤ ∫ ω, |Xstar ω| ∂μ :=
          (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            hXs_int.abs (ae_of_all _ fun ω => by simpa [sub_zero] using hg_lip (Xstar ω) 0))
        calc |(∫ ω, (g (W ω) - g 0) ∂μ) - (∫ ω, (g (Xstar ω) - g 0) ∂μ)|
            ≤ |∫ ω, (g (W ω) - g 0) ∂μ| + |∫ ω, (g (Xstar ω) - g 0) ∂μ| := abs_sub _ _
          _ ≤ (∫ ω, |W ω| ∂μ) + (∫ ω, |Xstar ω| ∂μ) := add_le_add hA hB
          _ ≤ 1 + Real.sqrt (2 / Real.pi) := by rw [hXs_abs]; linarith
      have ht_gt : (0.6463 : ℝ) < κ ^ (1 / 3 : ℝ) := by
        by_contra hle; push Not at hle
        have h3 : (κ ^ (1 / 3 : ℝ)) ^ 3 ≤ (0.6463 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Real.rpow_nonneg hκ_pos.le _) hle 3
        have hpow : (κ ^ (1 / 3 : ℝ)) ^ 3 = κ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hκ_pos.le]; norm_num
        linarith
      linarith

end Papers.Y2026RandomRotarTrotter
