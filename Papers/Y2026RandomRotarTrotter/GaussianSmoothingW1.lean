import Papers.Y2026RandomRotarTrotter.CoreLemmas

/-!
# Stage 3A Proofs: Lemma 4 Parts 3 & 4 (Gaussian Smoothing for `W_1` and `C_B^2` Mollification)

Proves:
1. Integrability of `|z|^k * exp(-c * z^2)` for all `c > 0`, `k : ℕ`, and exact Gaussian moments:
   - `∫ z, normalPdf z = 1`
   - `∫ z, |z| * normalPdf z = √(2/π)`
   - `∫ z, |z^2 - 1| * normalPdf z = 4 e^{-1/2} / √(2π)`
2. Differentiation under the integral sign for Gaussian convolution `gh(y) = ∫ g(y + h z) φ(z) dz`
   for any continuous function `g` with at most linear growth `|g x| ≤ A + B |x|`, yielding
   `ContDiff ℝ 3 gh`, explicit formulas for `iteratedDeriv 1, 2, 3 gh`, and `IsCBr 3 gh` when `g`
   is bounded.
3. `1`-Wasserstein Gaussian smoothing inequality and derivative `supNorm` bounds for `g ∈ Lip(1)`
   without Rademacher's theorem.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace Papers.Y2026RandomRotarTrotter

/-! ### 1. Gaussian exponential decay, integrability, and exact moments -/

/-- For any `c > 0` and `k : ℕ`, `|z|^k * exp(-c * z^2)` is integrable on `ℝ`. -/
lemma integrable_abs_pow_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Integrable (fun z : ℝ => |z| ^ k * Real.exp (-c * z ^ 2)) volume := by
  -- Use elementary bound: for all t ≥ 0, t^k * exp(-t) ≤ k! (from exp(t) ≥ t^k / k!)
  have h1 : Integrable (fun z : ℝ => Real.exp (-(c / 2) * z ^ 2)) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq (by linarith : 0 < c / 2)
  have h_pt : ∀ z : ℝ, |z| ^ k * Real.exp (-c * z ^ 2) ≤
      ((k.factorial : ℝ) / (c / 2) ^ k + 1) * Real.exp (-(c / 2) * z ^ 2) := by
    intro z
    have hsplit : Real.exp (-c * z ^ 2) =
        Real.exp (-(c / 2) * z ^ 2) * Real.exp (-(c / 2) * z ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    by_cases hz : |z| ≤ 1
    · have hpow : |z| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg z) hz
      have hexp : Real.exp (-(c / 2) * z ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z])
      have hfac : 0 ≤ (k.factorial : ℝ) / (c / 2) ^ k := by positivity
      have hmul : |z| ^ k * Real.exp (-(c / 2) * z ^ 2) ≤ 1 * 1 :=
        mul_le_mul hpow hexp (Real.exp_pos _).le zero_le_one
      linarith
    · push Not at hz
      have hz2 : |z| ≤ z ^ 2 := by
        have hsq : |z| * 1 ≤ |z| * |z| := mul_le_mul_of_nonneg_left hz.le (abs_nonneg z)
        simpa [sq_abs, sq] using hsq
      have hpow_le : |z| ^ k ≤ (z ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg z) hz2 k
      -- Use t^k / k! ≤ exp(t) for t = (c / 2) * z^2 ≥ 0
      set t : ℝ := (c / 2) * z ^ 2
      have ht_nn : 0 ≤ t := by positivity
      have hexp_ge : t ^ k / (k.factorial : ℝ) ≤ Real.exp t :=
        Real.pow_div_factorial_le_exp t ht_nn k
      have hmul_le : t ^ k * Real.exp (-t) ≤ (k.factorial : ℝ) := by
        rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos t)]
        have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
        rwa [div_le_iff₀ hfac_pos, mul_comm] at hexp_ge
      have h_z2k : (z ^ 2) ^ k * Real.exp (-t) ≤ (k.factorial : ℝ) / (c / 2) ^ k := by
        have hc2_pos : (0 : ℝ) < (c / 2) ^ k := by positivity
        rw [le_div_iff₀ hc2_pos]
        calc (z ^ 2) ^ k * Real.exp (-t) * (c / 2) ^ k
            = ((c / 2) * z ^ 2) ^ k * Real.exp (-t) := by rw [mul_pow]; ring
          _ = t ^ k * Real.exp (-t) := rfl
          _ ≤ (k.factorial : ℝ) := hmul_le
      have h_eq : Real.exp (-(c / 2) * z ^ 2) = Real.exp (-t) := by congr 1; ring
      rw [h_eq]
      calc |z| ^ k * Real.exp (-t)
          ≤ (z ^ 2) ^ k * Real.exp (-t) := mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
        _ ≤ (k.factorial : ℝ) / (c / 2) ^ k := h_z2k
        _ ≤ (k.factorial : ℝ) / (c / 2) ^ k + 1 := by linarith
  refine (h1.const_mul ((k.factorial : ℝ) / (c / 2) ^ k + 1)).mono'
    (((continuous_abs.pow k).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable)
    (ae_of_all _ fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact h_pt z

/-- `∫ z : ℝ, normalPdf z = 1`. -/
lemma integral_normalPdf : ∫ z : ℝ, normalPdf z = 1 := by
  have heq : (fun z : ℝ => normalPdf z) = fun z => ProbabilityTheory.gaussianPDFReal 0 1 z :=
    funext normalPdf_eq_gaussianPDFReal
  rw [heq]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- `∫ z : ℝ, |z| * normalPdf z = √(2 / π)`. -/
lemma integral_abs_mul_normalPdf : ∫ z : ℝ, |z| * normalPdf z = Real.sqrt (2 / Real.pi) := by
  have hint_exp : Integrable (fun z : ℝ => |z| * Real.exp (-z ^ 2 / 2)) volume := by
    simpa [pow_one, neg_div, neg_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      integrable_abs_pow_mul_exp_neg_sq (c := (1 / 2 : ℝ)) (by norm_num) 1
  have h_pos_int : ∫ z in Ioi (0 : ℝ), z * Real.exp (-z ^ 2 / 2) = 1 := by
    let F : ℝ → ℝ := fun z => -Real.exp (-z ^ 2 / 2)
    have hF_deriv : ∀ z ∈ Ici (0 : ℝ), HasDerivAt F (z * Real.exp (-z ^ 2 / 2)) z := by
      intro z _
      have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-z) z := by
        have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z) z := by
          simpa using hasDerivAt_pow 2 z
        convert (hx2.neg.div_const 2) using 1; ring
      convert h1.exp.neg using 1; ring
    have hF_tend : Tendsto F atTop (𝓝 0) := by
      have h1 : Tendsto (fun z : ℝ => Real.exp (-z ^ 2 / 2)) atTop (𝓝 0) := by
        have hlin : Tendsto (fun z : ℝ => -z ^ 2 / 2) atTop atBot := by
          have : Tendsto (fun z : ℝ => z ^ 2) atTop atTop :=
            tendsto_pow_atTop (by norm_num : 2 ≠ 0)
          exact (Filter.tendsto_neg_atTop_atBot.comp this).atBot_div_const (by norm_num : (0 : ℝ) < 2)
        exact Real.tendsto_exp_atBot.comp hlin
      simpa [F] using h1.neg
    have hint_pos : IntegrableOn (fun z : ℝ => z * Real.exp (-z ^ 2 / 2)) (Ioi 0) volume := by
      refine hint_exp.integrableOn.congr_fun (fun z hz => ?_) measurableSet_Ioi
      dsimp only; rw [abs_of_pos (mem_Ioi.mp hz)]
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hint_pos hF_tend
    simpa [F] using hval
  -- Split ∫_ℝ = ∫_{Ioi 0} + ∫_{Iio 0} and use evenness
  have hneg_eq : ∫ z in Iio (0 : ℝ), |z| * Real.exp (-z ^ 2 / 2) =
      ∫ z in Ioi (0 : ℝ), z * Real.exp (-z ^ 2 / 2) := by
    have hneg := Measure.integral_comp_mul_left
      (Set.indicator (Iio (0 : ℝ)) (fun z : ℝ => |z| * Real.exp (-z ^ 2 / 2))) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
    rw [← integral_indicator measurableSet_Iio, ← hneg, ← integral_indicator measurableSet_Ioi]
    congr 1; ext z
    by_cases hz : z ∈ Ioi (0 : ℝ)
    · have hmz : -z ∈ Iio (0 : ℝ) := by simp only [mem_Ioi, mem_Iio] at hz ⊢; linarith
      rw [Set.indicator_of_mem hmz, Set.indicator_of_mem hz, abs_neg, abs_of_pos hz, neg_sq]
    · have hmz : -z ∉ Iio (0 : ℝ) := by simp only [mem_Ioi, mem_Iio] at hz ⊢; linarith
      rw [Set.indicator_of_notMem hmz, Set.indicator_of_notMem hz]
  have hae : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) =ᵐ[volume] univ := by
    have hc : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ = {0} := by ext x; simp [le_antisymm_iff]
    rw [ae_eq_set]
    refine ⟨by rw [Set.sdiff_univ]; simp, ?_⟩
    rw [Set.sdiff_eq, Set.univ_inter, hc]; simp
  have hfull : ∫ z : ℝ, |z| * Real.exp (-z ^ 2 / 2) = 2 := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hae,
      setIntegral_union (by rw [Set.disjoint_left]; intro x h1 h2; simp only [mem_Ioi, mem_Iio] at h1 h2; linarith)
        measurableSet_Iio hint_exp.integrableOn hint_exp.integrableOn]
    have hpos_eq : ∫ z in Ioi (0 : ℝ), |z| * Real.exp (-z ^ 2 / 2) =
        ∫ z in Ioi (0 : ℝ), z * Real.exp (-z ^ 2 / 2) :=
      setIntegral_congr_fun measurableSet_Ioi fun z hz => by rw [abs_of_pos hz]
    rw [hpos_eq, hneg_eq, h_pos_int]; norm_num
  have hdiv : (fun z : ℝ => |z| * normalPdf z) =
      fun z => (|z| * Real.exp (-z ^ 2 / 2)) / Real.sqrt (2 * Real.pi) := by
    ext z; simp only [normalPdf]; ring
  rw [hdiv, integral_div, hfull]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [show (2 : ℝ) / Real.sqrt (2 * Real.pi) = Real.sqrt (2 / Real.pi) by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hpine : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    field_simp [h2ne, hpine]; linarith]

/-- `∫ z : ℝ, |z^2 - 1| * normalPdf z = 4 * exp(-1/2) / √(2π)`. -/
lemma integral_abs_sq_sub_one_mul_normalPdf :
    ∫ z : ℝ, |z ^ 2 - 1| * normalPdf z = 4 * Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi) := by
  have hint0 : Integrable (fun z : ℝ => Real.exp (-z ^ 2 / 2)) volume := by
    simpa [pow_zero, one_mul, neg_div, neg_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      integrable_abs_pow_mul_exp_neg_sq (c := (1 / 2 : ℝ)) (by norm_num) 0
  have hint2 : Integrable (fun z : ℝ => z ^ 2 * Real.exp (-z ^ 2 / 2)) volume := by
    simpa [sq_abs, neg_div, neg_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      integrable_abs_pow_mul_exp_neg_sq (c := (1 / 2 : ℝ)) (by norm_num) 2
  have hint_exp : Integrable (fun z : ℝ => |z ^ 2 - 1| * Real.exp (-z ^ 2 / 2)) volume := by
    refine (hint2.add hint0).mono'
      (((continuous_abs.comp ((continuous_pow 2).sub continuous_const)).mul
        (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2))).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : |z ^ 2 - 1| ≤ z ^ 2 + 1 := by
      calc |z ^ 2 - 1| ≤ |z ^ 2| + |1| := abs_sub _ _
        _ = z ^ 2 + 1 := by rw [abs_of_nonneg (sq_nonneg z), abs_one]
    have := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-z ^ 2 / 2)).le
    dsimp only [Pi.add_apply]; linarith
  -- Antiderivative G(z) = z * exp(-z^2 / 2) has G'(z) = (1 - z^2) * exp(-z^2 / 2)
  let G : ℝ → ℝ := fun z => z * Real.exp (-z ^ 2 / 2)
  have hG_deriv : ∀ z : ℝ, HasDerivAt G ((1 - z ^ 2) * Real.exp (-z ^ 2 / 2)) z := by
    intro z
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-z) z := by
      have hx2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
      exact (hx2.neg.div_const (2 : ℝ)).congr_deriv (by ring)
    exact ((hasDerivAt_id' z).mul h1.exp).congr_deriv (by ring)
  -- ∫_0^1 (1 - z^2) exp(-z^2 / 2) dz = exp(-1/2)
  have hI01 : ∫ z in Ioc (0 : ℝ) 1, |z ^ 2 - 1| * Real.exp (-z ^ 2 / 2) = Real.exp (-(1 / 2 : ℝ)) := by
    have hcongr : ∫ z in Ioc (0 : ℝ) 1, |z ^ 2 - 1| * Real.exp (-z ^ 2 / 2) =
        ∫ z in (0 : ℝ)..1, (1 - z ^ 2) * Real.exp (-z ^ 2 / 2) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
      have hz2 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
      rw [abs_of_nonpos (by linarith : z ^ 2 - 1 ≤ 0)]; ring
    rw [hcongr]
    have hcont : Continuous (fun z : ℝ => (1 - z ^ 2) * Real.exp (-z ^ 2 / 2)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hG_deriv z) (hcont.intervalIntegrable 0 1)]
    simp [G, neg_div]
  -- ∫_1^∞ (z^2 - 1) exp(-z^2 / 2) dz = exp(-1/2)
  have hI1inf : ∫ z in Ioi (1 : ℝ), |z ^ 2 - 1| * Real.exp (-z ^ 2 / 2) = Real.exp (-(1 / 2 : ℝ)) := by
    have hcongr : ∫ z in Ioi (1 : ℝ), |z ^ 2 - 1| * Real.exp (-z ^ 2 / 2) =
        ∫ z in Ioi (1 : ℝ), (z ^ 2 - 1) * Real.exp (-z ^ 2 / 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
      have hz1 : 1 < z := hz
      rw [abs_of_nonneg (by nlinarith : 0 ≤ z ^ 2 - 1)]
    rw [hcongr]
    have hG_tend : Tendsto (fun z => -G z) atTop (𝓝 0) := by
      have h1 : Tendsto (fun z : ℝ => z * Real.exp (-z ^ 2 / 2)) atTop (𝓝 0) := by
        have hpow := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
        have h_ev : ∀ᶠ z : ℝ in atTop, 0 ≤ z * Real.exp (-z ^ 2 / 2) ∧
            z * Real.exp (-z ^ 2 / 2) ≤ z ^ 1 * Real.exp (-z) := by
          filter_upwards [eventually_ge_atTop (2 : ℝ)] with z hz
          refine ⟨by positivity, ?_⟩
          rw [pow_one]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (by linarith)
        exact squeeze_zero' (h_ev.mono fun _ h => h.1) (h_ev.mono fun _ h => h.2) hpow
      simpa [G] using h1.neg
    have hderiv_neg : ∀ z ∈ Ici (1 : ℝ), HasDerivAt (fun x => -G x) ((z ^ 2 - 1) * Real.exp (-z ^ 2 / 2)) z := by
      intro z _; convert (hG_deriv z).neg using 1; ring
    have hint1 : IntegrableOn (fun z : ℝ => (z ^ 2 - 1) * Real.exp (-z ^ 2 / 2)) (Ioi 1) volume := by
      refine (hint2.sub hint0).integrableOn.congr_fun (fun z _ => by dsimp only [Pi.sub_apply]; ring) measurableSet_Ioi
    have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv_neg hint1 hG_tend
    simpa [G, neg_div] using hval
  -- Combine Ioi 0 = Ioc 0 1 ∪ Ioi 1
  have hpos_val : ∫ z in Ioi (0 : ℝ), |z ^ 2 - 1| * Real.exp (-z ^ 2 / 2) = 2 * Real.exp (-(1 / 2 : ℝ)) := by
    have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi (1 : ℝ)) := by
      rw [Set.disjoint_left]; intro z h1 h2; simp only [mem_Ioc, mem_Ioi] at h1 h2; linarith
    rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint_exp.integrableOn hint_exp.integrableOn,
      hI01, hI1inf]; ring
  -- Symmetry for Iio 0
  have hneg_val : ∫ z in Iio (0 : ℝ), |z ^ 2 - 1| * Real.exp (-z ^ 2 / 2) =
      ∫ z in Ioi (0 : ℝ), |z ^ 2 - 1| * Real.exp (-z ^ 2 / 2) := by
    have hneg := Measure.integral_comp_mul_left
      (Set.indicator (Iio (0 : ℝ)) (fun z : ℝ => |z ^ 2 - 1| * Real.exp (-z ^ 2 / 2))) (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
    rw [← integral_indicator measurableSet_Iio, ← hneg, ← integral_indicator measurableSet_Ioi]
    congr 1; ext z
    by_cases hz : z ∈ Ioi (0 : ℝ)
    · have hmz : -z ∈ Iio (0 : ℝ) := by simp only [mem_Ioi, mem_Iio] at hz ⊢; linarith
      rw [Set.indicator_of_mem hmz, Set.indicator_of_mem hz, neg_sq]
    · have hmz : -z ∉ Iio (0 : ℝ) := by simp only [mem_Ioi, mem_Iio] at hz ⊢; linarith
      rw [Set.indicator_of_notMem hmz, Set.indicator_of_notMem hz]
  have hae : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ)) =ᵐ[volume] univ := by
    have hc : (Ioi (0 : ℝ) ∪ Iio (0 : ℝ))ᶜ = {0} := by ext x; simp [le_antisymm_iff]
    rw [ae_eq_set]
    refine ⟨by rw [Set.sdiff_univ]; simp, ?_⟩
    rw [Set.sdiff_eq, Set.univ_inter, hc]; simp
  have hfull : ∫ z : ℝ, |z ^ 2 - 1| * Real.exp (-z ^ 2 / 2) = 4 * Real.exp (-(1 / 2 : ℝ)) := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hae,
      setIntegral_union (by rw [Set.disjoint_left]; intro x h1 h2; simp only [mem_Ioi, mem_Iio] at h1 h2; linarith)
        measurableSet_Iio hint_exp.integrableOn hint_exp.integrableOn,
      hneg_val, hpos_val]; ring
  have hdiv : (fun z : ℝ => |z ^ 2 - 1| * normalPdf z) =
      fun z => (|z ^ 2 - 1| * Real.exp (-z ^ 2 / 2)) / Real.sqrt (2 * Real.pi) := by
    ext z; simp only [normalPdf]; ring
  rw [hdiv, integral_div, hfull]

/-! ### 2. Gaussian convolution smoothness (`ContDiff ℝ 3`) and Lipschitz derivative bounds -/

/-- Helper: if `HasDerivAt f f' y` and `|f (y + δ) - f y| ≤ L * |δ|` for all `δ`, then `|f'| ≤ L`. -/
lemma abs_deriv_le_of_lipschitz {f : ℝ → ℝ} {f' y L : ℝ}
    (hf : HasDerivAt f f' y) (hlip : ∀ δ : ℝ, |f (y + δ) - f y| ≤ L * |δ|) :
    |f'| ≤ L := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hf
  have hnorm : Tendsto (fun x => ‖slope f y x‖) (𝓝[≠] y) (𝓝 ‖f'‖) := hslope.norm
  have hle : ∀ᶠ x in 𝓝[≠] y, ‖slope f y x‖ ≤ L := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hx
    rw [slope_def_field, Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr hne)]
    simpa [add_sub_cancel] using hlip (x - y)
  simpa [Real.norm_eq_abs] using le_of_tendsto hnorm hle

/-- Integrability of `g u * P((u - y) / h) * normalPdf ((u - y) / h)` for continuous `g` with
linear growth `|g u| ≤ A + B * |u|` and any polynomial-bounded factor `|P z| ≤ C * (1 + |z|^k)`. -/
lemma integrable_linGrowth_mul_gauss_kernel {g : ℝ → ℝ} (hg_cont : Continuous g)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hg_bd : ∀ u : ℝ, |g u| ≤ A + B * |u|)
    {P : ℝ → ℝ} (hP_cont : Continuous P) {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (hP_bd : ∀ z : ℝ, |P z| ≤ C * (1 + |z| ^ k))
    {h : ℝ} (hh : 0 < h) (y : ℝ) :
    Integrable (fun u : ℝ => g u * P ((u - y) / h) * normalPdf ((u - y) / h)) volume := by
  -- Change of variables: u = y + h * z, check integrability in z first
  have h_z_int : Integrable (fun z : ℝ => g (y + h * z) * P z * normalPdf z) volume := by
    have h0 := integrable_abs_pow_mul_exp_neg_sq (c := (1 / 2 : ℝ)) (by norm_num) 0
    have h1 := integrable_abs_pow_mul_exp_neg_sq (c := (1 / 2 : ℝ)) (by norm_num) 1
    have hk := integrable_abs_pow_mul_exp_neg_sq (c := (1 / 2 : ℝ)) (by norm_num) k
    have hk1 := integrable_abs_pow_mul_exp_neg_sq (c := (1 / 2 : ℝ)) (by norm_num) (k + 1)
    set M := max (A + B * |y|) (B * h)
    have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
    let dom : ℝ → ℝ := fun z =>
      (C * M / Real.sqrt (2 * Real.pi)) *
        ((|z| ^ 0 * Real.exp (-(1 / 2 : ℝ) * z ^ 2)) +
         (|z| ^ 1 * Real.exp (-(1 / 2 : ℝ) * z ^ 2)) +
         (|z| ^ k * Real.exp (-(1 / 2 : ℝ) * z ^ 2)) +
         (|z| ^ (k + 1) * Real.exp (-(1 / 2 : ℝ) * z ^ 2)))
    have hdom_int : Integrable dom volume :=
      (((h0.add h1).add hk).add hk1).const_mul _
    refine hdom_int.mono'
      (((hg_cont.comp (continuous_const.add (continuous_const.mul continuous_id))).mul hP_cont).mul
        ((Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2)).div_const _)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    have hpdf_pos : 0 < normalPdf z := by dsimp [normalPdf]; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hpdf_pos]
    have hg_z : |g (y + h * z)| ≤ M * (1 + |z|) := by
      calc |g (y + h * z)| ≤ A + B * |y + h * z| := hg_bd _
        _ ≤ A + B * (|y| + |h * z|) :=
            add_le_add_right (mul_le_mul_of_nonneg_left (abs_add_le y (h * z)) hB) A
        _ = (A + B * |y|) + (B * h) * |z| := by rw [abs_mul, abs_of_pos hh]; ring
        _ ≤ M * 1 + M * |z| := by
            have h1' : A + B * |y| ≤ M := le_max_left _ _
            have h2' : B * h ≤ M := le_max_right _ _
            nlinarith [abs_nonneg z]
        _ = M * (1 + |z|) := by ring
    have hprod : |g (y + h * z)| * |P z| ≤ C * M * (1 + |z| + |z| ^ k + |z| ^ (k + 1)) := by
      calc |g (y + h * z)| * |P z|
          ≤ (M * (1 + |z|)) * (C * (1 + |z| ^ k)) :=
            mul_le_mul hg_z (hP_bd z) (abs_nonneg _) (by positivity)
        _ = C * M * (1 + |z| + |z| ^ k + |z| ^ (k + 1)) := by rw [pow_succ]; ring
    have hexp_eq : Real.exp (-(1 / 2 : ℝ) * z ^ 2) = Real.exp (-z ^ 2 / 2) := by congr 1; ring
    have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)
    have hstep := mul_le_mul_of_nonneg_right hprod (div_nonneg (Real.exp_pos (-z ^ 2 / 2)).le hsqrt_pos.le)
    simp only [dom, normalPdf, Pi.add_apply]
    rw [hexp_eq, pow_zero, pow_one]
    calc |g (y + h * z)| * |P z| * (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi))
        ≤ C * M * (1 + |z| + |z| ^ k + |z| ^ (k + 1)) *
            (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) := hstep
      _ = C * M / Real.sqrt (2 * Real.pi) *
            (1 * Real.exp (-z ^ 2 / 2) + |z| * Real.exp (-z ^ 2 / 2) +
              |z| ^ k * Real.exp (-z ^ 2 / 2) + |z| ^ (k + 1) * Real.exp (-z ^ 2 / 2)) := by ring
  -- Now pull back via u ↦ (u - y) / h
  have h1 := h_z_int.comp_mul_left' (inv_ne_zero hh.ne')
  have h2 := h1.comp_sub_right y
  refine h2.congr (ae_of_all _ fun u => ?_)
  have hsimp : y + h * (h⁻¹ * (u - y)) = u := by field_simp [hh.ne']; ring
  have hdiv : h⁻¹ * (u - y) = (u - y) / h := by ring
  change g (y + h * (h⁻¹ * (u - y))) * P (h⁻¹ * (u - y)) * normalPdf (h⁻¹ * (u - y)) = _
  rw [hsimp, hdiv]

/-- Uniform Gaussian kernel domination on a ball `y ∈ ball y₀ 1` for differentiation under the
integral sign. -/
lemma gauss_kernel_ball_dom {g : ℝ → ℝ}
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hg_bd : ∀ u : ℝ, |g u| ≤ A + B * |u|)
    {P : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (hP_bd : ∀ z : ℝ, |P z| ≤ C * (1 + |z| ^ k))
    {h : ℝ} (hh : 0 < h) (y₀ : ℝ) :
    ∃ bound : ℝ → ℝ, Integrable bound volume ∧
      ∀ y ∈ Metric.ball y₀ 1, ∀ u : ℝ,
        ‖g u * P ((u - y) / h) * normalPdf ((u - y) / h)‖ ≤ bound u := by
  -- For |y - y₀| < 1, set w = (u - y₀) / h and δ = (y₀ - y) / h (|δ| < 1/h).
  -- Then (u - y) / h = w + δ, so |w + δ| ≤ |w| + 1/h, and (w + δ)^2 ≥ w^2 / 2 - (1/h)^2.
  set r : ℝ := 1 / h
  have hr_pos : 0 < r := by positivity
  -- Bound: (w + δ)^2 ≥ w^2 / 2 - δ^2 ≥ w^2 / 2 - r^2
  have hexp_dom : ∀ y ∈ Metric.ball y₀ 1, ∀ u : ℝ,
      Real.exp (-((u - y) / h) ^ 2 / 2) ≤
        Real.exp (r ^ 2 / 2) * Real.exp (-((u - y₀) / h) ^ 2 / 4) := by
    intro y hy u
    rw [Metric.mem_ball, Real.dist_eq] at hy
    set w := (u - y₀) / h
    set δ := (y₀ - y) / h
    have hδ : |δ| ≤ r := by
      dsimp [δ, r]; rw [abs_div, abs_of_pos hh, abs_sub_comm]
      exact div_le_div_of_nonneg_right hy.le hh.le
    have hδ2 : δ ^ 2 ≤ r ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos hr_pos]; exact hδ)
    have hsum : (u - y) / h = w + δ := by dsimp [w, δ]; ring
    rw [hsum, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : w ^ 2 / 2 - δ ^ 2 ≤ (w + δ) ^ 2 := by nlinarith [sq_nonneg (w + 2 * δ)]
    linarith
  -- Bound |w + δ|^k ≤ 2^k * (|w|^k + r^k)
  have hpow_dom : ∀ y ∈ Metric.ball y₀ 1, ∀ u : ℝ,
      |((u - y) / h)| ^ k ≤ (2 : ℝ) ^ k * (|((u - y₀) / h)| ^ k + r ^ k) := by
    intro y hy u
    rw [Metric.mem_ball, Real.dist_eq] at hy
    set w := (u - y₀) / h
    set δ := (y₀ - y) / h
    have hδ : |δ| ≤ r := by
      dsimp [δ, r]; rw [abs_div, abs_of_pos hh, abs_sub_comm]
      exact div_le_div_of_nonneg_right hy.le hh.le
    have hsum : (u - y) / h = w + δ := by dsimp [w, δ]; ring
    rw [hsum]
    have h1 : |w + δ| ≤ 2 * max |w| r := by
      calc |w + δ| ≤ |w| + |δ| := abs_add_le w δ
        _ ≤ |w| + r := by linarith
        _ ≤ max |w| r + max |w| r := add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max |w| r := by ring
    calc |w + δ| ^ k ≤ (2 * max |w| r) ^ k := pow_le_pow_left₀ (abs_nonneg _) h1 k
      _ = 2 ^ k * (max |w| r) ^ k := mul_pow _ _ k
      _ ≤ 2 ^ k * (|w| ^ k + r ^ k) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total |w| r with hwr | hwr
          · rw [max_eq_right hwr]; linarith [pow_nonneg (abs_nonneg w) k]
          · rw [max_eq_left hwr]; linarith [pow_nonneg hr_pos.le k]
  -- Combine into an integrable bound in u
  let K0 : ℝ := C * Real.exp (r ^ 2 / 2) / Real.sqrt (2 * Real.pi)
  let bound : ℝ → ℝ := fun u =>
    K0 * (A + B * |u|) * (1 + (2 : ℝ) ^ k * (|((u - y₀) / h)| ^ k + r ^ k)) *
      Real.exp (-((u - y₀) / h) ^ 2 / 4)
  refine ⟨bound, ?_, ?_⟩
  · -- Integrability of bound via change of variable z = (u - y₀) / h
    have hz_int : Integrable (fun z : ℝ =>
        K0 * (A + B * |y₀ + h * z|) * (1 + (2 : ℝ) ^ k * (|z| ^ k + r ^ k)) *
          Real.exp (-(1 / 4 : ℝ) * z ^ 2)) volume := by
      have h0 := integrable_abs_pow_mul_exp_neg_sq (c := (1 / 4 : ℝ)) (by norm_num) 0
      have h1 := integrable_abs_pow_mul_exp_neg_sq (c := (1 / 4 : ℝ)) (by norm_num) 1
      have hk := integrable_abs_pow_mul_exp_neg_sq (c := (1 / 4 : ℝ)) (by norm_num) k
      have hk1 := integrable_abs_pow_mul_exp_neg_sq (c := (1 / 4 : ℝ)) (by norm_num) (k + 1)
      set M := max (A + B * |y₀|) (B * h)
      set D := max (1 + (2 : ℝ) ^ k * r ^ k) ((2 : ℝ) ^ k)
      have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
      have hD_nn : 0 ≤ D := le_trans (by positivity) (le_max_right _ _)
      have hK0_nn : 0 ≤ K0 := by positivity
      refine (((((h0.add h1).add hk).add hk1).const_mul (K0 * M * D))).mono'
        (by fun_prop) (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have hAB : A + B * |y₀ + h * z| ≤ M * (1 + |z|) := by
        calc A + B * |y₀ + h * z| ≤ A + B * (|y₀| + |h * z|) :=
            add_le_add_right (mul_le_mul_of_nonneg_left (abs_add_le y₀ (h * z)) hB) A
          _ = (A + B * |y₀|) + (B * h) * |z| := by rw [abs_mul, abs_of_pos hh]; ring
          _ ≤ M * 1 + M * |z| := by
              have := le_max_left (A + B * |y₀|) (B * h)
              have := le_max_right (A + B * |y₀|) (B * h)
              nlinarith [abs_nonneg z]
          _ = M * (1 + |z|) := by ring
      have hPk : 1 + (2 : ℝ) ^ k * (|z| ^ k + r ^ k) ≤ D * (1 + |z| ^ k) := by
        have h1' : 1 + (2 : ℝ) ^ k * r ^ k ≤ D := le_max_left _ _
        have h2' : (2 : ℝ) ^ k ≤ D := le_max_right _ _
        have hpow_nn : 0 ≤ |z| ^ k := pow_nonneg (abs_nonneg z) k
        nlinarith
      have hprod : K0 * (A + B * |y₀ + h * z|) * (1 + (2 : ℝ) ^ k * (|z| ^ k + r ^ k)) ≤
          K0 * M * D * (1 + |z| + |z| ^ k + |z| ^ (k + 1)) := by
        have h1' : (A + B * |y₀ + h * z|) * (1 + (2 : ℝ) ^ k * (|z| ^ k + r ^ k)) ≤
            (M * (1 + |z|)) * (D * (1 + |z| ^ k)) :=
          mul_le_mul hAB hPk (by positivity) (by positivity)
        have h2' := mul_le_mul_of_nonneg_left h1' hK0_nn
        calc K0 * (A + B * |y₀ + h * z|) * (1 + (2 : ℝ) ^ k * (|z| ^ k + r ^ k))
            = K0 * ((A + B * |y₀ + h * z|) * (1 + (2 : ℝ) ^ k * (|z| ^ k + r ^ k))) := by ring
          _ ≤ K0 * ((M * (1 + |z|)) * (D * (1 + |z| ^ k))) := h2'
          _ = K0 * M * D * (1 + |z| + |z| ^ k + |z| ^ (k + 1)) := by rw [pow_succ]; ring
      have hstep := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (-(1 / 4 : ℝ) * z ^ 2)).le
      have hfactor : K0 * M * D * (1 + |z| + |z| ^ k + |z| ^ (k + 1)) * Real.exp (-(1 / 4 : ℝ) * z ^ 2) =
          K0 * M * D * (|z| ^ 0 * Real.exp (-(1 / 4 : ℝ) * z ^ 2) + |z| ^ 1 * Real.exp (-(1 / 4 : ℝ) * z ^ 2) +
            |z| ^ k * Real.exp (-(1 / 4 : ℝ) * z ^ 2) + |z| ^ (k + 1) * Real.exp (-(1 / 4 : ℝ) * z ^ 2)) := by
        rw [pow_zero, pow_one]; ring
      exact hstep.trans_eq hfactor
    have h1 := hz_int.comp_mul_left' (inv_ne_zero hh.ne')
    have h2 := h1.comp_sub_right y₀
    refine h2.congr (ae_of_all _ fun u => ?_)
    have hsimp : y₀ + h * (h⁻¹ * (u - y₀)) = u := by field_simp [hh.ne']; ring
    have hdiv : h⁻¹ * (u - y₀) = (u - y₀) / h := by ring
    change K0 * (A + B * |y₀ + h * (h⁻¹ * (u - y₀))|) *
        (1 + (2 : ℝ) ^ k * (|h⁻¹ * (u - y₀)| ^ k + r ^ k)) *
        Real.exp (-(1 / 4 : ℝ) * (h⁻¹ * (u - y₀)) ^ 2) = bound u
    dsimp only [bound]
    rw [hsimp, hdiv]
    congr 2; ring
  · intro y hy u
    have hpdf_pos : 0 < normalPdf ((u - y) / h) := by dsimp [normalPdf]; positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hpdf_pos]
    have h1 : |g u| ≤ A + B * |u| := hg_bd u
    have h2 : |P ((u - y) / h)| ≤ C * (1 + (2 : ℝ) ^ k * (|((u - y₀) / h)| ^ k + r ^ k)) :=
      (hP_bd _).trans (mul_le_mul_of_nonneg_left (add_le_add_right (hpow_dom y hy u) 1) hC)
    have h3 : normalPdf ((u - y) / h) ≤
        (Real.exp (r ^ 2 / 2) / Real.sqrt (2 * Real.pi)) * Real.exp (-((u - y₀) / h) ^ 2 / 4) := by
      dsimp [normalPdf]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (hexp_dom y hy u)
        (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).le
    have h12 : |g u| * |P ((u - y) / h)| ≤
        (A + B * |u|) * (C * (1 + (2 : ℝ) ^ k * (|((u - y₀) / h)| ^ k + r ^ k))) :=
      mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have h123 := mul_le_mul h12 h3 hpdf_pos.le (by positivity)
    have hrearr : (A + B * |u|) * (C * (1 + (2 : ℝ) ^ k * (|((u - y₀) / h)| ^ k + r ^ k))) *
        (Real.exp (r ^ 2 / 2) / Real.sqrt (2 * Real.pi) * Real.exp (-((u - y₀) / h) ^ 2 / 4)) =
        bound u := by dsimp [bound, K0]; ring
    exact h123.trans_eq hrearr

/-- Gaussian convolution `gh(y) = ∫ g(y + h z) normalPdf z dz` for continuous `g` with linear growth:
proves `ContDiff ℝ 3 gh` and explicit formulas for `iteratedDeriv 1, 2, 3 gh`. -/
theorem gaussConv_contDiff_three {g : ℝ → ℝ} (hg_cont : Continuous g)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hg_bd : ∀ u : ℝ, |g u| ≤ A + B * |u|)
    {h : ℝ} (hh : 0 < h) :
    let gh : ℝ → ℝ := fun y => ∫ z : ℝ, g (y + h * z) * normalPdf z
    let gh1 : ℝ → ℝ := fun y => (1 / h) * ∫ z : ℝ, g (y + h * z) * (z * normalPdf z)
    let gh2 : ℝ → ℝ := fun y => (1 / h ^ 2) * ∫ z : ℝ, g (y + h * z) * ((z ^ 2 - 1) * normalPdf z)
    let gh3 : ℝ → ℝ := fun y => (1 / h ^ 3) * ∫ z : ℝ, g (y + h * z) * ((z ^ 3 - 3 * z) * normalPdf z)
    ContDiff ℝ 3 gh ∧
    iteratedDeriv 1 gh = gh1 ∧
    iteratedDeriv 2 gh = gh2 ∧
    iteratedDeriv 3 gh = gh3 := by
  intro gh gh1 gh2 gh3
  -- Change-of-variables helper: ∫ z, g (y + h * z) * (P z * normalPdf z) = (1/h) * ∫ u, g u * P ((u - y)/h) * normalPdf ((u - y)/h)
  have hchg : ∀ (P : ℝ → ℝ) (y : ℝ),
      ∫ z : ℝ, g (y + h * z) * (P z * normalPdf z) =
        (1 / h) * ∫ u : ℝ, g u * P ((u - y) / h) * normalPdf ((u - y) / h) := by
    intro P y
    let F : ℝ → ℝ := fun u => g u * P ((u - y) / h) * normalPdf ((u - y) / h)
    have h1 := Measure.integral_comp_mul_left (fun v => F (y + v)) h
    rw [abs_inv, abs_of_pos hh, smul_eq_mul] at h1
    have h2 : ∫ v : ℝ, F (y + v) = ∫ u : ℝ, F u := integral_add_left_eq_self F y
    rw [h2] at h1
    have heq : (fun z : ℝ => F (y + h * z)) = fun z => g (y + h * z) * (P z * normalPdf z) := by
      ext z; dsimp [F]; rw [add_sub_cancel_left, mul_div_cancel_left₀ z hh.ne']; ring
    rw [← heq, h1, one_div]
  -- Derivative helper for K_P(y) = ∫ u, g u * P((u - y)/h) * normalPdf((u - y)/h)
  -- Since d/dy [P((u - y)/h) * normalPdf((u - y)/h)] = (1/h) * ((z * P z - P' z) * normalPdf z) at z = (u - y)/h
  have hderiv_step : ∀ (P P' : ℝ → ℝ), Continuous P → Continuous P' →
      (∀ z : ℝ, HasDerivAt P (P' z) z) →
      (∃ C ≥ 0, ∃ k : ℕ, ∀ z : ℝ, |P z| ≤ C * (1 + |z| ^ k)) →
      (∃ C' ≥ 0, ∃ k' : ℕ, ∀ z : ℝ, |z * P z - P' z| ≤ C' * (1 + |z| ^ k')) →
      ∀ y₀ : ℝ,
        HasDerivAt (fun y => ∫ u : ℝ, g u * P ((u - y) / h) * normalPdf ((u - y) / h))
          ((1 / h) * ∫ u : ℝ, g u * (((u - y₀) / h) * P ((u - y₀) / h) - P' ((u - y₀) / h)) *
            normalPdf ((u - y₀) / h)) y₀ := by
    intro P P' hPc hP'c hPd ⟨C, hC, k, hPb⟩ ⟨C', hC', k', hQb⟩ y₀
    let Q : ℝ → ℝ := fun z => z * P z - P' z
    have hQc : Continuous Q := (continuous_id.mul hPc).sub hP'c
    obtain ⟨bound, hbound_int, hbound_le⟩ :=
      gauss_kernel_ball_dom hA hB hg_bd hC' k' (P := Q) hQb hh y₀
    have hF_meas : ∀ᶠ y in 𝓝 y₀,
        AEStronglyMeasurable (fun u => g u * P ((u - y) / h) * normalPdf ((u - y) / h)) volume :=
      Eventually.of_forall fun y =>
        ((hg_cont.mul (hPc.comp ((continuous_id.sub continuous_const).div_const h))).mul
          (by dsimp [normalPdf]; fun_prop)).aestronglyMeasurable
    have hF_int : Integrable (fun u => g u * P ((u - y₀) / h) * normalPdf ((u - y₀) / h)) volume :=
      integrable_linGrowth_mul_gauss_kernel hg_cont hA hB hg_bd hPc hC k hPb hh y₀
    have hF'_meas : AEStronglyMeasurable
        (fun u => (1 / h) * (g u * Q ((u - y₀) / h) * normalPdf ((u - y₀) / h))) volume :=
      (continuous_const.mul ((hg_cont.mul (hQc.comp ((continuous_id.sub continuous_const).div_const h))).mul
        (by dsimp [normalPdf]; fun_prop))).aestronglyMeasurable
    have h_bd : ∀ᵐ u ∂volume, ∀ y ∈ Metric.ball y₀ 1,
        ‖(1 / h) * (g u * Q ((u - y) / h) * normalPdf ((u - y) / h))‖ ≤ (1 / h) * bound u :=
      ae_of_all _ fun u y hy => by
        rw [norm_mul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hbound_le y hy u) (by positivity)
    have h_deriv : ∀ᵐ u ∂volume, ∀ y ∈ Metric.ball y₀ 1,
        HasDerivAt (fun x => g u * P ((u - x) / h) * normalPdf ((u - x) / h))
          ((1 / h) * (g u * Q ((u - y) / h) * normalPdf ((u - y) / h))) y :=
      ae_of_all _ fun u y _ => by
        set z := (u - y) / h
        have hz_d : HasDerivAt (fun x : ℝ => (u - x) / h) (-(1 / h)) y := by
          have h1 : HasDerivAt (fun x : ℝ => u - x) (-1) y :=
            ((hasDerivAt_const y u).sub (hasDerivAt_id' y)).congr_deriv (by ring)
          exact (h1.div_const h).congr_deriv (by ring)
        have hP_d : HasDerivAt (fun x => P ((u - x) / h)) (P' z * (-(1 / h))) y :=
          (hPd z).comp y hz_d
        have hφ_d : HasDerivAt (fun x => normalPdf ((u - x) / h))
            ((-z * normalPdf z) * (-(1 / h))) y := by
          have hφz : HasDerivAt normalPdf (-z * normalPdf z) z := by
            have h1 : HasDerivAt (fun w : ℝ => -w ^ 2 / 2) (-z) z := by
              have hx2 : HasDerivAt (fun w : ℝ => w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
              exact (hx2.neg.div_const (2 : ℝ)).congr_deriv (by ring)
            exact (h1.exp.div_const (Real.sqrt (2 * Real.pi))).congr_deriv (by dsimp [normalPdf]; ring)
          exact hφz.comp y hz_d
        exact ((hP_d.const_mul (g u)).mul hφ_d).congr_deriv (by dsimp [Q, z]; ring)
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun y u => g u * P ((u - y) / h) * normalPdf ((u - y) / h))
      (F' := fun y u => (1 / h) * (g u * Q ((u - y) / h) * normalPdf ((u - y) / h)))
      (bound := fun u => (1 / h) * bound u)
      (Metric.ball_mem_nhds y₀ zero_lt_one)
      hF_meas hF_int hF'_meas h_bd (hbound_int.const_mul (1 / h)) h_deriv).2
    exact hres.congr_deriv (integral_const_mul (1 / h) _)
  -- Polynomial bounds for Hermite polynomials P0 = 1, P1 = z, P2 = z^2 - 1, P3 = z^3 - 3 z
  have hP0_bd : ∀ z : ℝ, |(1 : ℝ)| ≤ 1 * (1 + |z| ^ 0) := fun z => by simp
  have hP1_bd : ∀ z : ℝ, |z| ≤ 1 * (1 + |z| ^ 1) := fun z => by simp [abs_nonneg]
  have hP2_bd : ∀ z : ℝ, |z ^ 2 - 1| ≤ 1 * (1 + |z| ^ 2) := fun z => by
    rw [one_mul]; calc |z ^ 2 - 1| ≤ |z ^ 2| + |1| := abs_sub _ _
      _ = |z| ^ 2 + 1 := by rw [abs_pow, abs_one]
      _ = 1 + |z| ^ 2 := add_comm _ _
  have hP3_bd : ∀ z : ℝ, |z ^ 3 - 3 * z| ≤ 4 * (1 + |z| ^ 3) := fun z => by
    have h1 : |z| ≤ 1 + |z| ^ 3 := by
      rcases le_total |z| 1 with hz | hz
      · linarith [pow_nonneg (abs_nonneg z) 3]
      · have : |z| ^ 1 ≤ |z| ^ 3 := pow_le_pow_right₀ hz (by norm_num)
        rw [pow_one] at this; linarith
    calc |z ^ 3 - 3 * z| ≤ |z ^ 3| + |3 * z| := abs_sub _ _
      _ = |z| ^ 3 + 3 * |z| := by rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ ≤ |z| ^ 3 + 3 * (1 + |z| ^ 3) := by linarith
      _ ≤ 4 * (1 + |z| ^ 3) := by linarith
  -- Apply hderiv_step for gh -> gh1, gh1 -> gh2, gh2 -> gh3
  have hd1 : ∀ y : ℝ, HasDerivAt gh (gh1 y) y := by
    intro y
    have hstep := hderiv_step (fun _ => 1) (fun _ => 0) continuous_const continuous_const
      (fun z => hasDerivAt_const z 1) ⟨1, zero_le_one, 0, hP0_bd⟩
      ⟨1, zero_le_one, 1, fun z => by simpa using hP1_bd z⟩ y
    have hmul := hstep.const_mul (1 / h)
    have hEq_gh : (fun x => (1 / h) * ∫ u : ℝ, g u * 1 * normalPdf ((u - x) / h)) = gh := by
      ext x; dsimp [gh]; rw [← hchg (fun _ => 1) x]; simp
    have hEq_gh1 : (1 / h) * ((1 / h) * ∫ u : ℝ, g u * (((u - y) / h) * 1 - 0) * normalPdf ((u - y) / h)) = gh1 y := by
      dsimp [gh1]; rw [hchg (fun z => z) y]; simp [mul_assoc]
    rwa [hEq_gh, hEq_gh1] at hmul
  have hd2 : ∀ y : ℝ, HasDerivAt gh1 (gh2 y) y := by
    intro y
    have hstep := hderiv_step (fun z => z) (fun _ => 1) continuous_id continuous_const
      (fun z => hasDerivAt_id z) ⟨1, zero_le_one, 1, hP1_bd⟩
      ⟨1, zero_le_one, 2, fun z => by simpa [sq] using hP2_bd z⟩ y
    have hmul := hstep.const_mul (1 / h ^ 2)
    have hEq_gh1 : (fun x => (1 / h ^ 2) * ∫ u : ℝ, g u * ((u - x) / h) * normalPdf ((u - x) / h)) = gh1 := by
      ext x; dsimp [gh1]; rw [hchg (fun z => z) x]; ring
    have hEq_gh2 : (1 / h ^ 2) * ((1 / h) * ∫ u : ℝ, g u * (((u - y) / h) * ((u - y) / h) - 1) * normalPdf ((u - y) / h)) = gh2 y := by
      dsimp [gh2]; rw [hchg (fun z => z ^ 2 - 1) y]
      have : ∀ u : ℝ, g u * (((u - y) / h) * ((u - y) / h) - 1) * normalPdf ((u - y) / h) =
          g u * (((u - y) / h) ^ 2 - 1) * normalPdf ((u - y) / h) := fun u => by ring
      simp_rw [this]
    rwa [hEq_gh1, hEq_gh2] at hmul
  have hd3 : ∀ y : ℝ, HasDerivAt gh2 (gh3 y) y := by
    intro y
    have hstep := hderiv_step (fun z => z ^ 2 - 1) (fun z => 2 * z)
      (by fun_prop) (by fun_prop)
      (fun z => by simpa using (hasDerivAt_pow 2 z).sub_const 1)
      ⟨1, zero_le_one, 2, hP2_bd⟩
      ⟨4, by norm_num, 3, fun z => by
        have : z * (z ^ 2 - 1) - 2 * z = z ^ 3 - 3 * z := by ring
        rw [this]; exact hP3_bd z⟩ y
    have hmul := hstep.const_mul (1 / h ^ 3)
    have hEq_gh2 : (fun x => (1 / h ^ 3) * ∫ u : ℝ, g u * (((u - x) / h) ^ 2 - 1) * normalPdf ((u - x) / h)) = gh2 := by
      ext x; dsimp [gh2]; rw [hchg (fun z => z ^ 2 - 1) x]; ring
    have hEq_gh3 : (1 / h ^ 3) * ((1 / h) * ∫ u : ℝ, g u * (((u - y) / h) * (((u - y) / h) ^ 2 - 1) - 2 * ((u - y) / h)) *
        normalPdf ((u - y) / h)) = gh3 y := by
      dsimp [gh3]; rw [hchg (fun z => z ^ 3 - 3 * z) y]
      have : ∀ u : ℝ, g u * (((u - y) / h) * (((u - y) / h) ^ 2 - 1) - 2 * ((u - y) / h)) * normalPdf ((u - y) / h) =
          g u * (((u - y) / h) ^ 3 - 3 * ((u - y) / h)) * normalPdf ((u - y) / h) := fun u => by ring
      simp_rw [this]
    rwa [hEq_gh2, hEq_gh3] at hmul
  -- Continuity of gh3 via continuousAt_of_dominated on ball y₀ 1
  have hgh3_cont : Continuous gh3 := by
    have hEq : gh3 = fun y => (1 / h ^ 4) * ∫ u : ℝ, g u * (((u - y) / h) ^ 3 - 3 * ((u - y) / h)) *
        normalPdf ((u - y) / h) := by
      ext y; dsimp [gh3]; rw [hchg (fun z => z ^ 3 - 3 * z) y]; ring
    rw [hEq]
    refine continuous_const.mul (continuous_iff_continuousAt.mpr fun y₀ => ?_)
    obtain ⟨bound, hbound_int, hbound_le⟩ :=
      gauss_kernel_ball_dom hA hB hg_bd (by norm_num : (0 : ℝ) ≤ 4) 3
        (P := fun z => z ^ 3 - 3 * z) hP3_bd hh y₀
    have hφ_cont : Continuous normalPdf :=
      (Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2)).div_const _
    have hP3_cont : Continuous (fun z : ℝ => z ^ 3 - 3 * z) :=
      (continuous_pow 3).sub (continuous_const.mul continuous_id)
    refine continuousAt_of_dominated (bound := bound) ?_ ?_ hbound_int ?_
    · exact Eventually.of_forall fun y =>
        ((hg_cont.mul (hP3_cont.comp ((continuous_id.sub continuous_const).div_const h))).mul
          (hφ_cont.comp ((continuous_id.sub continuous_const).div_const h))).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds y₀ zero_lt_one] with y hy
      exact ae_of_all _ fun u => hbound_le y hy u
    · refine ae_of_all _ fun u => ?_
      have hc : Continuous (fun y : ℝ => g u * (((u - y) / h) ^ 3 - 3 * ((u - y) / h)) * normalPdf ((u - y) / h)) :=
        (continuous_const.mul (hP3_cont.comp ((continuous_const.sub continuous_id).div_const h))).mul
          (hφ_cont.comp ((continuous_const.sub continuous_id).div_const h))
      exact hc.continuousAt
  -- Deduce iteratedDeriv 1, 2, 3 and ContDiff ℝ 3 gh
  have h_id1 : iteratedDeriv 1 gh = gh1 := by
    ext y; rw [iteratedDeriv_one]; exact (hd1 y).deriv
  have h_id2 : iteratedDeriv 2 gh = gh2 := by
    ext y; rw [iteratedDeriv_succ, h_id1]; exact (hd2 y).deriv
  have h_id3 : iteratedDeriv 3 gh = gh3 := by
    ext y; rw [iteratedDeriv_succ, h_id2]; exact (hd3 y).deriv
  have hcd3 : ContDiff ℝ 3 gh := by
    have hcd0 : ContDiff ℝ 0 gh3 := contDiff_zero.mpr hgh3_cont
    have hcd1 : ContDiff ℝ 1 gh2 := by
      rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
      refine ⟨fun y => (hd3 y).differentiableAt, by simp, ?_⟩
      rwa [show deriv gh2 = gh3 from funext fun y => (hd3 y).deriv]
    have hcd2 : ContDiff ℝ 2 gh1 := by
      rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
      refine ⟨fun y => (hd2 y).differentiableAt, by simp, ?_⟩
      rwa [show deriv gh1 = gh2 from funext fun y => (hd2 y).deriv]
    rw [show (3 : WithTop ℕ∞) = (2 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun y => (hd1 y).differentiableAt, by simp, ?_⟩
    rwa [show deriv gh = gh1 from funext fun y => (hd1 y).deriv]
  exact ⟨hcd3, h_id1, h_id2, h_id3⟩

/-! ### 3. Lemma 4 Parts 3 & 4 (`wasserstein1` smoothing & `Lip(1)` derivative bounds) -/

/-- **Lemma 4 (Part 4)**: for any `g` with `LipschitzWith 1 g` and `h > 0`,
`gh(y) = 𝔼[g(y + h X^*)]` is `C^3` with `‖gh'‖_∞ ≤ 1`, `‖gh''‖_∞ ≤ √(2/π)/h`, and
`‖gh'''‖_∞ ≤ 4 e^{-1/2} / (√(2π) h^2)`. -/
theorem gaussConv_lip1_bounds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Xstar : Ω → ℝ)
    (hXstar : ProbabilityTheory.HasLaw Xstar (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)) μ)
    (g : ℝ → ℝ) (hg : LipschitzWith 1 g) {h : ℝ} (hh : 0 < h) :
    let gh := fun y : ℝ => ∫ ω, g (y + h * Xstar ω) ∂μ
    ContDiff ℝ 3 gh ∧
    supNorm (iteratedDeriv 1 gh) ≤ 1 ∧
    supNorm (iteratedDeriv 2 gh) ≤ Real.sqrt (2 / Real.pi) / h ∧
    supNorm (iteratedDeriv 3 gh) ≤
      4 * Real.exp (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * h ^ 2) := by
  intro gh
  have hg_lip : ∀ x y : ℝ, |g x - g y| ≤ |x - y| := fun x y => by
    have h1 := hg.dist_le_mul x y
    simpa [Real.dist_eq, NNReal.coe_one, one_mul] using h1
  have hg_bd : ∀ u : ℝ, |g u| ≤ |g 0| + 1 * |u| := fun u => by
    have h1 := hg_lip u 0
    rw [sub_zero] at h1
    have h2 : |g u| - |g 0| ≤ |g u - g 0| := abs_sub_abs_le_abs_sub (g u) (g 0)
    linarith
  -- Rewrite gh y as ∫ z, g (y + h * z) * normalPdf z
  have hgh_eq : gh = fun y => ∫ z : ℝ, g (y + h * z) * normalPdf z := by
    ext y
    dsimp [gh]
    have hcont : Continuous (fun z : ℝ => g (y + h * z)) :=
      hg.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))
    rw [← integral_map hXstar.aemeasurable hcont.aestronglyMeasurable, hXstar.map_eq,
      ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (ProbabilityTheory.measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => ProbabilityTheory.gaussianPDF_lt_top)]
    congr 1; ext z
    rw [ProbabilityTheory.toReal_gaussianPDF, ← normalPdf_eq_gaussianPDFReal, smul_eq_mul, mul_comm]
  obtain ⟨hcd3, hid1, hid2, hid3⟩ :=
    gaussConv_contDiff_three hg.continuous (abs_nonneg (g 0)) zero_le_one hg_bd hh
  rw [← hgh_eq] at hcd3 hid1 hid2 hid3
  refine ⟨hcd3, ?_, ?_, ?_⟩
  -- ‖gh'‖_∞ ≤ 1
  · refine ciSup_le fun y => ?_
    have hd : HasDerivAt gh (iteratedDeriv 1 gh y) y := by
      rw [iteratedDeriv_one]; exact (hcd3.differentiable (by norm_num) y).hasDerivAt
    refine abs_deriv_le_of_lipschitz hd fun δ => ?_
    rw [hgh_eq]
    have hint : ∀ x : ℝ, Integrable (fun z : ℝ => g (x + h * z) * normalPdf z) volume := fun x => by
      have h1 := integrable_linGrowth_mul_gauss_kernel hg.continuous (abs_nonneg (g 0)) zero_le_one
        hg_bd (P := fun _ => (1 : ℝ)) continuous_const zero_le_one 0 (fun _ => by simp) hh x
      have h2 := (h1.comp_mul_left' hh.ne').comp_add_left (x / h)
      refine h2.congr (ae_of_all _ fun z => ?_)
      have hsimp : h * (x / h + z) = x + h * z := by field_simp [hh.ne']
      have hdiv : (x + h * z - x) / h = z := by field_simp [hh.ne']; ring
      change g (h * (x / h + z)) * 1 * normalPdf ((h * (x / h + z) - x) / h) = _
      rw [hsimp, hdiv, mul_one]
    have hsub_int := integral_sub (hint (y + δ)) (hint y)
    change |(∫ z : ℝ, g (y + δ + h * z) * normalPdf z) - (∫ z : ℝ, g (y + h * z) * normalPdf z)| ≤ _
    rw [← hsub_int]
    have hpdf_int : Integrable normalPdf volume := by
      have : normalPdf = ProbabilityTheory.gaussianPDFReal 0 1 := funext normalPdf_eq_gaussianPDFReal
      rw [this]; exact ProbabilityTheory.integrable_gaussianPDFReal 0 1
    calc |∫ z : ℝ, (g (y + δ + h * z) * normalPdf z - g (y + h * z) * normalPdf z)|
        ≤ ∫ z : ℝ, |g (y + δ + h * z) * normalPdf z - g (y + h * z) * normalPdf z| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z : ℝ, |δ| * normalPdf z := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (hpdf_int.const_mul |δ|) (ae_of_all _ fun z => ?_)
          dsimp only
          have hsub : g (y + δ + h * z) * normalPdf z - g (y + h * z) * normalPdf z =
              (g (y + δ + h * z) - g (y + h * z)) * normalPdf z := by ring
          rw [hsub, abs_mul, abs_of_pos (show 0 < normalPdf z by dsimp [normalPdf]; positivity)]
          refine mul_le_mul_of_nonneg_right ?_ (show 0 ≤ normalPdf z by dsimp [normalPdf]; positivity)
          have hdist := hg_lip (y + δ + h * z) (y + h * z)
          have hdiff : (y + δ + h * z) - (y + h * z) = δ := by ring
          rwa [hdiff] at hdist
      _ = |δ| * ∫ z : ℝ, normalPdf z := integral_const_mul |δ| _
      _ = 1 * |δ| := by rw [integral_normalPdf]; ring
  -- ‖gh''‖_∞ ≤ √(2/π) / h
  · refine ciSup_le fun y => ?_
    have hd : HasDerivAt (iteratedDeriv 1 gh) (iteratedDeriv 2 gh y) y := by
      have := (hcd3.differentiable_iteratedDeriv 1 (by norm_num) y).hasDerivAt
      rwa [← iteratedDeriv_succ] at this
    refine abs_deriv_le_of_lipschitz hd fun δ => ?_
    rw [hid1]
    have hint : ∀ x : ℝ, Integrable (fun z : ℝ => g (x + h * z) * (z * normalPdf z)) volume := fun x => by
      have h1 := integrable_linGrowth_mul_gauss_kernel hg.continuous (abs_nonneg (g 0)) zero_le_one
        hg_bd (P := fun z => z) continuous_id zero_le_one 1 (fun z => by simp) hh x
      have h2 := (h1.comp_mul_left' hh.ne').comp_add_left (x / h)
      refine h2.congr (ae_of_all _ fun z => ?_)
      have hsimp : h * (x / h + z) = x + h * z := by field_simp [hh.ne']
      have hdiv : (x + h * z - x) / h = z := by field_simp [hh.ne']; ring
      change g (h * (x / h + z)) * ((h * (x / h + z) - x) / h) * normalPdf ((h * (x / h + z) - x) / h) = _
      rw [hsimp, hdiv, mul_assoc]
    have hsub_int := integral_sub (hint (y + δ)) (hint y)
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / h), ← hsub_int]
    have habs_int : Integrable (fun z : ℝ => |z| * normalPdf z) volume := by
      have h1 := integrable_abs_pow_mul_exp_neg_sq (c := (1 / 2 : ℝ)) (by norm_num) 1
      refine (h1.div_const (Real.sqrt (2 * Real.pi))).congr (ae_of_all _ fun z => ?_)
      dsimp [normalPdf]; rw [pow_one, show -(1 / 2 : ℝ) * z ^ 2 = -z ^ 2 / 2 by ring]; ring
    have hle : |∫ z : ℝ, (g (y + δ + h * z) * (z * normalPdf z) - g (y + h * z) * (z * normalPdf z))| ≤
        |δ| * Real.sqrt (2 / Real.pi) := by
      calc _ ≤ ∫ z : ℝ, |g (y + δ + h * z) * (z * normalPdf z) - g (y + h * z) * (z * normalPdf z)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z : ℝ, |δ| * (|z| * normalPdf z) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (habs_int.const_mul |δ|)
              (ae_of_all _ fun z => ?_)
            dsimp only
            have hsub : g (y + δ + h * z) * (z * normalPdf z) - g (y + h * z) * (z * normalPdf z) =
                (g (y + δ + h * z) - g (y + h * z)) * (z * normalPdf z) := by ring
            rw [hsub, abs_mul, abs_mul, abs_of_pos (show 0 < normalPdf z by dsimp [normalPdf]; positivity)]
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (show 0 ≤ normalPdf z by dsimp [normalPdf]; positivity))
            have hdist := hg_lip (y + δ + h * z) (y + h * z)
            have hdiff : (y + δ + h * z) - (y + h * z) = δ := by ring
            rwa [hdiff] at hdist
        _ = |δ| * Real.sqrt (2 / Real.pi) := by rw [integral_const_mul, integral_abs_mul_normalPdf]
    calc (1 / h) * |∫ z : ℝ, _| ≤ (1 / h) * (|δ| * Real.sqrt (2 / Real.pi)) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = Real.sqrt (2 / Real.pi) / h * |δ| := by ring
  -- ‖gh'''‖_∞ ≤ 4 e^{-1/2} / (√(2π) h^2)
  · refine ciSup_le fun y => ?_
    have hd : HasDerivAt (iteratedDeriv 2 gh) (iteratedDeriv 3 gh y) y := by
      have := (hcd3.differentiable_iteratedDeriv 2 (by norm_num) y).hasDerivAt
      rwa [← iteratedDeriv_succ] at this
    refine abs_deriv_le_of_lipschitz hd fun δ => ?_
    rw [hid2]
    have hint : ∀ x : ℝ, Integrable (fun z : ℝ => g (x + h * z) * ((z ^ 2 - 1) * normalPdf z)) volume := fun x => by
      have h1 := integrable_linGrowth_mul_gauss_kernel hg.continuous (abs_nonneg (g 0)) zero_le_one
        hg_bd (P := fun z => z ^ 2 - 1) (by fun_prop) zero_le_one 2
        (fun z => by
          rw [one_mul]; calc |z ^ 2 - 1| ≤ |z ^ 2| + |1| := abs_sub _ _
            _ = 1 + |z| ^ 2 := by rw [abs_pow, abs_one, add_comm]) hh x
      have h2 := (h1.comp_mul_left' hh.ne').comp_add_left (x / h)
      refine h2.congr (ae_of_all _ fun z => ?_)
      have hsimp : h * (x / h + z) = x + h * z := by field_simp [hh.ne']
      have hdiv : (x + h * z - x) / h = z := by field_simp [hh.ne']; ring
      change g (h * (x / h + z)) * (((h * (x / h + z) - x) / h) ^ 2 - 1) * normalPdf ((h * (x / h + z) - x) / h) = _
      rw [hsimp, hdiv, mul_assoc]
    have hsub_int := integral_sub (hint (y + δ)) (hint y)
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 1 / h ^ 2), ← hsub_int]
    have habs_int : Integrable (fun z : ℝ => |z ^ 2 - 1| * normalPdf z) volume := by
      have h0 := integrable_abs_pow_mul_exp_neg_sq (c := (1 / 2 : ℝ)) (by norm_num) 0
      have h2 := integrable_abs_pow_mul_exp_neg_sq (c := (1 / 2 : ℝ)) (by norm_num) 2
      have hcont_abs : Continuous (fun z : ℝ => |z ^ 2 - 1| * normalPdf z) :=
        (continuous_abs.comp ((continuous_pow 2).sub continuous_const)).mul
          ((Real.continuous_exp.comp (((continuous_pow 2).neg).div_const 2)).div_const _)
      refine ((h2.add h0).div_const (Real.sqrt (2 * Real.pi))).mono'
        hcont_abs.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (show 0 ≤ normalPdf z by dsimp [normalPdf]; positivity))]
      dsimp only [normalPdf, Pi.add_apply]
      rw [pow_zero, one_mul, sq_abs, show -(1 / 2 : ℝ) * z ^ 2 = -z ^ 2 / 2 by ring]
      have hle : |z ^ 2 - 1| ≤ z ^ 2 + 1 := by
        calc |z ^ 2 - 1| ≤ |z ^ 2| + |1| := abs_sub _ _
          _ = z ^ 2 + 1 := by rw [abs_of_nonneg (sq_nonneg z), abs_one]
      have hstep := mul_le_mul_of_nonneg_right hle
        (div_nonneg (Real.exp_pos (-z ^ 2 / 2)).le (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).le)
      have hsplit : (z ^ 2 + 1) * (Real.exp (-z ^ 2 / 2) / Real.sqrt (2 * Real.pi)) =
          (z ^ 2 * Real.exp (-z ^ 2 / 2) + Real.exp (-z ^ 2 / 2)) / Real.sqrt (2 * Real.pi) := by ring
      linarith
    have hle : |∫ z : ℝ, (g (y + δ + h * z) * ((z ^ 2 - 1) * normalPdf z) -
        g (y + h * z) * ((z ^ 2 - 1) * normalPdf z))| ≤
        |δ| * (4 * Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi)) := by
      calc _ ≤ ∫ z : ℝ, |g (y + δ + h * z) * ((z ^ 2 - 1) * normalPdf z) -
              g (y + h * z) * ((z ^ 2 - 1) * normalPdf z)| := abs_integral_le_integral_abs
        _ ≤ ∫ z : ℝ, |δ| * (|z ^ 2 - 1| * normalPdf z) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (habs_int.const_mul |δ|)
              (ae_of_all _ fun z => ?_)
            dsimp only
            have hsub : g (y + δ + h * z) * ((z ^ 2 - 1) * normalPdf z) -
                g (y + h * z) * ((z ^ 2 - 1) * normalPdf z) =
                (g (y + δ + h * z) - g (y + h * z)) * ((z ^ 2 - 1) * normalPdf z) := by ring
            rw [hsub, abs_mul, abs_mul, abs_of_pos (show 0 < normalPdf z by dsimp [normalPdf]; positivity)]
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (show 0 ≤ normalPdf z by dsimp [normalPdf]; positivity))
            have hdist := hg_lip (y + δ + h * z) (y + h * z)
            have hdiff : (y + δ + h * z) - (y + h * z) = δ := by ring
            rwa [hdiff] at hdist
        _ = |δ| * (4 * Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi)) := by
            rw [integral_const_mul, integral_abs_sq_sub_one_mul_normalPdf]
    calc (1 / h ^ 2) * |∫ z : ℝ, _|
        ≤ (1 / h ^ 2) * (|δ| * (4 * Real.exp (-(1 / 2 : ℝ)) / Real.sqrt (2 * Real.pi))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 4 * Real.exp (-(1 / 2 : ℝ)) / (Real.sqrt (2 * Real.pi) * h ^ 2) * |δ| := by ring

/-- **Lemma 4 (Part 3)**: `1`-Wasserstein Gaussian smoothing triangle inequality. -/
theorem wasserstein1_smoothing_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Xstar : Ω → ℝ)
    (hXstar : ProbabilityTheory.HasLaw Xstar (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)) μ)
    (W : Ω → ℝ) (hW : Integrable W μ) {h : ℝ} (hh : 0 < h) :
    wasserstein1Dist μ W Xstar ≤
      sSup {r : ℝ | ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
        r = |(∫ ω, (∫ ω', g (W ω + h * Xstar ω') ∂μ) ∂μ) -
             (∫ ω, (∫ ω', g (Xstar ω + h * Xstar ω') ∂μ) ∂μ)|} +
        2 * h * Real.sqrt (2 / Real.pi) := by
  have hXs_int : Integrable Xstar μ := by
    have h1 : Integrable (id : ℝ → ℝ) (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)) :=
      (ProbabilityTheory.memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top).integrable one_le_two
    rw [← hXstar.map_eq] at h1
    exact (integrable_map_measure h1.aestronglyMeasurable hXstar.aemeasurable).mp h1
  have hXs_abs : ∫ ω, |Xstar ω| ∂μ = Real.sqrt (2 / Real.pi) := by
    rw [← integral_map hXstar.aemeasurable continuous_abs.aestronglyMeasurable, hXstar.map_eq,
      ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (ProbabilityTheory.measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => ProbabilityTheory.gaussianPDF_lt_top)]
    have heq : (fun z : ℝ => (ProbabilityTheory.gaussianPDF 0 1 z).toReal • |z|) =
        fun z => |z| * normalPdf z := by
      ext z; rw [ProbabilityTheory.toReal_gaussianPDF, ← normalPdf_eq_gaussianPDFReal, smul_eq_mul, mul_comm]
    rw [heq, integral_abs_mul_normalPdf]
  -- Bound the RHS sSup set above by ∫ |W - Xstar| dμ
  have hBdd_rhs : BddAbove {r : ℝ | ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
      r = |(∫ ω, (∫ ω', g (W ω + h * Xstar ω') ∂μ) ∂μ) -
           (∫ ω, (∫ ω', g (Xstar ω + h * Xstar ω') ∂μ) ∂μ)|} := by
    refine ⟨∫ ω, |W ω - Xstar ω| ∂μ, ?_⟩
    rintro r ⟨g, hg, rfl⟩
    have hg_lip : ∀ x y : ℝ, |g x - g y| ≤ |x - y| := fun x y => by
      simpa [Real.dist_eq, NNReal.coe_one, one_mul] using hg.dist_le_mul x y
    have hgh_lip : ∀ x y : ℝ, |(∫ ω', g (x + h * Xstar ω') ∂μ) - (∫ ω', g (y + h * Xstar ω') ∂μ)| ≤ |x - y| := by
      intro x y
      have hint : ∀ z : ℝ, Integrable (fun ω' => g (z + h * Xstar ω')) μ := fun z => by
        refine ((integrable_const (|g 0| + |z|)).add (hXs_int.abs.const_mul h)).mono'
          ((hg.continuous.measurable.comp_aemeasurable (aemeasurable_const.add (hXstar.aemeasurable.const_mul h))).aestronglyMeasurable)
          (ae_of_all _ fun ω' => ?_)
        rw [Real.norm_eq_abs]
        have h1 := hg_lip (z + h * Xstar ω') 0
        rw [sub_zero] at h1
        have h2 : |g (z + h * Xstar ω')| - |g 0| ≤ |g (z + h * Xstar ω') - g 0| := abs_sub_abs_le_abs_sub _ _
        have h3 : |z + h * Xstar ω'| ≤ |z| + h * |Xstar ω'| := by
          calc |z + h * Xstar ω'| ≤ |z| + |h * Xstar ω'| := abs_add_le _ _
            _ = |z| + h * |Xstar ω'| := by rw [abs_mul, abs_of_pos hh]
        dsimp only [Pi.add_apply]; linarith
      rw [← integral_sub (hint x) (hint y)]
      calc |∫ ω', (g (x + h * Xstar ω') - g (y + h * Xstar ω')) ∂μ|
          ≤ ∫ ω', |g (x + h * Xstar ω') - g (y + h * Xstar ω')| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _ω', |x - y| ∂μ :=
            integral_mono ((hint x).sub (hint y)).abs (integrable_const _) fun ω' => by
              simpa [add_sub_add_right_eq_sub] using hg_lip (x + h * Xstar ω') (y + h * Xstar ω')
        _ = |x - y| := by simp [Measure.real_def]
    let gh : ℝ → ℝ := fun z => ∫ ω', g (z + h * Xstar ω') ∂μ
    have hgh_cont : Continuous gh := (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
      simpa [Real.dist_eq, NNReal.coe_one, one_mul] using hgh_lip x y).continuous
    have hgh_int : ∀ Z : Ω → ℝ, Integrable Z μ → Integrable (fun ω => gh (Z ω)) μ := fun Z hZ => by
      refine ((integrable_const |gh 0|).add hZ.abs).mono'
        (hgh_cont.measurable.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs]
      have h1 := hgh_lip (Z ω) 0; rw [sub_zero] at h1
      have h2 : |gh (Z ω)| - |gh 0| ≤ |gh (Z ω) - gh 0| := abs_sub_abs_le_abs_sub _ _
      dsimp only [Pi.add_apply]; linarith
    rw [← integral_sub (hgh_int W hW) (hgh_int Xstar hXs_int)]
    calc |∫ ω, (gh (W ω) - gh (Xstar ω)) ∂μ|
        ≤ ∫ ω, |gh (W ω) - gh (Xstar ω)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, |W ω - Xstar ω| ∂μ :=
          integral_mono ((hgh_int W hW).sub (hgh_int Xstar hXs_int)).abs (hW.sub hXs_int).abs
            fun ω => hgh_lip (W ω) (Xstar ω)
  have hne : {r : ℝ | ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
      r = |(∫ ω, g (W ω) ∂μ) - (∫ ω, g (Xstar ω) ∂μ)|}.Nonempty :=
    ⟨0, fun _ => 0, (LipschitzWith.const 0).weaken zero_le_one, by simp⟩
  refine csSup_le hne ?_
  rintro r ⟨g, hg, rfl⟩
  have hg_lip : ∀ x y : ℝ, |g x - g y| ≤ |x - y| := fun x y => by
    simpa [Real.dist_eq, NNReal.coe_one, one_mul] using hg.dist_le_mul x y
  let gh : ℝ → ℝ := fun z => ∫ ω', g (z + h * Xstar ω') ∂μ
  have h_approx : ∀ (Z : Ω → ℝ), Integrable Z μ →
      |(∫ ω, g (Z ω) ∂μ) - (∫ ω, gh (Z ω) ∂μ)| ≤ h * Real.sqrt (2 / Real.pi) := by
    intro Z hZ
    have hpt : ∀ z : ℝ, |g z - gh z| ≤ h * Real.sqrt (2 / Real.pi) := fun z => by
      have hint : Integrable (fun ω' => g (z + h * Xstar ω')) μ := by
        refine ((integrable_const (|g 0| + |z|)).add (hXs_int.abs.const_mul h)).mono'
          ((hg.continuous.measurable.comp_aemeasurable (aemeasurable_const.add (hXstar.aemeasurable.const_mul h))).aestronglyMeasurable)
          (ae_of_all _ fun ω' => ?_)
        rw [Real.norm_eq_abs]
        have h1 := hg_lip (z + h * Xstar ω') 0
        rw [sub_zero] at h1
        have h2 : |g (z + h * Xstar ω')| - |g 0| ≤ |g (z + h * Xstar ω') - g 0| := abs_sub_abs_le_abs_sub _ _
        have h3 : |z + h * Xstar ω'| ≤ |z| + h * |Xstar ω'| := by
          calc |z + h * Xstar ω'| ≤ |z| + |h * Xstar ω'| := abs_add_le _ _
            _ = |z| + h * |Xstar ω'| := by rw [abs_mul, abs_of_pos hh]
        dsimp only [Pi.add_apply]; linarith
      have hg_const : g z = ∫ _ω', g z ∂μ := by simp [Measure.real_def]
      rw [hg_const, ← integral_sub (integrable_const (g z)) hint]
      calc |∫ ω', (g z - g (z + h * Xstar ω')) ∂μ|
          ≤ ∫ ω', |g z - g (z + h * Xstar ω')| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ ω', h * |Xstar ω'| ∂μ :=
            integral_mono ((integrable_const _).sub hint).abs (hXs_int.abs.const_mul h) fun ω' => by
              have := hg_lip z (z + h * Xstar ω')
              simpa [sub_add_cancel_left, abs_neg, abs_mul, abs_of_pos hh] using this
        _ = h * Real.sqrt (2 / Real.pi) := by rw [integral_const_mul, hXs_abs]
    have hgZ_int : Integrable (fun ω => g (Z ω)) μ := by
      refine ((integrable_const |g 0|).add hZ.abs).mono'
        (hg.continuous.measurable.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs]
      have h1 := hg_lip (Z ω) 0; rw [sub_zero] at h1
      have h2 : |g (Z ω)| - |g 0| ≤ |g (Z ω) - g 0| := abs_sub_abs_le_abs_sub _ _
      dsimp only [Pi.add_apply]; linarith
    have hghZ_int : Integrable (fun ω => gh (Z ω)) μ := by
      have hgh_cont : Continuous gh := (gaussConv_lip1_bounds μ Xstar hXstar g hg hh).1.continuous
      refine ((integrable_const (|g 0| + h * Real.sqrt (2 / Real.pi))).add hZ.abs).mono'
        (hgh_cont.measurable.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs]
      have h1 := hpt (Z ω)
      have h2 : |gh (Z ω)| - |g (Z ω)| ≤ |g (Z ω) - gh (Z ω)| := by
        rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
      have h3 := hg_lip (Z ω) 0; rw [sub_zero] at h3
      have h4 : |g (Z ω)| - |g 0| ≤ |g (Z ω) - g 0| := abs_sub_abs_le_abs_sub _ _
      dsimp only [Pi.add_apply]; linarith
    rw [← integral_sub hgZ_int hghZ_int]
    calc |∫ ω, (g (Z ω) - gh (Z ω)) ∂μ|
        ≤ ∫ ω, |g (Z ω) - gh (Z ω)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, h * Real.sqrt (2 / Real.pi) ∂μ :=
          integral_mono (hgZ_int.sub hghZ_int).abs (integrable_const _) fun ω => hpt (Z ω)
      _ = h * Real.sqrt (2 / Real.pi) := by simp [Measure.real_def]
  have h1 := h_approx W hW
  have h2 := h_approx Xstar hXs_int
  have hmem : |(∫ ω, gh (W ω) ∂μ) - (∫ ω, gh (Xstar ω) ∂μ)| ≤
      sSup {r : ℝ | ∃ g : ℝ → ℝ, LipschitzWith 1 g ∧
        r = |(∫ ω, (∫ ω', g (W ω + h * Xstar ω') ∂μ) ∂μ) -
             (∫ ω, (∫ ω', g (Xstar ω + h * Xstar ω') ∂μ) ∂μ)|} :=
    le_csSup hBdd_rhs ⟨g, hg, rfl⟩
  have htri : |(∫ ω, g (W ω) ∂μ) - (∫ ω, g (Xstar ω) ∂μ)| ≤
      |(∫ ω, g (W ω) ∂μ) - (∫ ω, gh (W ω) ∂μ)| +
      |(∫ ω, gh (W ω) ∂μ) - (∫ ω, gh (Xstar ω) ∂μ)| +
      |(∫ ω, gh (Xstar ω) ∂μ) - (∫ ω, g (Xstar ω) ∂μ)| := by
    calc _ ≤ |(∫ ω, g (W ω) ∂μ) - (∫ ω, gh (W ω) ∂μ)| +
            |(∫ ω, gh (W ω) ∂μ) - (∫ ω, g (Xstar ω) ∂μ)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith [abs_sub_le (∫ ω, gh (W ω) ∂μ) (∫ ω, gh (Xstar ω) ∂μ) (∫ ω, g (Xstar ω) ∂μ)]
  rw [abs_sub_comm (∫ ω, gh (Xstar ω) ∂μ)] at htri
  linarith

end Papers.Y2026RandomRotarTrotter
