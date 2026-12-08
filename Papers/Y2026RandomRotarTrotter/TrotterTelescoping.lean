import Papers.Y2026RandomRotarTrotter.IBPTrotter

/-!
# Stage 2B Proofs: Theorem 1 Quantitative `d_T` Bounds (`TrotterTelescoping.lean`)

Proves:
1. Trotter operator regularity (`IsCBr r f → IsCBr r (T_Z f)`), derivative commutation
   (`iteratedDeriv k (T_Z f) = T_Z (iteratedDeriv k f)`), and `supNorm`/`modCont` contractions.
2. Semigroup composition `T_{U + V} f = T_U (T_V f)` for independent `U, V`.
3. Law of normalized Gaussian sum `S_m^* / B_m ~ N(0, 1)` via `gaussianReal_add_gaussianReal_of_indepFun`.
4. Deterministic operator telescoping on `C_B^2` and `C_B^3` (without assuming independence between
   `X` and `X^*`).
5. Random-index conditioning on `{ν_n = m}` yielding all three quantitative `d_T` bounds in Theorem 1,
   plus `𝔼[W_n^2] = 1` for tightness.
-/

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

namespace Papers.Y2026RandomRotarTrotter

/-! ### 1. Trotter operator regularity, derivative commutation, and contractions -/

/-- If `f` is bounded and continuous, then `trotterOp μ Z f` is bounded with the same constant. -/
lemma trotterOp_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : Ω → ℝ) {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : ℝ, |f x| ≤ C) (t : ℝ) :
    |trotterOp μ Z f t| ≤ C := by
  by_cases hint : Integrable (fun ω => f (t + Z ω)) μ
  · rw [trotterOp]
    calc |∫ ω, f (t + Z ω) ∂μ|
        ≤ ∫ ω, |f (t + Z ω)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, C ∂μ := integral_mono hint.abs (integrable_const C) fun ω => hf _
      _ = C := by simp [Measure.real_def]
  · rw [trotterOp, integral_undef hint, abs_zero]; exact hC

/-- `supNorm (trotterOp μ Z f) ≤ supNorm f` for any bounded function `f`. -/
lemma trotterOp_supNorm_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : Ω → ℝ) {f : ℝ → ℝ}
    (hf : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) :
    supNorm (trotterOp μ Z f) ≤ supNorm f := by
  rcases hf with ⟨C, hC⟩
  have hBdd : BddAbove (range fun x : ℝ => |f x|) := ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩
  have hsup_nn : 0 ≤ supNorm f := le_trans (abs_nonneg _) (le_ciSup hBdd 0)
  exact ciSup_le fun t => trotterOp_abs_le μ Z hsup_nn (fun x => le_ciSup hBdd x) t

/-- `trotterOp μ Z` preserves `IsBoundedUniformContinuous`. -/
lemma trotterOp_isBUC {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : Ω → ℝ) (hZm : Measurable Z)
    {f : ℝ → ℝ} (hf : IsBoundedUniformContinuous f) :
    IsBoundedUniformContinuous (trotterOp μ Z f) := by
  obtain ⟨huc, C, hC⟩ := hf
  have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hint : ∀ t : ℝ, Integrable (fun ω => f (t + Z ω)) μ := fun t =>
    Integrable.of_bound
      ((huc.continuous.measurable.comp (measurable_const.add hZm)).aestronglyMeasurable)
      C (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _)
  refine ⟨?_, C, fun t => trotterOp_abs_le μ Z hC_nn hC t⟩
  rw [Metric.uniformContinuous_iff] at huc ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := huc (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun a b hab => ?_⟩
  rw [Real.dist_eq, trotterOp, trotterOp, ← integral_sub (hint a) (hint b)]
  calc |∫ ω, (f (a + Z ω) - f (b + Z ω)) ∂μ|
      ≤ ∫ ω, |f (a + Z ω) - f (b + Z ω)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ω, (ε / 2) ∂μ := by
        refine integral_mono ((hint a).sub (hint b)).abs (integrable_const (ε / 2)) fun ω => ?_
        have hd : dist (a + Z ω) (b + Z ω) < δ := by
          simpa [Real.dist_eq] using hab
        exact le_of_lt (by simpa [Real.dist_eq] using hδ_uc hd)
    _ = ε / 2 := by simp [Measure.real_def]
    _ < ε := by linarith

/-- `modCont (trotterOp μ Z f) ε ≤ modCont f ε` for bounded continuous `f`. -/
lemma trotterOp_modCont_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : Ω → ℝ) (hZm : Measurable Z)
    {f : ℝ → ℝ} (hf : IsBoundedUniformContinuous f) {ε : ℝ} (hε : 0 < ε) :
    modCont (trotterOp μ Z f) ε ≤ modCont f ε := by
  obtain ⟨huc, C, hC⟩ := hf
  have hint : ∀ t : ℝ, Integrable (fun ω => f (t + Z ω)) μ := fun t =>
    Integrable.of_bound
      ((huc.continuous.measurable.comp (measurable_const.add hZm)).aestronglyMeasurable)
      C (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _)
  have hBdd : BddAbove {r : ℝ | ∃ u v : ℝ, |u - v| ≤ ε ∧ r = |f u - f v|} := by
    refine ⟨2 * C, ?_⟩
    rintro r ⟨u, v, _, rfl⟩
    calc |f u - f v| ≤ |f u| + |f v| := abs_sub _ _
      _ ≤ C + C := add_le_add (hC u) (hC v)
      _ = 2 * C := by ring
  have hne : {r : ℝ | ∃ u v : ℝ, |u - v| ≤ ε ∧
      r = |trotterOp μ Z f u - trotterOp μ Z f v|}.Nonempty :=
    ⟨0, 0, 0, by simp [hε.le], by simp⟩
  refine csSup_le hne ?_
  rintro r ⟨u, v, huv, rfl⟩
  rw [trotterOp, trotterOp, ← integral_sub (hint u) (hint v)]
  calc |∫ ω, (f (u + Z ω) - f (v + Z ω)) ∂μ|
      ≤ ∫ ω, |f (u + Z ω) - f (v + Z ω)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ω, modCont f ε ∂μ := by
        refine integral_mono ((hint u).sub (hint v)).abs (integrable_const _) fun ω => ?_
        refine le_csSup hBdd ⟨u + Z ω, v + Z ω, ?_, rfl⟩
        simpa [add_sub_add_right_eq_sub] using huv
    _ = modCont f ε := by simp [Measure.real_def]

/-- Differentiation under the integral sign for `trotterOp μ Z g` when `g` has bounded continuous
derivative. -/
lemma trotterOp_hasDerivAt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : Ω → ℝ) (hZm : Measurable Z)
    {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g) (hg'_cont : Continuous (deriv g))
    (hg'_bd : ∃ C : ℝ, ∀ x : ℝ, |deriv g x| ≤ C)
    (hg_bd : ∃ C0 : ℝ, ∀ x : ℝ, |g x| ≤ C0) (t : ℝ) :
    HasDerivAt (trotterOp μ Z g) (trotterOp μ Z (deriv g) t) t := by
  obtain ⟨C, hC⟩ := hg'_bd
  obtain ⟨C0, hC0⟩ := hg_bd
  have hF_meas : ∀ᶠ x in 𝓝 t, AEStronglyMeasurable (fun ω => g (x + Z ω)) μ :=
    Eventually.of_forall fun x =>
      (hg_diff.continuous.measurable.comp (measurable_const.add hZm)).aestronglyMeasurable
  have hF_int : Integrable (fun ω => g (t + Z ω)) μ :=
    Integrable.of_bound
      ((hg_diff.continuous.measurable.comp (measurable_const.add hZm)).aestronglyMeasurable)
      C0 (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC0 _)
  have hF'_meas : AEStronglyMeasurable (fun ω => deriv g (t + Z ω)) μ :=
    (hg'_cont.measurable.comp (measurable_const.add hZm)).aestronglyMeasurable
  have h_bound : ∀ᵐ ω ∂μ, ∀ x ∈ Metric.ball t 1, ‖deriv g (x + Z ω)‖ ≤ C :=
    ae_of_all _ fun ω x _ => by rw [Real.norm_eq_abs]; exact hC _
  have h_deriv : ∀ᵐ ω ∂μ, ∀ x ∈ Metric.ball t 1,
      HasDerivAt (fun y => g (y + Z ω)) (deriv g (x + Z ω)) x :=
    ae_of_all _ fun ω x _ => by
      have hlin : HasDerivAt (fun y : ℝ => y + Z ω) 1 x :=
        ((hasDerivAt_id x).add_const (Z ω))
      exact ((hg_diff (x + Z ω)).hasDerivAt.comp x hlin).congr_deriv (mul_one _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
    hF_meas hF_int hF'_meas h_bound (integrable_const C) h_deriv).2

/-- `trotterOp μ Z` commutes with `iteratedDeriv k` and preserves `IsCBr r`. -/
lemma trotterOp_isCBr_and_iteratedDeriv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : Ω → ℝ) (hZm : Measurable Z) :
    ∀ (r : ℕ) (f : ℝ → ℝ), IsCBr r f →
      IsCBr r (trotterOp μ Z f) ∧
      ∀ k : ℕ, k ≤ r → iteratedDeriv k (trotterOp μ Z f) = trotterOp μ Z (iteratedDeriv k f) := by
  intro r
  induction r with
  | zero =>
    intro f hf
    have hbuc : IsBoundedUniformContinuous (trotterOp μ Z f) :=
      trotterOp_isBUC μ Z hZm (by simpa [iteratedDeriv_zero] using hf.2 0 le_rfl)
    refine ⟨⟨contDiff_zero.mpr hbuc.1.continuous, fun k hk => ?_⟩, fun k hk => ?_⟩
    · have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0; simpa [iteratedDeriv_zero] using hbuc
    · have hk0 : k = 0 := Nat.le_zero.mp hk
      subst hk0; simp [iteratedDeriv_zero]
  | succ r ih =>
    intro f hf
    have hf_r : IsCBr r f := ⟨hf.1.of_le (by norm_cast; omega), fun k hk => hf.2 k (by omega)⟩
    have hf'_r : IsCBr r (deriv f) := by
      have hcd : ContDiff ℝ r (deriv f) := by
        have h1 : ContDiff ℝ ((r : ℕ) + 1 : WithTop ℕ∞) f := by
          simpa [Nat.cast_add, Nat.cast_one] using hf.1
        exact (contDiff_succ_iff_deriv.mp h1).2.2
      refine ⟨hcd, fun k hk => ?_⟩
      have hEq : iteratedDeriv k (deriv f) = iteratedDeriv (k + 1) f := by
        rw [iteratedDeriv_succ']
      rw [hEq]
      exact hf.2 (k + 1) (by omega)
    have h_deriv_eq : deriv (trotterOp μ Z f) = trotterOp μ Z (deriv f) := by
      ext t
      have hdiff : Differentiable ℝ f := hf.1.differentiable (by norm_cast)
      have hcont' : Continuous (deriv f) := hf'_r.1.continuous
      have hbd' : ∃ C : ℝ, ∀ x : ℝ, |deriv f x| ≤ C := by
        simpa [iteratedDeriv_one] using (hf.2 1 (by omega)).2
      have hbd0 : ∃ C0 : ℝ, ∀ x : ℝ, |f x| ≤ C0 := by
        simpa [iteratedDeriv_zero] using (hf.2 0 (by omega)).2
      exact (trotterOp_hasDerivAt μ Z hZm hdiff hcont' hbd' hbd0 t).deriv
    have hdiff_Tf : Differentiable ℝ (trotterOp μ Z f) := by
      intro t
      have hdiff : Differentiable ℝ f := hf.1.differentiable (by norm_cast)
      have hcont' : Continuous (deriv f) := hf'_r.1.continuous
      have hbd' : ∃ C : ℝ, ∀ x : ℝ, |deriv f x| ≤ C := by
        simpa [iteratedDeriv_one] using (hf.2 1 (by omega)).2
      have hbd0 : ∃ C0 : ℝ, ∀ x : ℝ, |f x| ≤ C0 := by
        simpa [iteratedDeriv_zero] using (hf.2 0 (by omega)).2
      exact (trotterOp_hasDerivAt μ Z hZm hdiff hcont' hbd' hbd0 t).differentiableAt
    obtain ⟨hTf'_cbr, hTf'_id⟩ := ih (deriv f) hf'_r
    have hcd_succ : ContDiff ℝ (r + 1 : ℕ) (trotterOp μ Z f) := by
      have h1 : ContDiff ℝ ((r : ℕ) + 1 : WithTop ℕ∞) (trotterOp μ Z f) := by
        rw [contDiff_succ_iff_deriv]
        refine ⟨hdiff_Tf, by simp, ?_⟩
        rw [h_deriv_eq]
        exact hTf'_cbr.1
      simpa [Nat.cast_add, Nat.cast_one] using h1
    have h_iter : ∀ k : ℕ, k ≤ r + 1 →
        iteratedDeriv k (trotterOp μ Z f) = trotterOp μ Z (iteratedDeriv k f) := by
      intro k hk
      cases k with
      | zero => simp [iteratedDeriv_zero]
      | succ j =>
        rw [iteratedDeriv_succ', h_deriv_eq, hTf'_id j (by omega), iteratedDeriv_succ']
    refine ⟨⟨hcd_succ, fun k hk => ?_⟩, h_iter⟩
    rw [h_iter k hk]
    exact trotterOp_isBUC μ Z hZm (hf.2 k hk)

/-- `trotterOp` depends only on the law of `Z`. -/
lemma trotterOp_eq_of_map_eq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {Z₁ Z₂ : Ω → ℝ} (hZ₁ : AEMeasurable Z₁ μ) (hZ₂ : AEMeasurable Z₂ μ)
    (hlaw : μ.map Z₁ = μ.map Z₂) {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    trotterOp μ Z₁ f t = trotterOp μ Z₂ f t := by
  have hcont : Continuous (fun z : ℝ => f (t + z)) := hf.comp (continuous_const.add continuous_id)
  rw [trotterOp, trotterOp,
    ← integral_map hZ₁ hcont.aestronglyMeasurable,
    ← integral_map hZ₂ hcont.aestronglyMeasurable, hlaw]

/-- Semigroup property `T_{U + V} f = T_U (T_V f)` for independent `U, V` and bounded continuous `f`. -/
lemma trotterOp_add_indep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {U V : Ω → ℝ} (hUm : Measurable U) (hVm : Measurable V)
    (hind : ProbabilityTheory.IndepFun U V μ)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_bd : ∃ C : ℝ, ∀ x : ℝ, |f x| ≤ C) (t : ℝ) :
    trotterOp μ (fun ω => U ω + V ω) f t = trotterOp μ U (trotterOp μ V f) t := by
  obtain ⟨C, hC⟩ := hf_bd
  have hmap : μ.map (fun ω => (U ω, V ω)) = (μ.map U).prod (μ.map V) :=
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hUm.aemeasurable hVm.aemeasurable).mp hind
  have hF_cont : Continuous (fun p : ℝ × ℝ => f (t + (p.1 + p.2))) :=
    hf_cont.comp (continuous_const.add (continuous_fst.add continuous_snd))
  have : IsProbabilityMeasure (μ.map U) :=
    ⟨by rw [Measure.map_apply hUm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (μ.map V) :=
    ⟨by rw [Measure.map_apply hVm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hF_int : Integrable (fun p : ℝ × ℝ => f (t + (p.1 + p.2))) ((μ.map U).prod (μ.map V)) :=
    Integrable.of_bound hF_cont.aestronglyMeasurable C
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hC _)
  have h1 : trotterOp μ (fun ω => U ω + V ω) f t =
      ∫ p : ℝ × ℝ, f (t + (p.1 + p.2)) ∂(μ.map (fun ω => (U ω, V ω))) :=
    (integral_map (hUm.prodMk hVm).aemeasurable hF_cont.aestronglyMeasurable).symm
  rw [h1, hmap, integral_prod _ hF_int]
  have hinner : ∀ u : ℝ, ∫ v : ℝ, f (t + (u + v)) ∂(μ.map V) = trotterOp μ V f (t + u) := fun u => by
    have hc : Continuous (fun v : ℝ => f ((t + u) + v)) :=
      hf_cont.comp (continuous_const.add continuous_id)
    simp_rw [← add_assoc t u]
    exact integral_map hVm.aemeasurable hc.aestronglyMeasurable
  simp_rw [hinner]
  have hTv_cont : Continuous (fun u : ℝ => trotterOp μ V f (t + u)) := by
    have hcont : Continuous (trotterOp μ V f) := by
      -- continuity by DCT
      refine continuous_iff_continuousAt.mpr fun x₀ => ?_
      refine continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ (integrable_const C) ?_
      · exact Eventually.of_forall fun x =>
          (hf_cont.measurable.comp (measurable_const.add hVm)).aestronglyMeasurable
      · exact Eventually.of_forall fun x => ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs]; exact hC _
      · exact ae_of_all _ fun ω =>
          (hf_cont.comp (continuous_id.add continuous_const)).continuousAt
    exact hcont.comp (continuous_const.add continuous_id)
  exact integral_map hUm.aemeasurable hTv_cont.aestronglyMeasurable

/-! ### 2. Law of normalized Gaussian sum and deterministic telescoping -/

/-- `S_m^* / B_m` has law `N(0, 1)` under `RotarSetup` for every `m ≥ 1`. -/
lemma partialSum_Xstar_hasLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : RotarSetup Ω μ) (m : ℕ) (hm : 1 ≤ m) :
    ProbabilityTheory.HasLaw (fun ω => partialSum S.XstarSeq m ω / stdSum S.σSq m)
      (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)) μ := by
  -- First prove by induction on k ≥ 1 that partialSum S.XstarSeq k ~ N(0, varianceSum S.σSq k)
  have hsum_law : ∀ k : ℕ, 1 ≤ k →
      ProbabilityTheory.HasLaw (partialSum S.XstarSeq k)
        (ProbabilityTheory.gaussianReal 0 (Real.toNNReal (varianceSum S.σSq k))) μ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      have h1 : partialSum S.XstarSeq 1 = S.XstarSeq 1 := by
        ext ω; simp [partialSum]
      have hv1 : varianceSum S.σSq 1 = S.σSq 1 := by simp [varianceSum]
      rw [h1, hv1]
      exact S.XstarSeq_law 1 le_rfl
    | succ k hk ih =>
      have hsplit : partialSum S.XstarSeq (k + 1) =
          partialSum S.XstarSeq k + S.XstarSeq (k + 1) := by
        ext ω
        simp only [partialSum, Pi.add_apply]
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), add_comm]
      have hvsplit : varianceSum S.σSq (k + 1) = varianceSum S.σSq k + S.σSq (k + 1) := by
        simp only [varianceSum]
        rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp), add_comm]
      have hind : ProbabilityTheory.IndepFun (partialSum S.XstarSeq k) (S.XstarSeq (k + 1)) μ := by
        have hdisj : Disjoint (Finset.Icc 1 k) ({k + 1} : Finset ℕ) := by
          rw [Finset.disjoint_singleton_right]; simp
        have h1 := S.XstarSeq_indep.indepFun_finset (Finset.Icc 1 k) {k + 1} hdisj S.XstarSeq_measurable
        let φ₁ : (Finset.Icc 1 k → ℝ) → ℝ := fun g => ∑ j : Finset.Icc 1 k, g j
        let φ₂ : (({k + 1} : Finset ℕ) → ℝ) → ℝ := fun g => g ⟨k + 1, Finset.mem_singleton_self _⟩
        have hφ₁ : Measurable φ₁ := Finset.measurable_sum _ fun j _ => measurable_pi_apply j
        have hφ₂ : Measurable φ₂ := measurable_pi_apply _
        have hcomp := h1.comp hφ₁ hφ₂
        have heq1 : φ₁ ∘ (fun ω (j : Finset.Icc 1 k) => S.XstarSeq j ω) = partialSum S.XstarSeq k := by
          ext ω; exact Finset.sum_attach (Finset.Icc 1 k) (fun j => S.XstarSeq j ω)
        have heq2 : φ₂ ∘ (fun ω (j : ({k + 1} : Finset ℕ)) => S.XstarSeq j ω) = S.XstarSeq (k + 1) := by
          ext ω; simp [φ₂]
        rwa [heq1, heq2] at hcomp
      have hmap := ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun hind ih
        (S.XstarSeq_law (k + 1) (by omega))
      have hvk_nn : 0 ≤ varianceSum S.σSq k :=
        Finset.sum_nonneg fun j hj => (S.X_var_pos j (Finset.mem_Icc.mp hj).1).le
      have hvk1_nn : 0 ≤ S.σSq (k + 1) := (S.X_var_pos (k + 1) (by omega)).le
      have hnn_eq : Real.toNNReal (varianceSum S.σSq k) + Real.toNNReal (S.σSq (k + 1)) =
          Real.toNNReal (varianceSum S.σSq (k + 1)) := by
        rw [hvsplit, Real.toNNReal_add hvk_nn hvk1_nn]
      rw [hsplit]
      refine ⟨(ih.aemeasurable.add (S.XstarSeq_measurable (k + 1)).aemeasurable), ?_⟩
      change μ.map (partialSum S.XstarSeq k + S.XstarSeq (k + 1)) = _
      rw [hmap, add_zero]
      exact congrArg (ProbabilityTheory.gaussianReal 0) hnn_eq
  have hBm2_pos : 0 < varianceSum S.σSq m :=
    Finset.sum_pos (fun j hj => S.X_var_pos j (Finset.mem_Icc.mp hj).1)
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
  have hdiv := ProbabilityTheory.gaussianReal_div_const (hsum_law m hm) (stdSum S.σSq m)
  have h1 : Real.toNNReal (varianceSum S.σSq m) / NNReal.mk (stdSum S.σSq m ^ 2) (sq_nonneg _) = (1 : ℝ≥0) := by
    apply NNReal.eq
    change ((Real.toNNReal (varianceSum S.σSq m) : ℝ) / (stdSum S.σSq m ^ 2)) = 1
    rw [Real.coe_toNNReal _ hBm2_pos.le, stdSum, Real.sq_sqrt hBm2_pos.le]
    exact div_self hBm2_pos.ne'
  rw [zero_div, h1] at hdiv
  exact hdiv

/-- Fold of Trotter operators `T_{Z_1} ∘ ⋯ ∘ T_{Z_k} f` over `j ∈ 1..k`. -/
def trotterFold {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Z : ℕ → Ω → ℝ) : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | k + 1, f => trotterFold μ Z k (trotterOp μ (Z (k + 1)) f)

/-- `trotterFold` equals `trotterOp` of the partial sum when `Z` is an independent family. -/
lemma trotterFold_eq_trotterOp_partialSum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ) (hZm : ∀ j, Measurable (Z j))
    (hZind : ProbabilityTheory.iIndepFun Z μ) :
    ∀ (k : ℕ) (f : ℝ → ℝ), IsBoundedUniformContinuous f →
      trotterFold μ Z k f = trotterOp μ (partialSum Z k) f := by
  intro k
  induction k with
  | zero =>
    intro f hf
    ext t
    simp only [trotterFold, partialSum, Finset.Icc_eq_empty (by norm_num : ¬ (1 ≤ 0)),
      Finset.sum_empty, trotterOp, add_zero, integral_const, smul_eq_mul, Measure.real_def,
      measure_univ, ENNReal.toReal_one, one_mul]
  | succ k ih =>
    intro f hf
    rw [trotterFold, ih (trotterOp μ (Z (k + 1)) f) (trotterOp_isBUC μ (Z (k + 1)) (hZm (k + 1)) hf)]
    have hsplit : partialSum Z (k + 1) = fun ω => partialSum Z k ω + Z (k + 1) ω := by
      ext ω; simp only [partialSum]
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), add_comm]
    have hPm : Measurable (partialSum Z k) :=
      Finset.measurable_sum _ fun j _ => hZm j
    have hind : ProbabilityTheory.IndepFun (partialSum Z k) (Z (k + 1)) μ := by
      have hdisj : Disjoint (Finset.Icc 1 k) ({k + 1} : Finset ℕ) := by
        rw [Finset.disjoint_singleton_right]; simp
      have h1 := hZind.indepFun_finset (Finset.Icc 1 k) {k + 1} hdisj hZm
      let φ₁ : (Finset.Icc 1 k → ℝ) → ℝ := fun g => ∑ j : Finset.Icc 1 k, g j
      let φ₂ : (({k + 1} : Finset ℕ) → ℝ) → ℝ := fun g => g ⟨k + 1, Finset.mem_singleton_self _⟩
      have hcomp := h1.comp
        (Finset.measurable_sum Finset.univ fun j _ => measurable_pi_apply j)
        (measurable_pi_apply ⟨k + 1, Finset.mem_singleton_self _⟩)
      have heq1 : φ₁ ∘ (fun ω (j : Finset.Icc 1 k) => Z j ω) = partialSum Z k := by
        ext ω; exact Finset.sum_attach (Finset.Icc 1 k) (fun j => Z j ω)
      have heq2 : φ₂ ∘ (fun ω (j : ({k + 1} : Finset ℕ)) => Z j ω) = Z (k + 1) := by
        ext ω; simp [φ₂]
      rwa [heq1, heq2] at hcomp
    ext t
    rw [hsplit]
    exact (trotterOp_add_indep μ hPm (hZm (k + 1)) hind hf.1.continuous hf.2 t).symm

/-- `trotterFold` preserves `IsCBr r` and does not increase `supNorm` of derivatives or `modCont`. -/
lemma trotterFold_isCBr_and_norms {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ) (hZm : ∀ j, Measurable (Z j)) :
    ∀ (k r : ℕ) (f : ℝ → ℝ), IsCBr r f →
      IsCBr r (trotterFold μ Z k f) ∧
      (∀ i : ℕ, i ≤ r → supNorm (iteratedDeriv i (trotterFold μ Z k f)) ≤ supNorm (iteratedDeriv i f)) ∧
      (∀ i : ℕ, i ≤ r → ∀ ε : ℝ, 0 < ε →
        modCont (iteratedDeriv i (trotterFold μ Z k f)) ε ≤ modCont (iteratedDeriv i f) ε) := by
  intro k
  induction k with
  | zero =>
    intro r f hf
    exact ⟨hf, fun _ _ => le_rfl, fun _ _ _ _ => le_rfl⟩
  | succ k ih =>
    intro r f hf
    have hstep := trotterOp_isCBr_and_iteratedDeriv μ (Z (k + 1)) (hZm (k + 1)) r f hf
    obtain ⟨hfold_cbr, hfold_sup, hfold_mod⟩ := ih r (trotterOp μ (Z (k + 1)) f) hstep.1
    refine ⟨hfold_cbr, fun i hi => ?_, fun i hi ε hε => ?_⟩
    · refine (hfold_sup i hi).trans ?_
      rw [hstep.2 i hi]
      exact trotterOp_supNorm_le μ (Z (k + 1)) (hf.2 i hi).2
    · refine (hfold_mod i hi ε hε).trans ?_
      rw [hstep.2 i hi]
      exact trotterOp_modCont_le μ (Z (k + 1)) (hZm (k + 1)) (hf.2 i hi) hε

/-- `supNorm` contraction of `trotterFold` on a difference of two bounded functions. -/
lemma trotterFold_sub_abs_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (Z : ℕ → Ω → ℝ) (hZm : ∀ j, Measurable (Z j)) :
    ∀ (k : ℕ) {f g : ℝ → ℝ} {B : ℝ}, 0 ≤ B →
      IsBoundedUniformContinuous f → IsBoundedUniformContinuous g →
      (∀ x : ℝ, |f x - g x| ≤ B) →
      ∀ t : ℝ, |trotterFold μ Z k f t - trotterFold μ Z k g t| ≤ B := by
  intro k
  induction k with
  | zero =>
    intro f g B _ _ _ hfg t; exact hfg t
  | succ k ih =>
    intro f g B hB hf hg hfg t
    refine ih hB (trotterOp_isBUC μ (Z (k + 1)) (hZm (k + 1)) hf)
      (trotterOp_isBUC μ (Z (k + 1)) (hZm (k + 1)) hg) ?_ t
    intro x
    have hf_int : Integrable (fun ω => f (x + Z (k + 1) ω)) μ :=
      Integrable.of_bound
        ((hf.1.continuous.measurable.comp (measurable_const.add (hZm (k + 1)))).aestronglyMeasurable)
        hf.2.choose (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hf.2.choose_spec _)
    have hg_int : Integrable (fun ω => g (x + Z (k + 1) ω)) μ :=
      Integrable.of_bound
        ((hg.1.continuous.measurable.comp (measurable_const.add (hZm (k + 1)))).aestronglyMeasurable)
        hg.2.choose (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hg.2.choose_spec _)
    rw [trotterOp, trotterOp, ← integral_sub hf_int hg_int]
    calc |∫ ω, (f (x + Z (k + 1) ω) - g (x + Z (k + 1) ω)) ∂μ|
        ≤ ∫ ω, |f (x + Z (k + 1) ω) - g (x + Z (k + 1) ω)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, B ∂μ := integral_mono (hf_int.sub hg_int).abs (integrable_const B) fun ω => hfg _
      _ = B := by simp [Measure.real_def]

/-! ### 3. General telescoping (generalized over `f` for clean induction) -/

/-- Generalized telescoping bound: for any `m : ℕ` and any `g` dominated by `f` in `C_B^r` seminorms. -/
lemma trotterFold_telescoping_gen {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U V : ℕ → Ω → ℝ)
    (hUm : ∀ j, Measurable (U j)) (hVm : ∀ j, Measurable (V j))
    (r : ℕ) {f : ℝ → ℝ} (c : ℕ → ℝ) (hc_nn : ∀ j, 0 ≤ c j)
    (hstep : ∀ j : ℕ, 1 ≤ j → ∀ g : ℝ → ℝ, IsCBr r g →
      (∀ i ≤ r, supNorm (iteratedDeriv i g) ≤ supNorm (iteratedDeriv i f)) →
      (∀ i ≤ r, ∀ ε > 0, modCont (iteratedDeriv i g) ε ≤ modCont (iteratedDeriv i f) ε) →
      ∀ x : ℝ, |trotterOp μ (U j) g x - trotterOp μ (V j) g x| ≤ c j) :
    ∀ (m : ℕ) (g : ℝ → ℝ), IsCBr r g →
      (∀ i ≤ r, supNorm (iteratedDeriv i g) ≤ supNorm (iteratedDeriv i f)) →
      (∀ i ≤ r, ∀ ε > 0, modCont (iteratedDeriv i g) ε ≤ modCont (iteratedDeriv i f) ε) →
      ∀ t : ℝ, |trotterFold μ U m g t - trotterFold μ V m g t| ≤ ∑ j ∈ Finset.Icc 1 m, c j := by
  intro m
  induction m with
  | zero =>
    intro g _ _ _ t; simp [trotterFold]
  | succ m ih =>
    intro g hg hgsup hgmod t
    have hsum_split : ∑ j ∈ Finset.Icc 1 (m + 1), c j =
        (∑ j ∈ Finset.Icc 1 m, c j) + c (m + 1) := by
      rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), add_comm]
    rw [hsum_split, trotterFold, trotterFold]
    have hV_step := trotterOp_isCBr_and_iteratedDeriv μ (V (m + 1)) (hVm (m + 1)) r g hg
    have hU_step := trotterOp_isCBr_and_iteratedDeriv μ (U (m + 1)) (hUm (m + 1)) r g hg
    have h1 : |trotterFold μ U m (trotterOp μ (U (m + 1)) g) t -
        trotterFold μ U m (trotterOp μ (V (m + 1)) g) t| ≤ c (m + 1) := by
      refine trotterFold_sub_abs_le μ U hUm m (hc_nn (m + 1))
        (by simpa [iteratedDeriv_zero] using hU_step.1.2 0 (Nat.zero_le r))
        (by simpa [iteratedDeriv_zero] using hV_step.1.2 0 (Nat.zero_le r))
        (hstep (m + 1) (by omega) g hg hgsup hgmod) t
    have h2 : |trotterFold μ U m (trotterOp μ (V (m + 1)) g) t -
        trotterFold μ V m (trotterOp μ (V (m + 1)) g) t| ≤ ∑ j ∈ Finset.Icc 1 m, c j := by
      refine ih (trotterOp μ (V (m + 1)) g) hV_step.1 (fun i hi => ?_) (fun i hi ε hε => ?_) t
      · rw [hV_step.2 i hi]
        exact (trotterOp_supNorm_le μ (V (m + 1)) (hg.2 i hi).2).trans (hgsup i hi)
      · rw [hV_step.2 i hi]
        exact (trotterOp_modCont_le μ (V (m + 1)) (hVm (m + 1)) (hg.2 i hi) hε).trans
          (hgmod i hi ε hε)
    have htri : |trotterFold μ U m (trotterOp μ (U (m + 1)) g) t -
        trotterFold μ V m (trotterOp μ (V (m + 1)) g) t| ≤
        |trotterFold μ U m (trotterOp μ (U (m + 1)) g) t -
          trotterFold μ U m (trotterOp μ (V (m + 1)) g) t| +
        |trotterFold μ U m (trotterOp μ (V (m + 1)) g) t -
          trotterFold μ V m (trotterOp μ (V (m + 1)) g) t| :=
      abs_sub_le _ _ _
    linarith

/-! ### 4. Conditioning on `{ν_n = m}` and quantitative bounds of Theorem 1 -/

/-- Measurability of a random-index function `ω ↦ F (ν ω) ω` when `ν : Ω → ℕ` is measurable
and each `F m : Ω → ℝ` is measurable. -/
lemma measurable_nat_indexed {Ω : Type*} [MeasurableSpace Ω]
    {ν : Ω → ℕ} (hν : Measurable ν) {F : ℕ → Ω → ℝ} (hF : ∀ m, Measurable (F m)) :
    Measurable (fun ω => F (ν ω) ω) := by
  intro s hs
  have hpre : (fun ω => F (ν ω) ω) ⁻¹' s = ⋃ m : ℕ, ({ω | ν ω = m} ∩ F m ⁻¹' s) := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h => ⟨ν ω, rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun m => (hν (measurableSet_singleton m)).inter (hF m hs)

/-- Conditioning a bounded function of `(ν n, X)` on the countable partition `{ν n = m}`. -/
lemma integral_randomSum_eq_tsum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : RotarSetup Ω μ) (n : ℕ)
    {φ : ℝ → ℝ} (hφ_cont : Continuous φ) (hφ_bd : ∃ C : ℝ, ∀ x : ℝ, |φ x| ≤ C) :
    let W := normalizedRandomSum S.X S.σSq (S.ν n)
    ∫ ω, φ (W ω) ∂μ =
      ∑' m : ℕ, (μ {ω | S.ν n ω = m}).toReal *
        ∫ ω, φ (partialSum S.X m ω / stdSum S.σSq m) ∂μ := by
  intro W
  obtain ⟨C, hC⟩ := hφ_bd
  have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
  have hWm : Measurable W :=
    measurable_nat_indexed (S.ν_measurable n)
      (F := fun m ω => partialSum S.X m ω / stdSum S.σSq m) fun m =>
        (Finset.measurable_sum (Finset.Icc 1 m) fun j _ => S.X_measurable j).div_const (stdSum S.σSq m)
  have hφW_int : Integrable (fun ω => φ (W ω)) μ :=
    Integrable.of_bound ((hφ_cont.measurable.comp hWm).aestronglyMeasurable) C
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hC _)
  let E : ℕ → Set Ω := fun m => {ω | S.ν n ω = m}
  have hEm : ∀ m, MeasurableSet (E m) := fun m =>
    (S.ν_measurable n) (measurableSet_singleton m)
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro m₁ m₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2; exact hne (h1.symm.trans h2)
  have hunion : (⋃ m : ℕ, E m) = univ := by
    ext ω; simp [E]
  have htsum := integral_iUnion hEm hdisj hφW_int.integrableOn
  rw [hunion, setIntegral_univ] at htsum
  rw [htsum]
  congr 1; ext m
  have h_eq_on : ∫ ω in E m, φ (W ω) ∂μ =
      ∫ ω in E m, φ (partialSum S.X m ω / stdSum S.σSq m) ∂μ := by
    refine setIntegral_congr_fun (hEm m) fun ω hω => ?_
    have hν : S.ν n ω = m := hω
    simp [W, normalizedRandomSum, randomSum, randomStdSum, hν]
  rw [h_eq_on, ← integral_indicator (hEm m)]
  -- Independence of 1_{ν n = m} and φ(partialSum S.X m / stdSum S.σSq m)
  let g₁ : ℕ → ℝ := Set.indicator {m} (fun _ => (1 : ℝ))
  let g₂ : (ℕ → ℝ) → ℝ := fun x => φ ((∑ j ∈ Finset.Icc 1 m, x j) / stdSum S.σSq m)
  have hg₁m : Measurable g₁ := measurable_of_countable g₁
  have hg₂m : Measurable g₂ := hφ_cont.measurable.comp
    ((Finset.measurable_sum _ fun j _ => measurable_pi_apply j).div_const _)
  have hind : ProbabilityTheory.IndepFun (g₁ ∘ S.ν n) (g₂ ∘ fun ω j => S.X j ω) μ :=
    (S.ν_indep_X n).comp hg₁m hg₂m
  have hmul_eq : Set.indicator (E m) (fun ω => φ (partialSum S.X m ω / stdSum S.σSq m)) =
      (g₁ ∘ S.ν n) * (g₂ ∘ fun ω j => S.X j ω) := by
    ext ω
    by_cases hω : ω ∈ E m
    · have hν : S.ν n ω = m := hω
      simp [Set.indicator_of_mem hω, g₁, g₂, hν, partialSum]
    · have hν : S.ν n ω ≠ m := hω
      simp [Set.indicator_of_notMem hω, g₁, g₂, hν]
  rw [hmul_eq, hind.integral_mul_eq_mul_integral
    (hg₁m.comp (S.ν_measurable n)).aestronglyMeasurable
    (hg₂m.comp (measurable_pi_iff.mpr S.X_measurable)).aestronglyMeasurable]
  have h1 : (g₁ ∘ S.ν n) = Set.indicator (E m) (fun _ => (1 : ℝ)) := by
    ext ω
    by_cases hω : ω ∈ E m
    · rw [Set.indicator_of_mem hω]; dsimp [g₁]; exact Set.indicator_of_mem (show S.ν n ω ∈ ({m} : Set ℕ) from hω) _
    · rw [Set.indicator_of_notMem hω]; dsimp [g₁]; exact Set.indicator_of_notMem (show S.ν n ω ∉ ({m} : Set ℕ) from hω) _
  rw [h1, integral_indicator (hEm m), setIntegral_const, smul_eq_mul, Measure.real_def, mul_one]
  rfl

/-- `MemLp` of a finite sum over `Finset.Icc 1 m`. -/
lemma memLp_sum_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (m : ℕ)
    (hX : ∀ j, 1 ≤ j → MemLp (X j) p μ) :
    MemLp (∑ j ∈ Finset.Icc 1 m, X j) p μ := by
  induction m with
  | zero =>
    have : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by norm_num)
    rw [this, Finset.sum_empty]
    exact MemLp.zero
  | succ m ih =>
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    exact (hX (m + 1) (by omega)).add ih

/-- Integral of a finite sum over `Finset.Icc 1 m`. -/
lemma integral_sum_Icc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} (m : ℕ) (hX : ∀ j, 1 ≤ j → Integrable (X j) μ) :
    ∫ ω, (∑ j ∈ Finset.Icc 1 m, X j ω) ∂μ = ∑ j ∈ Finset.Icc 1 m, ∫ ω, X j ω ∂μ := by
  induction m with
  | zero =>
    have : Finset.Icc 1 0 = ∅ := Finset.Icc_eq_empty (by norm_num)
    simp [this]
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    simp_rw [hsplit, Finset.sum_insert (by simp : m + 1 ∉ Finset.Icc 1 m)]
    have hsum_int : Integrable (fun ω => ∑ j ∈ Finset.Icc 1 m, X j ω) μ := by
      have : (fun ω => ∑ j ∈ Finset.Icc 1 m, X j ω) = ∑ j ∈ Finset.Icc 1 m, X j := by
        ext ω; simp
      rw [this]
      exact memLp_one_iff_integrable.mp
        (memLp_sum_Icc le_rfl m fun j hj => memLp_one_iff_integrable.mpr (hX j hj))
    rw [integral_add (hX (m + 1) (by omega)) hsum_int, ih]

/-- Second moment of `normalizedRandomSum` is `1` (used for uniform tightness in the CLT). -/
lemma normalizedRandomSum_second_moment {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : RotarSetup Ω μ) (n : ℕ) :
    let W := normalizedRandomSum S.X S.σSq (S.ν n)
    Integrable (fun ω => W ω ^ 2) μ ∧ ∫ ω, W ω ^ 2 ∂μ = 1 := by
  intro W
  -- For each m ≥ 1, ∫ (partialSum S.X m / stdSum S.σSq m)^2 = 1
  have hdet_sq : ∀ m : ℕ, 1 ≤ m →
      ∫ ω, (partialSum S.X m ω / stdSum S.σSq m) ^ 2 ∂μ = 1 := by
    intro m hm
    have hBm2_pos : 0 < varianceSum S.σSq m :=
      Finset.sum_pos (fun j hj => S.X_var_pos j (Finset.mem_Icc.mp hj).1)
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
    have hsum_sq : ∫ ω, (partialSum S.X m ω) ^ 2 ∂μ = varianceSum S.σSq m := by
      have hp_eq : partialSum S.X m = ∑ j ∈ Finset.Icc 1 m, S.X j := by
        ext ω; simp [partialSum]
      have hvar_sum : ProbabilityTheory.variance (∑ j ∈ Finset.Icc 1 m, S.X j) μ =
          ∑ j ∈ Finset.Icc 1 m, ProbabilityTheory.variance (S.X j) μ :=
        ProbabilityTheory.IndepFun.variance_sum
          (fun j hj => S.X_memLp2 j (Finset.mem_Icc.mp hj).1)
          (fun i _ j _ hij => S.X_indep.indepFun hij)
      have hmem : MemLp (partialSum S.X m) 2 μ := by
        rw [hp_eq]
        exact memLp_sum_Icc one_le_two m S.X_memLp2
      have hmean : ∫ ω, partialSum S.X m ω ∂μ = 0 := by
        simp only [partialSum]
        rw [integral_sum_Icc m fun j hj => (S.X_memLp2 j hj).integrable one_le_two]
        exact Finset.sum_eq_zero fun j hj => S.X_mean_zero j (Finset.mem_Icc.mp hj).1
      have hsub := ProbabilityTheory.variance_eq_sub hmem
      have hvar_eq : ProbabilityTheory.variance (partialSum S.X m) μ = varianceSum S.σSq m := by
        rw [hp_eq, hvar_sum]; rfl
      rw [hvar_eq, hmean, zero_pow two_ne_zero, sub_zero] at hsub
      exact hsub.symm
    have heq : (fun ω => (partialSum S.X m ω / stdSum S.σSq m) ^ 2) =
        fun ω => (partialSum S.X m ω) ^ 2 * (1 / varianceSum S.σSq m) := by
      ext ω; rw [div_pow, stdSum, Real.sq_sqrt hBm2_pos.le]; ring
    rw [heq, integral_mul_const, hsum_sq, mul_one_div_cancel hBm2_pos.ne']
  -- Partition Ω by {ν n = m} using lintegral (Tonelli) so integrability comes for free!
  let E : ℕ → Set Ω := fun m => {ω | S.ν n ω = m}
  have hEm : ∀ m, MeasurableSet (E m) := fun m => (S.ν_measurable n) (measurableSet_singleton m)
  have hdisj : Pairwise (Function.onFun Disjoint E) := fun m₁ m₂ hne => by
    rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
  have hunion : (⋃ m : ℕ, E m) = univ := by ext ω; simp [E]
  have hWm : Measurable W :=
    measurable_nat_indexed (S.ν_measurable n)
      (F := fun m ω => partialSum S.X m ω / stdSum S.σSq m) fun m =>
        (Finset.measurable_sum (Finset.Icc 1 m) fun j _ => S.X_measurable j).div_const (stdSum S.σSq m)
  have hlint_term : ∀ m : ℕ, ∫⁻ ω in E m, ENNReal.ofReal (W ω ^ 2) ∂μ = μ (E m) := by
    intro m
    by_cases hm : m = 0
    · subst hm
      have hempty : E 0 = ∅ := by
        ext ω; simp only [E, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        have := S.ν_pos n ω; omega
      rw [hempty, setLIntegral_empty, measure_empty]
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have h_eq_on : ∫⁻ ω in E m, ENNReal.ofReal (W ω ^ 2) ∂μ =
          ∫⁻ ω in E m, ENNReal.ofReal ((partialSum S.X m ω / stdSum S.σSq m) ^ 2) ∂μ := by
        refine setLIntegral_congr_fun (hEm m) fun ω hω => ?_
        have hν : S.ν n ω = m := hω
        simp [W, normalizedRandomSum, randomSum, randomStdSum, hν]
      rw [h_eq_on, ← lintegral_indicator (hEm m)]
      let g₁ : ℕ → ℝ≥0∞ := Set.indicator {m} (fun _ => 1)
      let g₂ : (ℕ → ℝ) → ℝ≥0∞ := fun x => ENNReal.ofReal (((∑ j ∈ Finset.Icc 1 m, x j) / stdSum S.σSq m) ^ 2)
      have hg₁m : Measurable g₁ := measurable_of_countable g₁
      have hg₂m : Measurable g₂ := ENNReal.measurable_ofReal.comp
        (((Finset.measurable_sum _ fun j _ => measurable_pi_apply j).div_const _).pow_const 2)
      have hind : ProbabilityTheory.IndepFun (g₁ ∘ S.ν n) (g₂ ∘ fun ω j => S.X j ω) μ :=
        (S.ν_indep_X n).comp hg₁m hg₂m
      have hmul_eq : Set.indicator (E m) (fun ω => ENNReal.ofReal ((partialSum S.X m ω / stdSum S.σSq m) ^ 2)) =
          (g₁ ∘ S.ν n) * (g₂ ∘ fun ω j => S.X j ω) := by
        ext ω
        by_cases hω : ω ∈ E m
        · have hν : S.ν n ω = m := hω
          simp [Set.indicator_of_mem hω, g₁, g₂, hν, partialSum]
        · have hν : S.ν n ω ≠ m := hω
          simp [Set.indicator_of_notMem hω, g₁, g₂, hν]
      rw [hmul_eq, ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        (hg₁m.comp (S.ν_measurable n))
        (hg₂m.comp (measurable_pi_iff.mpr S.X_measurable)) hind]
      have h1 : ∫⁻ ω, (g₁ ∘ S.ν n) ω ∂μ = μ (E m) := by
        have heq : (g₁ ∘ S.ν n) = Set.indicator (E m) (fun _ => 1) := by
          ext ω
          by_cases hω : ω ∈ E m
          · rw [Set.indicator_of_mem hω]; dsimp [g₁]; exact Set.indicator_of_mem (show S.ν n ω ∈ ({m} : Set ℕ) from hω) _
          · rw [Set.indicator_of_notMem hω]; dsimp [g₁]; exact Set.indicator_of_notMem (show S.ν n ω ∉ ({m} : Set ℕ) from hω) _
        rw [heq, lintegral_indicator (hEm m), setLIntegral_one]
      have h2 : ∫⁻ ω, (g₂ ∘ fun ω j => S.X j ω) ω ∂μ = 1 := by
        have hint : Integrable (fun ω => (partialSum S.X m ω / stdSum S.σSq m) ^ 2) μ := by
          have hp_eq : partialSum S.X m = ∑ j ∈ Finset.Icc 1 m, S.X j := by
            ext ω; simp [partialSum]
          have hmem : MemLp (partialSum S.X m) 2 μ := by
            rw [hp_eq]; exact memLp_sum_Icc one_le_two m S.X_memLp2
          have heq : (fun ω => (partialSum S.X m ω / stdSum S.σSq m) ^ 2) =
              fun ω => (partialSum S.X m ω) ^ 2 * (1 / (stdSum S.σSq m) ^ 2) := by
            ext ω; rw [div_pow]; ring
          rw [heq]; exact hmem.integrable_sq.mul_const _
        rw [show (g₂ ∘ fun ω j => S.X j ω) = fun ω => ENNReal.ofReal ((partialSum S.X m ω / stdSum S.σSq m) ^ 2) from rfl,
          ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _),
          hdet_sq m hm1, ENNReal.ofReal_one]
      rw [h1, h2, mul_one]
  have hlint_total : ∫⁻ ω, ENNReal.ofReal (W ω ^ 2) ∂μ = 1 := by
    rw [← setLIntegral_univ, ← hunion, lintegral_iUnion hEm hdisj]
    simp_rw [hlint_term]
    rw [← measure_iUnion hdisj hEm, hunion, measure_univ]
  have hint_W2 : Integrable (fun ω => W ω ^ 2) μ := by
    refine ⟨(hWm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hEq : (fun ω => ‖W ω ^ 2‖ₑ) = fun ω => ENNReal.ofReal (W ω ^ 2) := by
      ext ω; rw [Real.enorm_eq_ofReal (sq_nonneg _)]
    rw [hEq, hlint_total]
    exact ENNReal.one_lt_top
  refine ⟨hint_W2, ?_⟩
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint_W2 (ae_of_all _ fun _ => sq_nonneg _)
  rw [hlint_total] at hofReal
  have hnn : 0 ≤ ∫ ω, W ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [← ENNReal.ofReal_one] at hofReal
  exact (ENNReal.ofReal_eq_ofReal_iff hnn zero_le_one).mp hofReal

/-- **Theorem 1 (Part 1 — Quantitative `d_T` bounds)**: all three convergence rate bounds on
`C_B^2(ℝ)` and `C_B^3(ℝ)` for `W_n = S_{ν_n} / B_{ν_n}` against `X^* ~ N(0, 1)`. -/
theorem random_rotar_trotter_rate_quant {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : RotarSetup Ω μ) (Xstar : Ω → ℝ)
    (hXstar : ProbabilityTheory.HasLaw Xstar (ProbabilityTheory.gaussianReal 0 (1 : ℝ≥0)) μ)
    (n : ℕ) (_hn : 1 ≤ n) :
    let W := normalizedRandomSum S.X S.σSq (S.ν n)
    (∀ f : ℝ → ℝ, IsCBr 2 f → ∀ ε : ℝ, 0 < ε →
      trotterDist μ W Xstar f ≤
        modCont (iteratedDeriv 2 f) ε +
          (2 * supNorm (iteratedDeriv 1 f) / ε + supNorm (iteratedDeriv 2 f)) *
            rotarTruncatedRand μ S.X S.σSq (S.ν n) ε) ∧
    (∀ f : ℝ → ℝ, IsCBr 3 f →
      trotterDist μ W Xstar f ≤
        max (2 * supNorm (iteratedDeriv 1 f) + supNorm (iteratedDeriv 2 f))
            ((1 / 2 : ℝ) * supNorm (iteratedDeriv 3 f)) *
          rotarKappaRand μ S.X S.σSq (S.ν n)) ∧
    ((∀ j : ℕ, 1 ≤ j →
        Integrable (fun u : ℝ => u ^ 2 * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u|)) →
      Integrable (fun ω => (1 / (stdSum S.σSq (S.ν n ω)) ^ 3) *
        (∑ j ∈ Finset.Icc 1 (S.ν n ω),
          rotarPseudoMoment3 μ (S.X j) (Real.sqrt (S.σSq j)))) μ →
      ∀ f : ℝ → ℝ, IsCBr 3 f →
        trotterDist μ W Xstar f ≤
          (1 / 2 : ℝ) * supNorm (iteratedDeriv 3 f) *
            rotarLambdaRand μ S.X S.σSq (S.ν n)) := by
  intro W
  -- Helper: from a deterministic bound `|T_{W_m} f t - T_{X^*} f t| ≤ G m` for all `m ≥ 1` and `t`,
  -- deduce `trotterDist μ W Xstar f ≤ ∫ ω, G (S.ν n ω) ∂μ`.
  have h_avg : ∀ (f : ℝ → ℝ), IsBoundedUniformContinuous f →
      ∀ (G : ℕ → ℝ), (∀ m ≥ 1, 0 ≤ G m) →
      Integrable (fun ω => G (S.ν n ω)) μ →
      (∀ m ≥ 1, ∀ t : ℝ,
        |trotterOp μ (fun ω => partialSum S.X m ω / stdSum S.σSq m) f t -
          trotterOp μ Xstar f t| ≤ G m) →
      trotterDist μ W Xstar f ≤ ∫ ω, G (S.ν n ω) ∂μ := by
    intro f hf G hGnn hGint hdet
    have hRHS_nn : 0 ≤ ∫ ω, G (S.ν n ω) ∂μ := integral_nonneg fun ω => hGnn _ (S.ν_pos n ω)
    refine ciSup_le fun t => ?_
    have hf_shift_cont : Continuous (fun x => f (t + x)) :=
      hf.1.continuous.comp (continuous_const.add continuous_id)
    have hf_shift_bd : ∃ C : ℝ, ∀ x : ℝ, |f (t + x)| ≤ C := by
      rcases hf.2 with ⟨C, hC⟩; exact ⟨C, fun x => hC (t + x)⟩
    have hW_tsum := integral_randomSum_eq_tsum μ S n hf_shift_cont hf_shift_bd
    -- Express trotterOp μ Xstar f t as ∑' m, P(ν n = m) * trotterOp μ Xstar f t
    let E : ℕ → Set Ω := fun m => {ω | S.ν n ω = m}
    have hEm : ∀ m, MeasurableSet (E m) := fun m => (S.ν_measurable n) (measurableSet_singleton m)
    have hdisj : Pairwise (Function.onFun Disjoint E) := fun m₁ m₂ hne => by
      rw [Function.onFun, Set.disjoint_left]; intro ω h1 h2; exact hne (h1.symm.trans h2)
    have hunion : (⋃ m : ℕ, E m) = univ := by ext ω; simp [E]
    have hp_sum : HasSum (fun m : ℕ => (μ (E m)).toReal) 1 := by
      have h1 : ∑' m : ℕ, μ (E m) = 1 := by
        rw [← measure_iUnion hdisj hEm, hunion, measure_univ]
      have hfin : ∑' m : ℕ, μ (E m) ≠ ⊤ := by rw [h1]; exact ENNReal.one_ne_top
      have h2 := ENNReal.hasSum_toReal hfin
      have hts : ∑' m : ℕ, (μ (E m)).toReal = 1 := by
        rw [← ENNReal.tsum_toReal_eq (fun m => measure_ne_top μ _), h1, ENNReal.toReal_one]
      rwa [hts] at h2
    have hXs_tsum : trotterOp μ Xstar f t =
        ∑' m : ℕ, (μ (E m)).toReal * trotterOp μ Xstar f t := by
      rw [tsum_mul_right, hp_sum.tsum_eq, one_mul]
    -- Express ∫ G (ν n) as ∑' m, P(ν n = m) * G m
    have hG_tsum : ∫ ω, G (S.ν n ω) ∂μ = ∑' m : ℕ, (μ (E m)).toReal * G m := by
      have h1 := integral_iUnion hEm hdisj hGint.integrableOn
      rw [hunion, setIntegral_univ] at h1
      rw [h1]; congr 1; ext m
      have hcongr : ∫ ω in E m, G (S.ν n ω) ∂μ = ∫ _ω in E m, G m ∂μ :=
        setIntegral_congr_fun (hEm m) fun ω hω => by simp [show S.ν n ω = m from hω]
      rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def]
    have hsumm_W : Summable (fun m : ℕ => (μ (E m)).toReal *
        trotterOp μ (fun ω => partialSum S.X m ω / stdSum S.σSq m) f t) := by
      rcases hf.2 with ⟨C, hC⟩
      have hC_nn : 0 ≤ C := le_trans (abs_nonneg _) (hC 0)
      refine Summable.of_norm_bounded (g := fun m => (μ (E m)).toReal * C)
        (hp_sum.summable.mul_right C) fun m => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (trotterOp_abs_le μ _ hC_nn hC t) ENNReal.toReal_nonneg
    have hsumm_Xs : Summable (fun m : ℕ => (μ (E m)).toReal * trotterOp μ Xstar f t) :=
      hp_sum.summable.mul_right _
    have hsumm_G : Summable (fun m : ℕ => (μ (E m)).toReal * G m) := by
      have h1 := hasSum_integral_iUnion hEm hdisj hGint.integrableOn
      have heq : (fun m => ∫ ω in E m, G (S.ν n ω) ∂μ) = fun m => (μ (E m)).toReal * G m := by
        ext m
        have hcongr : ∫ ω in E m, G (S.ν n ω) ∂μ = ∫ _ω in E m, G m ∂μ :=
          setIntegral_congr_fun (hEm m) fun ω hω => by simp [show S.ν n ω = m from hω]
        rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real_def]
      rw [heq] at h1
      exact h1.summable
    have hdiff_eq : trotterOp μ W f t - trotterOp μ Xstar f t =
        ∑' m : ℕ, (μ (E m)).toReal *
          (trotterOp μ (fun ω => partialSum S.X m ω / stdSum S.σSq m) f t -
            trotterOp μ Xstar f t) := by
      have hW_eq : trotterOp μ W f t =
          ∑' m : ℕ, (μ (E m)).toReal *
            trotterOp μ (fun ω => partialSum S.X m ω / stdSum S.σSq m) f t := hW_tsum
      rw [hW_eq]
      conv_lhs => rw [hXs_tsum]
      rw [← hsumm_W.tsum_sub hsumm_Xs]
      congr 1; ext m; ring
    have hpt_le : ∀ m : ℕ,
        |(μ (E m)).toReal *
          (trotterOp μ (fun ω => partialSum S.X m ω / stdSum S.σSq m) f t -
            trotterOp μ Xstar f t)| ≤ (μ (E m)).toReal * G m := by
      intro m
      by_cases hm : m = 0
      · subst hm
        have hempty : E 0 = ∅ := by
          ext ω; simp only [E, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          have := S.ν_pos n ω; omega
        simp [hempty]
      · rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hdet m (Nat.one_le_iff_ne_zero.mpr hm) t)
          ENNReal.toReal_nonneg
    have hsumm_abs : Summable (fun m : ℕ =>
        |(μ (E m)).toReal *
          (trotterOp μ (fun ω => partialSum S.X m ω / stdSum S.σSq m) f t -
            trotterOp μ Xstar f t)|) :=
      Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hpt_le hsumm_G
    rw [hdiff_eq, hG_tsum]
    calc |∑' m : ℕ, (μ (E m)).toReal *
            (trotterOp μ (fun ω => partialSum S.X m ω / stdSum S.σSq m) f t -
              trotterOp μ Xstar f t)|
        ≤ ∑' m : ℕ, |(μ (E m)).toReal *
            (trotterOp μ (fun ω => partialSum S.X m ω / stdSum S.σSq m) f t -
              trotterOp μ Xstar f t)| := by
          let u : ℕ → ℝ := fun m => (μ (E m)).toReal *
            (trotterOp μ (fun ω => partialSum S.X m ω / stdSum S.σSq m) f t -
              trotterOp μ Xstar f t)
          have hu : Summable (fun m => ‖u m‖) := by
            simpa only [Real.norm_eq_abs] using hsumm_abs
          simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hu
      _ ≤ ∑' m : ℕ, (μ (E m)).toReal * G m :=
          Summable.tsum_le_tsum hpt_le hsumm_abs hsumm_G
  -- Helper: deterministic reduction from `trotterOp W_m - trotterOp Xstar` to `trotterFold`
  have h_det_fold : ∀ (m : ℕ), 1 ≤ m → ∀ (f : ℝ → ℝ), IsBoundedUniformContinuous f → ∀ t : ℝ,
      let a := stdSum S.σSq m
      trotterOp μ (fun ω => partialSum S.X m ω / a) f t - trotterOp μ Xstar f t =
        trotterFold μ (fun j ω => S.X j ω / a) m f t -
        trotterFold μ (fun j ω => S.XstarSeq j ω / a) m f t := by
    intro m hm f hf t a
    have hX_ind_div : ProbabilityTheory.iIndepFun (fun j ω => S.X j ω / a) μ :=
      S.X_indep.comp (fun _ x => x / a) (fun _ => measurable_id.div_const a)
    have hXs_ind_div : ProbabilityTheory.iIndepFun (fun j ω => S.XstarSeq j ω / a) μ :=
      S.XstarSeq_indep.comp (fun _ x => x / a) (fun _ => measurable_id.div_const a)
    have h1 := trotterFold_eq_trotterOp_partialSum μ (fun j ω => S.X j ω / a)
      (fun j => (S.X_measurable j).div_const a) hX_ind_div m f hf
    have h2 := trotterFold_eq_trotterOp_partialSum μ (fun j ω => S.XstarSeq j ω / a)
      (fun j => (S.XstarSeq_measurable j).div_const a) hXs_ind_div m f hf
    have hpX : partialSum (fun j ω => S.X j ω / a) m = fun ω => partialSum S.X m ω / a := by
      ext ω; simp [partialSum, Finset.sum_div]
    have hpXs : partialSum (fun j ω => S.XstarSeq j ω / a) m =
        fun ω => partialSum S.XstarSeq m ω / a := by
      ext ω; simp [partialSum, Finset.sum_div]
    have hlaw_eq : trotterOp μ (fun ω => partialSum S.XstarSeq m ω / a) f t =
        trotterOp μ Xstar f t := by
      have hL := partialSum_Xstar_hasLaw μ S m hm
      exact trotterOp_eq_of_map_eq μ hL.aemeasurable hXstar.aemeasurable
        (hL.map_eq.trans hXstar.map_eq.symm) hf.1.continuous t
    rw [congr_fun h1 t, congr_fun h2 t, hpX, hpXs, hlaw_eq]
  refine ⟨?_, ?_, ?_⟩
  -- Bound 1: C_B^2
  · intro f hf ε hε
    have hf_buc : IsBoundedUniformContinuous f := by simpa [iteratedDeriv_zero] using hf.2 0 (by norm_num)
    have hmod_nn : 0 ≤ modCont (iteratedDeriv 2 f) ε := by
      obtain ⟨C2, hC2⟩ := (hf.2 2 (by norm_num)).2
      have hBdd : BddAbove {r : ℝ | ∃ u v : ℝ, |u - v| ≤ ε ∧
          r = |iteratedDeriv 2 f u - iteratedDeriv 2 f v|} := ⟨2 * C2, by
        rintro r ⟨u, v, _, rfl⟩
        calc |iteratedDeriv 2 f u - iteratedDeriv 2 f v|
            ≤ |iteratedDeriv 2 f u| + |iteratedDeriv 2 f v| := abs_sub _ _
          _ ≤ C2 + C2 := add_le_add (hC2 u) (hC2 v)
          _ = 2 * C2 := by ring⟩
      exact le_csSup hBdd ⟨0, 0, by simp [hε.le], by simp⟩
    have hsup1_nn : 0 ≤ supNorm (iteratedDeriv 1 f) := by
      obtain ⟨C1, hC1⟩ := (hf.2 1 (by norm_num)).2
      exact le_trans (abs_nonneg _) (le_ciSup ⟨C1, by rintro _ ⟨y, rfl⟩; exact hC1 y⟩ 0)
    have hsup2_nn : 0 ≤ supNorm (iteratedDeriv 2 f) := by
      obtain ⟨C2, hC2⟩ := (hf.2 2 (by norm_num)).2
      exact le_trans (abs_nonneg _) (le_ciSup ⟨C2, by rintro _ ⟨y, rfl⟩; exact hC2 y⟩ 0)
    let K := 2 * supNorm (iteratedDeriv 1 f) / ε + supNorm (iteratedDeriv 2 f)
    have hK_nn : 0 ≤ K := by positivity
    let G : ℕ → ℝ := fun m => modCont (iteratedDeriv 2 f) ε + K * rotarTruncated μ S.X S.σSq m ε
    have hR_int : Integrable (fun ω => rotarTruncated μ S.X S.σSq (S.ν n ω) ε) μ :=
      Integrable.of_bound
        (((measurable_of_countable fun m => rotarTruncated μ S.X S.σSq m ε).comp
          (S.ν_measurable n)).aestronglyMeasurable)
        1 (ae_of_all _ fun ω => by
          have hb := (rotar_char_equiv_det_core μ S (S.ν n ω) (S.ν_pos n ω)
            (lt_min hε zero_lt_one) (min_le_right _ _)).1
          have hnn : 0 ≤ rotarTruncated μ S.X S.σSq (S.ν n ω) ε := by
            have hBm2_pos : 0 < varianceSum S.σSq (S.ν n ω) :=
              Finset.sum_pos (fun j hj => S.X_var_pos j (Finset.mem_Icc.mp hj).1)
                ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, S.ν_pos n ω⟩⟩
            refine mul_nonneg (div_nonneg zero_le_one hBm2_pos.le) (Finset.sum_nonneg fun j _ => ?_)
            exact setIntegral_nonneg (measurableSet_lt measurable_const continuous_abs.measurable)
              fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
          have hle1 : rotarTruncated μ S.X S.σSq (S.ν n ω) ε ≤ 1 := by
            have hBm2_pos : 0 < varianceSum S.σSq (S.ν n ω) :=
              Finset.sum_pos (fun j hj => S.X_var_pos j (Finset.mem_Icc.mp hj).1)
                ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, S.ν_pos n ω⟩⟩
            rw [rotarTruncated]
            have hsum : ∑ j ∈ Finset.Icc 1 (S.ν n ω),
                (∫ u in {u : ℝ | ε * stdSum S.σSq (S.ν n ω) < |u|},
                  |u| * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u|) ≤
                varianceSum S.σSq (S.ν n ω) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj1 := (Finset.mem_Icc.mp hj).1
              have hgj := rotar_global_bound_core μ (S.X j) (S.X_measurable j) (S.X_memLp2 j hj1)
                (S.X_mean_zero j hj1) (S.X_var_pos j hj1)
              exact (setIntegral_le_integral hgj.1
                (ae_of_all _ fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans hgj.2
            calc (1 / varianceSum S.σSq (S.ν n ω)) * _
                ≤ (1 / varianceSum S.σSq (S.ν n ω)) * varianceSum S.σSq (S.ν n ω) :=
                  mul_le_mul_of_nonneg_left hsum (div_nonneg zero_le_one hBm2_pos.le)
              _ = 1 := one_div_mul_cancel hBm2_pos.ne'
          rw [Real.norm_of_nonneg hnn]; exact hle1)
    have hG_int : Integrable (fun ω => G (S.ν n ω)) μ :=
      (integrable_const _).add (hR_int.const_mul K)
    have hG_nn : ∀ m ≥ 1, 0 ≤ G m := fun m hm => by
      have hBm2_pos : 0 < varianceSum S.σSq m :=
        Finset.sum_pos (fun j hj => S.X_var_pos j (Finset.mem_Icc.mp hj).1)
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
      have hRnn : 0 ≤ rotarTruncated μ S.X S.σSq m ε :=
        mul_nonneg (div_nonneg zero_le_one hBm2_pos.le) (Finset.sum_nonneg fun j _ =>
          setIntegral_nonneg (measurableSet_lt measurable_const continuous_abs.measurable)
            fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
      exact add_nonneg hmod_nn (mul_nonneg hK_nn hRnn)
    have h_avg_bound : trotterDist μ W Xstar f ≤ ∫ ω, G (S.ν n ω) ∂μ := by
      refine h_avg f hf_buc G hG_nn hG_int fun m hm t => ?_
      rw [h_det_fold m hm f hf_buc t]
      set a := stdSum S.σSq m
      have hBm2_pos : 0 < varianceSum S.σSq m :=
        Finset.sum_pos (fun j hj => S.X_var_pos j (Finset.mem_Icc.mp hj).1)
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
      have ha : 0 < a := Real.sqrt_pos.mpr hBm2_pos
      have ha2 : a ^ 2 = varianceSum S.σSq m := Real.sq_sqrt hBm2_pos.le
      let c : ℕ → ℝ := fun j =>
        modCont (iteratedDeriv 2 f) ε * (S.σSq j / a ^ 2) +
          K * (1 / a ^ 2) *
            (∫ u in {u : ℝ | ε * a < |u|},
              |u| * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u|)
      have hc_nn : ∀ j, 0 ≤ c j := fun j => by
        have h1 : 0 ≤ S.σSq j := ProbabilityTheory.variance_nonneg _ _
        have h2 : 0 ≤ ∫ u in {u : ℝ | ε * a < |u|},
            |u| * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u| :=
          setIntegral_nonneg (measurableSet_lt measurable_const continuous_abs.measurable)
            fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
        positivity
      have htel := trotterFold_telescoping_gen μ
        (fun j ω => S.X j ω / a) (fun j ω => S.XstarSeq j ω / a)
        (fun j => (S.X_measurable j).div_const a) (fun j => (S.XstarSeq_measurable j).div_const a)
        2 (f := f) c hc_nn
        (fun j hj1 g hg hgsup hgmod x => by
          have hibp := (trotter_ibp_bound_proof μ (S.X j) (S.XstarSeq j) (S.X_measurable j)
            (S.X_memLp2 j hj1) (S.X_mean_zero j hj1) (S.X_var_pos j hj1)
            (S.XstarSeq_law j hj1) a ha).2.1 g hg ε hε
          have hBdd_dT : BddAbove (range fun y : ℝ =>
              |trotterOp μ (fun ω => S.X j ω / a) g y -
                trotterOp μ (fun ω => S.XstarSeq j ω / a) g y|) := by
            obtain ⟨C0, hC0⟩ := (hg.2 0 (by norm_num)).2
            have hC0_nn : 0 ≤ C0 := le_trans (abs_nonneg _) (hC0 0)
            refine ⟨2 * C0, ?_⟩
            rintro _ ⟨y, rfl⟩
            calc |trotterOp μ (fun ω => S.X j ω / a) g y -
                    trotterOp μ (fun ω => S.XstarSeq j ω / a) g y|
                ≤ |trotterOp μ (fun ω => S.X j ω / a) g y| +
                  |trotterOp μ (fun ω => S.XstarSeq j ω / a) g y| := abs_sub _ _
              _ ≤ C0 + C0 := add_le_add
                  (trotterOp_abs_le μ _ hC0_nn (by simpa [iteratedDeriv_zero] using hC0) y)
                  (trotterOp_abs_le μ _ hC0_nn (by simpa [iteratedDeriv_zero] using hC0) y)
              _ = 2 * C0 := by ring
          have hle_dT : |trotterOp μ (fun ω => S.X j ω / a) g x -
              trotterOp μ (fun ω => S.XstarSeq j ω / a) g x| ≤
              trotterDist μ (fun ω => S.X j ω / a) (fun ω => S.XstarSeq j ω / a) g :=
            le_ciSup hBdd_dT x
          refine (hle_dT.trans hibp).trans ?_
          have hmod_le := hgmod 2 (by norm_num) ε hε
          have hsup1_le := hgsup 1 (by norm_num)
          have hsup2_le := hgsup 2 (by norm_num)
          have hK_le : 2 * supNorm (iteratedDeriv 1 g) / ε + supNorm (iteratedDeriv 2 g) ≤ K := by
            dsimp [K]
            have h1 : 2 * supNorm (iteratedDeriv 1 g) / ε ≤ 2 * supNorm (iteratedDeriv 1 f) / ε :=
              div_le_div_of_nonneg_right (by linarith) hε.le
            linarith
          have htail_nn : 0 ≤ ∫ u in {u : ℝ | ε * a < |u|},
              |u| * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u| :=
            setIntegral_nonneg (measurableSet_lt measurable_const continuous_abs.measurable)
              fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
          have hvar_nn : 0 ≤ S.σSq j / a ^ 2 := div_nonneg (S.X_var_pos j hj1).le (sq_nonneg a)
          dsimp [c, RotarSetup.σSq]
          refine add_le_add (mul_le_mul_of_nonneg_right hmod_le hvar_nn) ?_
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK_le (div_nonneg zero_le_one (sq_nonneg a))) htail_nn)
        m f hf (fun _ _ => le_rfl) (fun _ _ _ _ => le_rfl) t
      refine htel.trans_eq ?_
      simp only [c, G, rotarTruncated]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, ha2]
      have hv_eq : ∑ j ∈ Finset.Icc 1 m, S.σSq j = varianceSum S.σSq m := rfl
      rw [hv_eq, div_self hBm2_pos.ne', mul_one, ← Finset.mul_sum]
      ring
    refine h_avg_bound.trans_eq ?_
    have hadd := integral_add (integrable_const (modCont (iteratedDeriv 2 f) ε)) (hR_int.const_mul K)
    rw [hadd, integral_const, integral_const_mul]
    simp [rotarTruncatedRand, Measure.real_def, K]
  -- Bound 2: C_B^3 hybrid (κ)
  · intro f hf
    have hf_buc : IsBoundedUniformContinuous f := by simpa [iteratedDeriv_zero] using hf.2 0 (by norm_num)
    have hsup1_nn : 0 ≤ supNorm (iteratedDeriv 1 f) := by
      obtain ⟨C1, hC1⟩ := (hf.2 1 (by norm_num)).2
      exact le_trans (abs_nonneg _) (le_ciSup ⟨C1, by rintro _ ⟨y, rfl⟩; exact hC1 y⟩ 0)
    have hsup2_nn : 0 ≤ supNorm (iteratedDeriv 2 f) := by
      obtain ⟨C2, hC2⟩ := (hf.2 2 (by norm_num)).2
      exact le_trans (abs_nonneg _) (le_ciSup ⟨C2, by rintro _ ⟨y, rfl⟩; exact hC2 y⟩ 0)
    have hsup3_nn : 0 ≤ supNorm (iteratedDeriv 3 f) := by
      obtain ⟨C3, hC3⟩ := (hf.2 3 (by norm_num)).2
      exact le_trans (abs_nonneg _) (le_ciSup ⟨C3, by rintro _ ⟨y, rfl⟩; exact hC3 y⟩ 0)
    let M := max (2 * supNorm (iteratedDeriv 1 f) + supNorm (iteratedDeriv 2 f))
        ((1 / 2 : ℝ) * supNorm (iteratedDeriv 3 f))
    have hM_nn : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
    let G : ℕ → ℝ := fun m => M * rotarKappa μ S.X S.σSq m
    have hK_int : Integrable (fun ω => rotarKappa μ S.X S.σSq (S.ν n ω)) μ :=
      Integrable.of_bound
        (((measurable_of_countable fun m => rotarKappa μ S.X S.σSq m).comp
          (S.ν_measurable n)).aestronglyMeasurable)
        1 (ae_of_all _ fun ω => by
          have hb := (rotar_char_equiv_det_core μ S (S.ν n ω) (S.ν_pos n ω) zero_lt_one le_rfl).2.1
          rw [Real.norm_of_nonneg hb.1]; exact hb.2)
    have hG_int : Integrable (fun ω => G (S.ν n ω)) μ := hK_int.const_mul M
    have hG_nn : ∀ m ≥ 1, 0 ≤ G m := fun m hm =>
      mul_nonneg hM_nn (rotar_char_equiv_det_core μ S m hm zero_lt_one le_rfl).2.1.1
    have h_avg_bound : trotterDist μ W Xstar f ≤ ∫ ω, G (S.ν n ω) ∂μ := by
      refine h_avg f hf_buc G hG_nn hG_int fun m hm t => ?_
      rw [h_det_fold m hm f hf_buc t]
      set a := stdSum S.σSq m
      have hBm2_pos : 0 < varianceSum S.σSq m :=
        Finset.sum_pos (fun j hj => S.X_var_pos j (Finset.mem_Icc.mp hj).1)
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
      have ha : 0 < a := Real.sqrt_pos.mpr hBm2_pos
      have ha2 : a ^ 2 = varianceSum S.σSq m := Real.sq_sqrt hBm2_pos.le
      let c : ℕ → ℝ := fun j =>
        M * (1 / a ^ 2) *
          (∫ u : ℝ, |u| * min (|u| / a) 1 * |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u|)
      have hc_nn : ∀ j, 0 ≤ c j := fun j => by
        have hint_nn : 0 ≤ ∫ u : ℝ, |u| * min (|u| / a) 1 *
            |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u| :=
          integral_nonneg fun u => mul_nonneg (mul_nonneg (abs_nonneg _)
            (le_min (div_nonneg (abs_nonneg _) ha.le) zero_le_one)) (abs_nonneg _)
        positivity
      have htel := trotterFold_telescoping_gen μ
        (fun j ω => S.X j ω / a) (fun j ω => S.XstarSeq j ω / a)
        (fun j => (S.X_measurable j).div_const a) (fun j => (S.XstarSeq_measurable j).div_const a)
        3 (f := f) c hc_nn
        (fun j hj1 g hg hgsup _ x => by
          have hibp := (trotter_ibp_bound_proof μ (S.X j) (S.XstarSeq j) (S.X_measurable j)
            (S.X_memLp2 j hj1) (S.X_mean_zero j hj1) (S.X_var_pos j hj1)
            (S.XstarSeq_law j hj1) a ha).2.2.1 g hg
          have hBdd_dT : BddAbove (range fun y : ℝ =>
              |trotterOp μ (fun ω => S.X j ω / a) g y -
                trotterOp μ (fun ω => S.XstarSeq j ω / a) g y|) := by
            obtain ⟨C0, hC0⟩ := (hg.2 0 (by norm_num)).2
            have hC0_nn : 0 ≤ C0 := le_trans (abs_nonneg _) (hC0 0)
            refine ⟨2 * C0, ?_⟩
            rintro _ ⟨y, rfl⟩
            calc |trotterOp μ (fun ω => S.X j ω / a) g y -
                    trotterOp μ (fun ω => S.XstarSeq j ω / a) g y|
                ≤ |trotterOp μ (fun ω => S.X j ω / a) g y| +
                  |trotterOp μ (fun ω => S.XstarSeq j ω / a) g y| := abs_sub _ _
              _ ≤ C0 + C0 := add_le_add
                  (trotterOp_abs_le μ _ hC0_nn (by simpa [iteratedDeriv_zero] using hC0) y)
                  (trotterOp_abs_le μ _ hC0_nn (by simpa [iteratedDeriv_zero] using hC0) y)
              _ = 2 * C0 := by ring
          refine ((le_ciSup hBdd_dT x).trans hibp).trans ?_
          have hMg_le : max (2 * supNorm (iteratedDeriv 1 g) + supNorm (iteratedDeriv 2 g))
              ((1 / 2 : ℝ) * supNorm (iteratedDeriv 3 g)) ≤ M := by
            refine max_le ?_ ?_
            · exact le_trans (by linarith [hgsup 1 (by norm_num), hgsup 2 (by norm_num)]) (le_max_left _ _)
            · exact le_trans (by linarith [hgsup 3 (by norm_num)]) (le_max_right _ _)
          have hint_nn : 0 ≤ ∫ u : ℝ, |u| * min (|u| / a) 1 *
              |cdfOf μ (S.X j) u - gaussianVarCdf (Real.sqrt (S.σSq j)) u| :=
            integral_nonneg fun u => mul_nonneg (mul_nonneg (abs_nonneg _)
              (le_min (div_nonneg (abs_nonneg _) ha.le) zero_le_one)) (abs_nonneg _)
          dsimp [c, RotarSetup.σSq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hMg_le (div_nonneg zero_le_one (sq_nonneg a))) hint_nn)
        m f hf (fun _ _ => le_rfl) (fun _ _ _ _ => le_rfl) t
      refine htel.trans_eq ?_
      simp only [c, G, rotarKappa]
      rw [← Finset.mul_sum, ha2]; ring
    refine h_avg_bound.trans_eq ?_
    rw [integral_const_mul]; rfl
  -- Bound 3: C_B^3 third pseudo-moment (Λ)
  · intro hInt3 hIntΛ f hf
    have hf_buc : IsBoundedUniformContinuous f := by simpa [iteratedDeriv_zero] using hf.2 0 (by norm_num)
    have hsup3_nn : 0 ≤ supNorm (iteratedDeriv 3 f) := by
      obtain ⟨C3, hC3⟩ := (hf.2 3 (by norm_num)).2
      exact le_trans (abs_nonneg _) (le_ciSup ⟨C3, by rintro _ ⟨y, rfl⟩; exact hC3 y⟩ 0)
    let M3 := (1 / 2 : ℝ) * supNorm (iteratedDeriv 3 f)
    have hM3_nn : 0 ≤ M3 := by positivity
    let Ldet : ℕ → ℝ := fun m => (1 / (stdSum S.σSq m) ^ 3) *
      ∑ j ∈ Finset.Icc 1 m, rotarPseudoMoment3 μ (S.X j) (Real.sqrt (S.σSq j))
    let G : ℕ → ℝ := fun m => M3 * Ldet m
    have hG_int : Integrable (fun ω => G (S.ν n ω)) μ := hIntΛ.const_mul M3
    have hG_nn : ∀ m ≥ 1, 0 ≤ G m := fun m hm => by
      have hBm2_pos : 0 < varianceSum S.σSq m :=
        Finset.sum_pos (fun j hj => S.X_var_pos j (Finset.mem_Icc.mp hj).1)
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
      have hBm_pos : 0 < stdSum S.σSq m := Real.sqrt_pos.mpr hBm2_pos
      have hLnn : 0 ≤ Ldet m :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ =>
          integral_nonneg fun u => mul_nonneg (sq_nonneg u) (abs_nonneg _))
      exact mul_nonneg hM3_nn hLnn
    have h_avg_bound : trotterDist μ W Xstar f ≤ ∫ ω, G (S.ν n ω) ∂μ := by
      refine h_avg f hf_buc G hG_nn hG_int fun m hm t => ?_
      rw [h_det_fold m hm f hf_buc t]
      set a := stdSum S.σSq m
      have hBm2_pos : 0 < varianceSum S.σSq m :=
        Finset.sum_pos (fun j hj => S.X_var_pos j (Finset.mem_Icc.mp hj).1)
          ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm⟩⟩
      have ha : 0 < a := Real.sqrt_pos.mpr hBm2_pos
      let c : ℕ → ℝ := fun j => M3 * (rotarPseudoMoment3 μ (S.X j) (Real.sqrt (S.σSq j)) / a ^ 3)
      have hc_nn : ∀ j, 0 ≤ c j := fun j => by
        have hrho : 0 ≤ rotarPseudoMoment3 μ (S.X j) (Real.sqrt (S.σSq j)) :=
          integral_nonneg fun u => mul_nonneg (sq_nonneg u) (abs_nonneg _)
        positivity
      have htel := trotterFold_telescoping_gen μ
        (fun j ω => S.X j ω / a) (fun j ω => S.XstarSeq j ω / a)
        (fun j => (S.X_measurable j).div_const a) (fun j => (S.XstarSeq_measurable j).div_const a)
        3 (f := f) c hc_nn
        (fun j hj1 g hg hgsup _ x => by
          have hibp := (trotter_ibp_bound_proof μ (S.X j) (S.XstarSeq j) (S.X_measurable j)
            (S.X_memLp2 j hj1) (S.X_mean_zero j hj1) (S.X_var_pos j hj1)
            (S.XstarSeq_law j hj1) a ha).2.2.2 (hInt3 j hj1) g hg
          have hBdd_dT : BddAbove (range fun y : ℝ =>
              |trotterOp μ (fun ω => S.X j ω / a) g y -
                trotterOp μ (fun ω => S.XstarSeq j ω / a) g y|) := by
            obtain ⟨C0, hC0⟩ := (hg.2 0 (by norm_num)).2
            have hC0_nn : 0 ≤ C0 := le_trans (abs_nonneg _) (hC0 0)
            refine ⟨2 * C0, ?_⟩
            rintro _ ⟨y, rfl⟩
            calc |trotterOp μ (fun ω => S.X j ω / a) g y -
                    trotterOp μ (fun ω => S.XstarSeq j ω / a) g y|
                ≤ |trotterOp μ (fun ω => S.X j ω / a) g y| +
                  |trotterOp μ (fun ω => S.XstarSeq j ω / a) g y| := abs_sub _ _
              _ ≤ C0 + C0 := add_le_add
                  (trotterOp_abs_le μ _ hC0_nn (by simpa [iteratedDeriv_zero] using hC0) y)
                  (trotterOp_abs_le μ _ hC0_nn (by simpa [iteratedDeriv_zero] using hC0) y)
              _ = 2 * C0 := by ring
          refine ((le_ciSup hBdd_dT x).trans hibp).trans ?_
          have hrho : 0 ≤ rotarPseudoMoment3 μ (S.X j) (Real.sqrt (S.σSq j)) / a ^ 3 :=
            div_nonneg (integral_nonneg fun u => mul_nonneg (sq_nonneg u) (abs_nonneg _)) (by positivity)
          dsimp [c, M3, RotarSetup.σSq]
          exact mul_le_mul_of_nonneg_right (by linarith [hgsup 3 (by norm_num)]) hrho)
        m f hf (fun _ _ => le_rfl) (fun _ _ _ _ => le_rfl) t
      refine htel.trans_eq ?_
      simp only [c, G, Ldet]
      rw [← Finset.mul_sum, ← Finset.sum_div]; ring
    refine h_avg_bound.trans_eq ?_
    rw [integral_const_mul]; rfl

end Papers.Y2026RandomRotarTrotter
