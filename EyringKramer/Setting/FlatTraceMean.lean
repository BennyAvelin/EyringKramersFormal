/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Setting.NormalSliceEmbedding
import TauCeti.MeasureTheory.Covering.DensityTheorem
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Tangential differentiation of continuous normal slices

Lebesgue differentiation applies to the continuous-function-valued normal slices.
Together with normal continuity, this controls mean absolute deviation in shrinking
product neighborhoods from the trace value at almost every point of the hyperplane.
-/

public noncomputable section

open MeasureTheory Filter Topology Set Metric

namespace EyringKramer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normal slices have tangential Lebesgue points in their supremum norm. -/
theorem normalSliceEmbedding_ae_tendsto_average_norm_sub
    (w : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2) :
    ∀ᵐ y ∂(volume : Measure E), Tendsto (fun r : ℝ =>
      ⨍ z in ball y r,
        ‖normalSliceEmbedding (E := E) w z - normalSliceEmbedding (E := E) w y‖)
      (𝓝[>] 0) (𝓝 0) := by
  have hloc := (Lp.memLp (normalSliceEmbedding (E := E) w)).locallyIntegrable (by norm_num)
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_closedBall_norm_sub volume hloc]
    with y hy
  apply hy.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact setAverage_congr
    ((volume : Measure E).addHaar_closedBall_ae_eq_ball_of_ne_zero y r hr.ne')

/-- At almost every tangential point, mean deviations on a small tangential ball are
uniformly small for all normal coordinates in a small interval. -/
theorem normalSliceEmbedding_ae_uniform_normal_means
    (w : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2) :
    ∀ᵐ y ∂(volume : Measure E), ∀ ε > 0, ∃ δ > 0,
      ∀ r : ℝ, 0 < r → r < δ → ∀ t : NormalSliceInterval, |(t : ℝ)| < r →
        (volume (ball y r)).toReal⁻¹ *
          (∫ z in ball y r,
            |normalSliceEmbedding (E := E) w z t -
              TauCeti.W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0 w y|) < ε := by
  let F : E → C(NormalSliceInterval, ℝ) := normalSliceEmbedding (E := E) w
  have hF : MemLp F 2 (volume : Measure E) := Lp.memLp (normalSliceEmbedding (E := E) w)
  let a0 : NormalSliceInterval := ⟨0, by norm_num⟩
  filter_upwards [normalSliceEmbedding_ae_tendsto_average_norm_sub w,
    normalSliceEmbedding_eval_ae w a0] with y hy htrace
  change Tendsto (fun r : ℝ => ⨍ z in ball y r, ‖F z - F y‖) (𝓝[>] 0) (𝓝 0) at hy
  change F y a0 = TauCeti.W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0 w y at htrace
  intro ε hε
  obtain ⟨δ₀, hδ₀, hδcont⟩ := Metric.continuousAt_iff.1
    (F y).continuous.continuousAt (ε / 3) (by positivity)
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (⨍ z in ball y r, ‖F z - F y‖) < ε / 3 :=
    hy.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨δ₁, hδ₁, hδ₁small⟩ := Metric.mem_nhdsWithin_iff.1 hsmall
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, ?_⟩
  intro r hr hrδ t ht
  have hdist : dist t a0 < δ₀ := by
    simpa only [Subtype.dist_eq, Real.dist_eq, a0, sub_zero] using
      ht.trans (hrδ.trans_le (min_le_left _ _))
  have htcont : |F y t - F y a0| < ε / 3 := by
    simpa only [Real.dist_eq] using hδcont hdist
  have hBpos := measure_ball_pos (volume : Measure E) y hr
  have hBfin : volume (ball y r) ≠ ⊤ := measure_ball_ne_top
  have : IsFiniteMeasure ((volume : Measure E).restrict (ball y r)) :=
    isFiniteMeasure_restrict.2 hBfin
  have hG : IntegrableOn
      (fun z => ‖F z - F y‖) (ball y r) := by
    have hFB : MemLp F 2 ((volume : Measure E).restrict (ball y r)) := hF.restrict _
    exact ((hFB.integrable (by norm_num)).sub (integrable_const _)).norm
  have hint : (∫ z in ball y r,
      |F z t -
        TauCeti.W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0 w y|) ≤
      ∫ z in ball y r, ‖F z - F y‖ + ε / 3 := by
    apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
      (hG.add (integrable_const _))
    apply ae_of_all
    intro z
    rw [← htrace]
    change |F z t - F y a0| ≤ _
    calc
      _ ≤ |F z t - F y t| +
          |F y t - F y a0| := abs_sub_le _ _ _
      _ ≤ ‖F z - F y‖ + ε / 3 :=
        add_le_add (by simpa only [ContinuousMap.sub_apply, Real.norm_eq_abs] using
          (F z - F y).norm_coe_le_norm t) htcont.le
  have hmul := mul_le_mul_of_nonneg_left hint
    (inv_nonneg.2 (ENNReal.toReal_nonneg (a := volume (ball y r))))
  rw [integral_add hG (integrable_const _), integral_const,
    measureReal_restrict_apply_univ, measureReal_def, smul_eq_mul, mul_add,
    ← mul_assoc, inv_mul_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨hBpos.ne', hBfin⟩), one_mul]
    at hmul
  have havg : (volume (ball y r)).toReal⁻¹ *
      (∫ z in ball y r, ‖F z - F y‖) < ε / 3 := by
    have hrmem : r ∈ ball 0 δ₁ := by
      simpa only [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos hr] using
        hrδ.trans_le (min_le_right _ _)
    have h := hδ₁small ⟨hrmem, hr⟩
    change (⨍ z in ball y r, ‖F z - F y‖) < ε / 3 at h
    simpa only [setAverage_eq, measureReal_def, smul_eq_mul] using h
  exact hmul.trans_lt (by linarith only [havg, hε])

/-- The flat Sobolev trace is the limit of iterated mean absolute deviations over
shrinking symmetric product neighborhoods. -/
theorem hyperplaneTrace_ae_tendsto_iterated_mean
    (w : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2) :
    ∀ᵐ y ∂(volume : Measure E), Tendsto (fun r : ℝ =>
      (volume (Ioo (-r) r)).toReal⁻¹ *
        ∫ t in Ioo (-r) r, (volume (ball y r)).toReal⁻¹ *
          ∫ z in ball y r, |TauCeti.W1p.value w (WithLp.toLp 2 (t, z)) -
            TauCeti.W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0 w y|)
      (𝓝[>] 0) (𝓝 0) := by
  let U : WithLp 2 (ℝ × E) → ℝ := TauCeti.W1p.value w
  let T : E → ℝ :=
    TauCeti.W1p.hyperplaneTrace (E := E) (p := 2) ENNReal.ofNat_ne_top 0 w
  let F : E → C(NormalSliceInterval, ℝ) := normalSliceEmbedding (E := E) w
  have hrep : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ z ∂(volume : Measure E),
      ∀ h : t ∈ Icc (-1 : ℝ) 1, U (WithLp.toLp 2 (t, z)) = F z ⟨t, h⟩ := by
    have hprod := (WithLp.volume_preserving_toLp ℝ E).quasiMeasurePreserving.ae
      (normalSliceEmbedding_represents w)
    exact Measure.ae_ae_of_ae_prod hprod
  filter_upwards [normalSliceEmbedding_ae_uniform_normal_means w] with y hy
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ, hδ, hsmall⟩ := hy (ε / 2) (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min hδ zero_lt_one))] with r hr hrr
  have hrδ : r < δ := hrr.trans_le (min_le_left _ _)
  have hr1 : r < 1 := hrr.trans_le (min_le_right _ _)
  have hpos : 0 < (volume : Measure ℝ) (Ioo (-r) r) :=
    isOpen_Ioo.measure_pos (μ := volume) ⟨0, ⟨neg_lt_zero.2 hr, hr⟩⟩
  have hfin : (volume : Measure ℝ) (Ioo (-r) r) ≠ ⊤ :=
    (measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top |>.ne
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (-r) r)) :=
    isFiniteMeasure_restrict.2 hfin
  have hinner : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo (-r) r),
      (volume (ball y r)).toReal⁻¹ *
        (∫ z in ball y r, |U (WithLp.toLp 2 (t, z)) - T y|) ≤ ε / 2 := by
    filter_upwards [ae_restrict_of_ae hrep, ae_restrict_mem measurableSet_Ioo]
      with t ht htI
    have htabs : |t| < r := abs_lt.2 htI
    have htJ : t ∈ Icc (-1 : ℝ) 1 := by
      constructor <;> linarith only [htI.1, htI.2, hr1]
    have heq : (∫ z in ball y r, |U (WithLp.toLp 2 (t, z)) - T y|) =
        ∫ z in ball y r, |F z ⟨t, htJ⟩ - T y| := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae ht] with z hz
      rw [hz htJ]
    rw [heq]
    exact (hsmall r hr hrδ ⟨t, htJ⟩ htabs).le
  have hn (t : ℝ) : 0 ≤ (volume (ball y r)).toReal⁻¹ *
      ∫ z in ball y r, |U (WithLp.toLp 2 (t, z)) - T y| :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg fun _ => abs_nonneg _)
  have hint := integral_mono_of_nonneg (ae_of_all _ hn) (integrable_const (ε / 2)) hinner
  have hmul := mul_le_mul_of_nonneg_left hint
    (inv_nonneg.2 (ENNReal.toReal_nonneg (a := volume (Ioo (-r) r))))
  rw [integral_const, measureReal_restrict_apply_univ, measureReal_def, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ (ENNReal.toReal_ne_zero.2 ⟨hpos.ne', hfin⟩), one_mul]
    at hmul
  have hnouter : 0 ≤ (volume (Ioo (-r) r)).toReal⁻¹ *
      ∫ t in Ioo (-r) r, (volume (ball y r)).toReal⁻¹ *
        ∫ z in ball y r, |U (WithLp.toLp 2 (t, z)) - T y| :=
    mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) (integral_nonneg hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnouter]
  exact hmul.trans_lt (half_lt_self hε)

end EyringKramer

end
