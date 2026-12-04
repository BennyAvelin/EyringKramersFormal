/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Setting.FlatTraceBalls
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Transport of ball mean deviations

A volume-preserving Lipschitz homeomorphism transports vanishing ball mean absolute
deviations of locally integrable functions under pullback. If a set occupies a fixed
positive fraction of each sufficiently small ball, the mean deviation over its
intersection with the ball also tends to zero.
-/

public noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped NNReal

namespace EyringKramer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Normalized mean absolute deviation over an ambient ball. -/
@[expose] def ballMeanDeviation (u : E → ℝ) (c : ℝ) (x : E) (r : ℝ) : ℝ :=
  (volume (ball x r)).toReal⁻¹ * ∫ z in ball x r, |u z - c|

/-- Almost-everywhere changes of the ambient representative preserve every ball mean. -/
theorem ballMeanDeviation_congr {u v : E → ℝ} (h : u =ᵐ[volume] v)
    (c : ℝ) (x : E) (r : ℝ) :
    ballMeanDeviation u c x r = ballMeanDeviation v c x r := by
  unfold ballMeanDeviation
  congr 1
  exact integral_congr_ae (ae_restrict_of_ae (h.fun_comp fun a => |a - c|))

/-- A volume-preserving Lipschitz homeomorphism transports vanishing ball means. -/
theorem tendsto_ballMeanDeviation_comp
    (e : E ≃ₜ E) (he : MeasurePreserving e volume volume)
    {K : ℝ≥0} (hK : 0 < K) (hLip : LipschitzWith K e)
    {u : E → ℝ} (hu : LocallyIntegrable u) {x : E} {c : ℝ}
    (hlim : Tendsto (ballMeanDeviation u c (e x)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (ballMeanDeviation (u ∘ e) c x) (𝓝[>] 0) (𝓝 0) := by
  have hKreal : 0 < (K : ℝ) := hK
  have hradius : Tendsto (fun r : ℝ => (K : ℝ) * r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · simpa only [mul_zero, id_eq] using
        (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds :
          Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact mul_pos hKreal hr
  have hboundlim := (hlim.comp hradius).const_mul ((K : ℝ) ^ Module.finrank ℝ E)
  simp only [mul_zero] at hboundlim
  apply squeeze_zero' _ _ hboundlim
  · exact Eventually.of_forall fun r =>
      mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
        (integral_nonneg fun _ => abs_nonneg _)
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  have hKr : 0 < (K : ℝ) * r := mul_pos hKreal hr
  have hInt : IntegrableOn (fun z => |u z - c|) (ball (e x) (K * r)) :=
    ((hu.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall |>.sub
      (integrableOn_const (measure_ball_ne_top))) |>.norm
  have hsub : ball x r ⊆ e ⁻¹' ball (e x) (K * r) := by
    intro z hz
    exact (hLip.dist_le_mul z x).trans_lt (mul_lt_mul_of_pos_left hz hKreal)
  have hcompInt : IntegrableOn (fun z => |u (e z) - c|)
      (e ⁻¹' ball (e x) (K * r)) :=
    (he.restrict_preimage measurableSet_ball).integrable_comp_of_integrable hInt
  have hmono := setIntegral_mono_set hcompInt (ae_of_all _ fun _ => abs_nonneg _)
    (Eventually.of_forall hsub)
  rw [he.setIntegral_preimage_emb e.measurableEmbedding
    (fun z => |u z - c|) (ball (e x) (K * r))] at hmono
  have hvol : (volume (ball (e x) (K * r))).toReal =
      (K : ℝ) ^ Module.finrank ℝ E * (volume (ball x r)).toReal := by
    change volume.real _ = _ * volume.real _
    rw [Measure.addHaar_real_ball_of_pos volume (e x) hKr,
      Measure.addHaar_real_ball_of_pos volume x hr, mul_pow]
    ring
  have hv : (volume (ball x r)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨(measure_ball_pos volume x hr).ne', measure_ball_ne_top⟩
  have hpow : (K : ℝ) ^ Module.finrank ℝ E ≠ 0 := pow_ne_zero _ hKreal.ne'
  have hinv : (volume (ball x r)).toReal⁻¹ =
      (K : ℝ) ^ Module.finrank ℝ E * (volume (ball (e x) (K * r))).toReal⁻¹ := by
    rw [hvol, mul_inv]
    field_simp
  have hmul := mul_le_mul_of_nonneg_left hmono
    (inv_nonneg.2 (ENNReal.toReal_nonneg (a := volume (ball x r))))
  change (volume (ball x r)).toReal⁻¹ * _ ≤ _
  simpa only [ballMeanDeviation, Function.comp_apply, ← mul_assoc, ← hinv] using hmul

/-- Positive volume density transfers an ambient ball limit to one-sided means. -/
theorem tendsto_boundaryMean_of_ballMean
    {D : Set E} {u : E → ℝ} (hu : LocallyIntegrable u) {x : E} {c : ℝ}
    {κ : ℝ≥0} (hκ : 0 < κ)
    (hdens : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (κ : ENNReal) * volume (ball x r) ≤ volume (D ∩ ball x r))
    (hlim : Tendsto (ballMeanDeviation u c x) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => (volume (D ∩ ball x r)).toReal⁻¹ *
      ∫ z in D ∩ ball x r, |u z - c|) (𝓝[>] 0) (𝓝 0) := by
  have hκreal : 0 < (κ : ℝ) := hκ
  have hboundlim := hlim.const_mul (κ : ℝ)⁻¹
  simp only [mul_zero] at hboundlim
  apply squeeze_zero' _ _ hboundlim
  · exact Eventually.of_forall fun r =>
      mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
        (integral_nonneg fun _ => abs_nonneg _)
  filter_upwards [self_mem_nhdsWithin, hdens] with r hr hden
  change 0 < r at hr
  have hBall : (volume (ball x r)).toReal > 0 :=
    ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_ne_top
  have hDfin : volume (D ∩ ball x r) ≠ ⊤ :=
    (measure_mono inter_subset_right).trans_lt (lt_top_iff_ne_top.2 measure_ball_ne_top) |>.ne
  have hreal : (κ : ℝ) * (volume (ball x r)).toReal ≤
      (volume (D ∩ ball x r)).toReal := by
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal] using
      (ENNReal.toReal_mono hDfin hden)
  have hinv := inv_anti₀ (mul_pos hκreal hBall) hreal
  rw [mul_inv] at hinv
  have hInt : IntegrableOn (fun z => |u z - c|) (ball x r) :=
    ((hu.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall |>.sub (integrableOn_const measure_ball_ne_top)) |>.norm
  have hmono : (∫ z in D ∩ ball x r, |u z - c|) ≤
      ∫ z in ball x r, |u z - c| :=
    setIntegral_mono_set hInt (ae_of_all _ fun _ => abs_nonneg _)
      (Eventually.of_forall inter_subset_right)
  calc
    _ ≤ (volume (D ∩ ball x r)).toReal⁻¹ *
        (∫ z in ball x r, |u z - c|) :=
      mul_le_mul_of_nonneg_left hmono (inv_nonneg.2 ENNReal.toReal_nonneg)
    _ ≤ ((κ : ℝ)⁻¹ * (volume (ball x r)).toReal⁻¹) *
        (∫ z in ball x r, |u z - c|) :=
      mul_le_mul_of_nonneg_right hinv (integral_nonneg fun _ => abs_nonneg _)
    _ = _ := by rw [ballMeanDeviation, mul_assoc]

end EyringKramer

end
