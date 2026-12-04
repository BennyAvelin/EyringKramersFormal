/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Setting.FlatTraceMean
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Ball characterization of the flat Sobolev trace

Comparison with product neighborhoods converts the continuous-slice differentiation
theorem into convergence of full-ball mean absolute deviations from the Sobolev trace
at almost every point of the hyperplane.
-/

public noncomputable section

open MeasureTheory Filter Topology Set Metric

namespace EyringKramer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem product_ball_volume_ratio (y : E) {r : ℝ} (hr : 0 < r) :
    (volume (Ioo (-r) r)).toReal * (volume (ball y r)).toReal =
      (2 * (volume (ball (0 : E) 1)).toReal /
        (volume (ball (0 : WithLp 2 (ℝ × E)) 1)).toReal) *
      (volume (ball (WithLp.toLp 2 ((0 : ℝ), y)) r)).toReal := by
  have hdim : Module.finrank ℝ (WithLp 2 (ℝ × E)) = Module.finrank ℝ E + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq, Module.finrank_prod]
    simp only [Module.finrank_self, Nat.add_comm]
  change volume.real (Ioo (-r) r) * volume.real (ball y r) = _ *
    volume.real (ball (WithLp.toLp 2 ((0 : ℝ), y)) r)
  rw [Real.volume_real_Ioo_of_le (by linarith only [hr]),
    Measure.addHaar_real_ball_of_pos volume y hr,
    Measure.addHaar_real_ball_of_pos volume (WithLp.toLp 2 ((0 : ℝ), y)) hr, hdim, pow_succ]
  have hv := ENNReal.toReal_ne_zero.2
    ⟨(measure_ball_pos (volume : Measure (WithLp 2 (ℝ × E))) 0 zero_lt_one).ne',
      measure_ball_ne_top⟩
  change _ = 2 * volume.real (ball (0 : E) 1) /
    volume.real (ball (0 : WithLp 2 (ℝ × E)) 1) * _
  simp only [measureReal_def]
  field_simp [hv]
  ring

/-- A flat Sobolev trace is recovered by full ambient ball means at almost every
point of the hyperplane. -/
theorem hyperplaneTrace_ae_tendsto_ball_mean
    (w : TauCeti.W1p (volume : Measure (WithLp 2 (ℝ × E))) ⊤ 2) :
    ∀ᵐ y ∂(volume : Measure E), Tendsto (fun r : ℝ =>
      (volume (ball (WithLp.toLp 2 ((0 : ℝ), y)) r)).toReal⁻¹ *
        ∫ z in ball (WithLp.toLp 2 ((0 : ℝ), y)) r,
          |TauCeti.W1p.value w z -
            TauCeti.W1p.hyperplaneTrace (p := 2) ENNReal.ofNat_ne_top 0 w y|)
      (𝓝[>] 0) (𝓝 0) := by
  let U : WithLp 2 (ℝ × E) → ℝ := TauCeti.W1p.value w
  let T : E → ℝ := TauCeti.W1p.hyperplaneTrace (p := 2) ENNReal.ofNat_ne_top 0 w
  let K : ℝ := 2 * volume.real (ball (0 : E) 1) /
    volume.real (ball (0 : WithLp 2 (ℝ × E)) 1)
  have hU : MemLp (U ∘ WithLp.toLp 2) 2 (volume : Measure (ℝ × E)) :=
    (TauCeti.W1p.memLp_value w).comp_measurePreserving
      (WithLp.volume_preserving_toLp ℝ E)
  filter_upwards [hyperplaneTrace_ae_tendsto_iterated_mean w] with y hy
  have hlim := hy.const_mul K
  simp only [mul_zero] at hlim
  apply squeeze_zero' _ _ hlim
  · exact Eventually.of_forall fun r =>
      mul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
        (integral_nonneg fun _ => abs_nonneg _)
  filter_upwards [self_mem_nhdsWithin] with r hr
  change 0 < r at hr
  let R : Set (ℝ × E) := Ioo (-r) r ×ˢ ball y r
  let B : Set (WithLp 2 (ℝ × E)) := ball (WithLp.toLp 2 ((0 : ℝ), y)) r
  have hRfin : (volume : Measure (ℝ × E)) R ≠ ⊤ := by
    change (volume : Measure (ℝ × E)) (Ioo (-r) r ×ˢ ball y r) ≠ ⊤
    rw [MeasureTheory.Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_ball_ne_top (μ := volume))
  have : IsFiniteMeasure ((volume : Measure (ℝ × E)).restrict R) :=
    isFiniteMeasure_restrict.2 hRfin
  have hInt : IntegrableOn (fun z : ℝ × E => |U (WithLp.toLp 2 z) - T y|) R :=
    (((hU.restrict R).integrable (by norm_num)).sub (integrable_const _)).norm
  have hsub : WithLp.toLp 2 ⁻¹' B ⊆ R := by
    intro z hz
    have hn : ‖WithLp.toLp 2 z - WithLp.toLp 2 ((0 : ℝ), y)‖ < r :=
      mem_ball_iff_norm.1 hz
    have ht := (WithLp.norm_fst_le (x := WithLp.toLp 2 z - WithLp.toLp 2 ((0 : ℝ), y))).trans_lt hn
    have hz' := (WithLp.norm_snd_le (x := WithLp.toLp 2 z - WithLp.toLp 2 ((0 : ℝ), y))).trans_lt hn
    refine ⟨?_, ?_⟩
    · simpa only [WithLp.sub_fst, WithLp.toLp_fst, sub_zero, Real.norm_eq_abs,
        abs_lt, mem_Ioo] using ht
    · simpa only [WithLp.sub_snd, WithLp.toLp_snd, mem_ball_iff_norm] using hz'
  have hint : (∫ z in B, |U z - T y|) ≤
      ∫ z in R, |U (WithLp.toLp 2 z) - T y| := by
    rw [← (WithLp.volume_preserving_toLp ℝ E).setIntegral_preimage_emb
      (MeasurableEquiv.toLp 2 (ℝ × E)).measurableEmbedding]
    exact setIntegral_mono_set hInt (ae_of_all _ fun _ => abs_nonneg _)
      (Eventually.of_forall hsub)
  have hprod : (∫ z in R, |U (WithLp.toLp 2 z) - T y|) =
      ∫ t in Ioo (-r) r, ∫ z in ball y r,
        |U (WithLp.toLp 2 (t, z)) - T y| := by
    exact setIntegral_prod _ (by simpa only [MeasureTheory.Measure.volume_eq_prod] using hInt)
  have hratio := product_ball_volume_ratio y hr
  have hA : (volume (ball y r)).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨(measure_ball_pos volume y hr).ne', measure_ball_ne_top⟩
  have hB : (volume B).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2
      ⟨(measure_ball_pos volume (WithLp.toLp 2 ((0 : ℝ), y)) hr).ne',
        measure_ball_ne_top⟩
  have hI : (volume (Ioo (-r) r)).toReal ≠ 0 := by
    rw [← measureReal_def, Real.volume_real_Ioo_of_le (by linarith only [hr])]
    linarith only [hr]
  have hinv : (volume B).toReal⁻¹ = K *
      ((volume (Ioo (-r) r)).toReal⁻¹ * (volume (ball y r)).toReal⁻¹) := by
    change _ = K * (volume B).toReal at hratio
    field_simp
    nlinarith only [hratio]
  have hmul := mul_le_mul_of_nonneg_left hint
    (inv_nonneg.2 (ENNReal.toReal_nonneg (a := volume B)))
  rw [hprod, hinv] at hmul
  change (volume B).toReal⁻¹ * _ ≤ _
  rw [hinv]
  simpa only [integral_const_mul, mul_assoc] using hmul

end EyringKramer

end
