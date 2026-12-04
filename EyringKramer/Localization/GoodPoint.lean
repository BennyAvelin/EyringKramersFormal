/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects

import EyringKramer.Localization.Cutoffs
import EyringKramer.Localization.LogNormalization
import EyringKramer.Poisson.Variational
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.MeasureTheory.Measure.OpenPos

/-! # A point with controlled normalized logarithm on each interior ball
-/

public noncomputable section

open Filter MeasureTheory Set Topology

namespace EyringKramer.Localization

local notation "𝓔(" d ")" => EuclideanSpace ℝ (Fin d)

/-- The mean absolute normalized logarithm is exponentially small on each interior noise-radius
ball. At some point of the ball the absolute logarithm is at most one. -/
theorem normalized_poisson_good_point {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (K : Set (𝓔(d))) (hK : IsCompact K) (hKA : Tm.A ∪ {V.mA} ⊆ K) (h₀ b₁ b₂ b₃ : ℝ)
    (hlevels : h₀ < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < V.U V.z)
    (hreg : ∀ t ∈ ({h₀, b₁, b₂, b₃} : Set ℝ), ∀ x : 𝓔(d), V.U x = t → fderiv ℝ V.U x ≠ 0)
    (hKQ : K ⊆ wellSublevel V h₀) (W : Set (𝓔(d))) (_hW : IsOpen W) (_hKW : K ⊆ W)
    (hWQ : closure W ⊆ wellSublevel V h₀) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, ∀ (T : C(𝓔(d), ℝ))
      (g : 𝓔(d) → 𝓔(d)) (_hT : IsWeakPoissonSolution Tm ε T g), (ε : ℝ) ≤ ε₀ →
      ∀ δ > 0, ∀ x₀ ∈ W,
        (⨍ x in Metric.ball x₀ (ε : ℝ), |Real.log (normalizedPoisson (wellSublevel V h₀) T δ x)|)
          ≤ C * (ε : ℝ)⁻¹ ^ d * Real.exp (-(b₁ - h₀) / (2 * (ε : ℝ))) ∧
        ∃ x ∈ Metric.ball x₀ (ε : ℝ),
          |Real.log (normalizedPoisson (wellSublevel V h₀) T δ x)| ≤ 1 := by
  let Q := wellSublevel V h₀
  have hQopen : IsOpen Q :=
    isOpen_wellSublevel V h₀
  obtain ⟨⟨θ, hθ⟩, hcutoff⟩ := exists_flatness_cutoff V Tm K hK hKA h₀ b₁ b₂ b₃ hlevels hreg hKQ
  obtain ⟨_, hcompact, _, hone, _⟩ := hcutoff θ hθ
  have hQcompact : IsCompact (closure Q) :=
    isCompact_closure_wellSublevel V hcompact hone
  have hWcompact := hQcompact.of_isClosed_subset isClosed_closure (hWQ.trans subset_closure)
  obtain ⟨ρ, hρ, hthick⟩ := hWcompact.exists_thickening_subset_open hQopen hWQ
  obtain ⟨A, hA, hnorm⟩ := poisson_log_normalization V Tm K hK hKA h₀ b₁ b₂ b₃ hlevels hreg hKQ
  let μ : Measure (𝓔(d)) := volume
  let B₁ := Metric.ball (0 : 𝓔(d)) 1
  let C := (μ.real B₁)⁻¹ * A
  have hB₁pos : 0 < μ.real B₁ := ENNReal.toReal_pos
    (Metric.measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hC : 0 < C := mul_pos (inv_pos.mpr hB₁pos) hA
  let a := (b₁ - h₀) / 2
  have ha : 0 < a := half_pos (sub_pos.mpr hlevels.1)
  have hexp (t : ℝ) : -a * t⁻¹ = -(b₁ - h₀) / (2 * t) := by
    rw [← div_div, neg_div, div_eq_mul_inv]
  have hdecay : Tendsto (fun t : ℝ => C * t⁻¹ ^ d * Real.exp (-(b₁ - h₀) / (2 * t)))
      (𝓝[>] 0) (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d : ℝ) a ha).comp
      tendsto_inv_nhdsGT_zero).const_mul C
    simpa only [Function.comp_apply, Real.rpow_natCast, hexp, mul_zero, mul_assoc] using h
  obtain ⟨η, hη, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hdecay.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨C, hC, min ρ η, lt_min hρ hη, ?_⟩
  intro ε T g hT hε δ hδ x₀ hx₀
  have hεpos := noise_pos ε
  let B := Metric.ball x₀ (ε : ℝ)
  have hBQ : B ⊆ Q := fun x hx =>
    hthick (Metric.mem_thickening_iff.mpr ⟨x₀, subset_closure hx₀,
      (Metric.mem_ball.mp hx).trans_le (hε.trans (min_le_left _ _))⟩)
  have hTnonneg : ∀ x, 0 ≤ T x :=
    (Continuous.ae_le_iff_le μ continuous_const T.continuous).mp
      ((ae_gibbs_iff V ε).mp (Poisson.weak_poisson_nonneg V Tm ε T g hT))
  have hden (x : 𝓔(d)) : 0 < T x + δ := add_pos_of_nonneg_of_pos (hTnonneg x) hδ
  have hscale : poissonLogScale Q T δ ≠ 0 := (Real.exp_pos _).ne'
  let f : 𝓔(d) → ℝ := fun x => |Real.log (normalizedPoisson Q T δ x)|
  have hlog (x : 𝓔(d)) :
      f x = |poissonLog T δ x - Real.log (poissonLogScale Q T δ)| := by
    change |Real.log (normalizedPoisson Q T δ x)| = _
    rw [normalizedPoisson, poissonLog, Real.log_div (hden x).ne' hscale]
  have hf : Continuous f := by
    rw [funext hlog]
    exact (((T.continuous.add continuous_const).log
      (fun x => (hden x).ne')).sub continuous_const).abs
  have hfQ : IntegrableOn f Q μ :=
    (hf.continuousOn.integrableOn_compact hQcompact).mono_set subset_closure
  have hI : (∫ x in B, f x ∂μ) ≤ A * Real.exp (-(b₁ - h₀) / (2 * (ε : ℝ))) := by
    calc
      (∫ x in B, f x ∂μ) ≤ ∫ x in Q, f x ∂μ :=
        integral_mono_measure (Measure.restrict_mono hBQ le_rfl)
          (Eventually.of_forall fun x => abs_nonneg _) hfQ
      _ ≤ _ := by simpa only [hlog] using (hnorm ε T g hT δ hδ).1
  have hvolume : μ.real B = (ε : ℝ) ^ d * μ.real B₁ := by
    rw [measureReal_def, μ.addHaar_ball_of_pos x₀ hεpos, finrank_euclideanSpace_fin,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hεpos.le _), ← measureReal_def]
  have havg : (⨍ x in B, f x ∂μ) ≤ C * (ε : ℝ)⁻¹ ^ d * Real.exp (-(b₁ - h₀) / (2 * (ε : ℝ))) := by
    rw [setAverage_eq, smul_eq_mul]
    calc
      (μ.real B)⁻¹ * (∫ x in B, f x ∂μ) ≤
          (μ.real B)⁻¹ * (A * Real.exp (-(b₁ - h₀) / (2 * (ε : ℝ)))) :=
        mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr ENNReal.toReal_nonneg)
      _ = _ := by rw [hvolume, mul_inv, ← inv_pow]; dsimp [C]; ring
  refine ⟨havg, ?_⟩
  obtain ⟨x, hx, hxf⟩ := exists_le_setAverage (Metric.measure_ball_pos μ x₀ hεpos).ne'
    measure_ball_lt_top.ne (hfQ.mono_set hBQ)
  have hbound := hsmall (show (ε : ℝ) ∈ Ioc 0 η from ⟨hεpos, hε.trans (min_le_right _ _)⟩)
  exact ⟨x, hx, (hxf.trans havg).trans hbound.le⟩

end EyringKramer.Localization

end
