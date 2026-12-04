/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.GaussianIntegration.Defs

import EyringKramer.GaussianIntegration.Integration
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Gaussian estimates for cubic envelopes

Apply the Gaussian remainder and tail estimates to a cubic with a quartic perturbation
of either sign on a common fixed ball.
-/

public section

open MeasureTheory Set Topology

namespace EyringKramer

/-- Both signed quartic perturbations of a cubic satisfy the Gaussian estimates on one fixed
ball. The symmetric remainder has the quartic rate whenever the envelope has quartic size. -/
theorem gaussian_integration_envelopes
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : QuadraticForm ℝ E) (hF : F.PosDef) (P : E [×3]→L[ℝ] ℝ) (C : ℝ) :
    ∃ D : Set E, IsGaussianDomain D ∧
      (∃ K c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        |(∫ x in D, Real.exp (-F x / ε) ∂μ) - (∫ x, Real.exp (-F x / ε) ∂μ)| ≤
          K * Real.exp (-c / ε) * (∫ x, Real.exp (-F x / ε) ∂μ)) ∧
      ∀ χ : E → ℝ, IsGaussianCutoff χ →
        (∃ K : ℝ, ∀ τ : ℝ, (τ = 1 ∨ τ = -1) →
          ((∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
            |(∫ x in D, χ x * Real.exp (-F x / ε) *
              Real.exp (σ * (P (fun _ ↦ x) + τ * C * ‖x‖ ^ 4) / ε) ∂μ) /
                (∫ x in D, Real.exp (-F x / ε) ∂μ) - 1| ≤ K * ε) ∧
          (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
            |(∫ x in D, χ x * Real.exp (-F x / ε) *
              (Real.exp ((P (fun _ ↦ x) + τ * C * ‖x‖ ^ 4) / ε) +
                Real.exp (-(P (fun _ ↦ x) + τ * C * ‖x‖ ^ 4) / ε) - 2) ∂μ) /
                (∫ x in D, Real.exp (-F x / ε) ∂μ)| ≤ K * ε))) ∧
        (∀ C₄ : ℝ, ∃ K : ℝ, ∀ τ : ℝ, (τ = 1 ∨ τ = -1) →
          (∀ x ∈ D, |P (fun _ ↦ x) + τ * C * ‖x‖ ^ 4| ≤ C₄ * ‖x‖ ^ 4) →
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          |(∫ x in D, χ x * Real.exp (-F x / ε) *
            (Real.exp ((P (fun _ ↦ x) + τ * C * ‖x‖ ^ 4) / ε) +
              Real.exp (-(P (fun _ ↦ x) + τ * C * ‖x‖ ^ 4) / ε) - 2) ∂μ) /
              (∫ x in D, Real.exp (-F x / ε) ∂μ)| ≤ K * ε ^ 2) := by
  obtain ⟨δ, hδ, hGaussian⟩ := gaussian_integration μ F hF
  let B := (QuadraticMap.associated (R := ℝ) F).toContinuousBilinearMap
  have hB (x : E) : B x x = F x := by
    simp only [B, LinearMap.toContinuousBilinearMap_apply, QuadraticMap.associated_eq_self_apply]
  obtain ⟨a, ha, hcoercive⟩ :=
    (isCompact_singleton (x := (0 : ℝ))).exists_pos_forall_mul_norm_sq_le
      (b := fun _ ↦ B) continuousOn_const (fun _ _ x hx ↦ by
        rw [hB]
        exact hF x hx)
  have hF_lower (x : E) : a * ‖x‖ ^ 2 ≤ F x := by
    rw [← hB x]
    exact hcoercive 0 (mem_singleton _) x
  -- The factor left after extracting the squared norm tends to zero at the origin.
  let s : Set E := {x | ‖P‖ * ‖x‖ + |C| * ‖x‖ ^ 2 < a / 4}
  have hs : IsOpen s := isOpen_lt (by fun_prop) continuous_const
  have hzero : (0 : E) ∈ s := by
    change ‖P‖ * ‖(0 : E)‖ + |C| * ‖(0 : E)‖ ^ 2 < a / 4
    simpa only [norm_zero, mul_zero, zero_pow two_ne_zero, zero_add] using
      div_pos ha (by norm_num : (0 : ℝ) < 4)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hzero)
  let D := Metric.ball (0 : E) (min (δ P |C|) r)
  have hD : IsGaussianDomain D := isGaussianDomain_ball (lt_min (hδ P |C|) hr)
  have hDδ : D ⊆ Metric.ball 0 (δ P |C|) := Metric.ball_subset_ball (min_le_left _ _)
  let R (τ : ℝ) (x : E) := P (fun _ ↦ x) + τ * C * ‖x‖ ^ 4
  have hR (τ : ℝ) : AEStronglyMeasurable (R τ) (μ.restrict D) := by
    have hP : Continuous (fun x : E ↦ P (fun _ ↦ x)) :=
      P.cont.comp (continuous_pi fun _ ↦ continuous_id)
    exact (hP.add ((continuous_norm.pow 4).const_mul (τ * C))).aestronglyMeasurable
  have habs (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) (x : E) :
      |τ * C * ‖x‖ ^ 4| = |C| * ‖x‖ ^ 4 := by
    have hτabs : |τ| = 1 := by
      rcases hτ with rfl | rfl
      · exact abs_one
      · rw [abs_neg, abs_one]
    simp only [abs_mul, hτabs, one_mul, abs_of_nonneg (pow_nonneg (norm_nonneg x) 4)]
  have hdiff (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) :
      ∀ x ∈ D, |R τ x - P (fun _ ↦ x)| ≤ |C| * ‖x‖ ^ 4 := by
    intro x _
    dsimp only [R]
    rw [add_sub_cancel_left, habs τ hτ]
  have hsmall (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) : ∀ x ∈ D, |R τ x| ≤ F x / 4 := by
    intro x hx
    have hDr : D ⊆ Metric.ball 0 r := Metric.ball_subset_ball (min_le_right _ _)
    have hxsmall : ‖P‖ * ‖x‖ + |C| * ‖x‖ ^ 2 < a / 4 := hball (hDr hx)
    have hP : |P (fun _ ↦ x)| ≤ ‖P‖ * ‖x‖ ^ 3 := by
      simpa only [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        using P.le_opNorm (fun _ ↦ x)
    calc
      |R τ x| ≤ |P (fun _ ↦ x)| + |τ * C * ‖x‖ ^ 4| := abs_add_le _ _
      _ ≤ ‖P‖ * ‖x‖ ^ 3 + |C| * ‖x‖ ^ 4 := by
        rw [habs τ hτ]
        exact add_le_add hP le_rfl
      _ = (‖P‖ * ‖x‖ + |C| * ‖x‖ ^ 2) * ‖x‖ ^ 2 := by ring
      _ ≤ a / 4 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hxsmall.le (sq_nonneg _)
      _ = (a * ‖x‖ ^ 2) / 4 := by ring
      _ ≤ F x / 4 := div_le_div_of_nonneg_right (hF_lower x) (by norm_num)
  obtain ⟨⟨K, c, hc, htail⟩, hratios⟩ := hGaussian D hD
  obtain ⟨hmean_square, hquartic⟩ := hratios P |C| hDδ
  refine ⟨D, hD, ⟨K, c, hc, htail P |C| hDδ⟩, fun χ hχ ↦ ?_⟩
  obtain ⟨K₁, hK₁⟩ := hmean_square χ hχ
  refine ⟨⟨K₁, fun τ hτ ↦ hK₁ (R τ) (hR τ) (hdiff τ hτ) (hsmall τ hτ)⟩, fun C₄ ↦ ?_⟩
  obtain ⟨K₂, hK₂⟩ := hquartic χ hχ C₄
  exact ⟨K₂, fun τ hτ ↦ hK₂ (R τ) (hR τ) (hdiff τ hτ) (hsmall τ hτ)⟩

end EyringKramer

end
