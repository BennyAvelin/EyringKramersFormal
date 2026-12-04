/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.GaussianIntegration.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Distribution.TemperateGrowth
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Gaussian moments and tails

Bound Gaussian moments and tails for any additive Haar measure on a
finite-dimensional real normed space with a positive-definite quadratic exponent.
-/

public section

open MeasureTheory Filter Topology Set
open scoped ZeroAtInfty

namespace EyringKramer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem continuous_quadratic (F : QuadraticForm ℝ E) : Continuous F := by
  let : IsModuleTopology ℝ E := isModuleTopologyOfFiniteDimensional
  have h := (IsModuleTopology.continuous_bilinear_of_finite_left
    (QuadraticMap.associated (R := ℝ) F)).comp (continuous_id.prodMk continuous_id)
  simpa only [Function.comp_def, id_eq, QuadraticMap.associated_eq_self_apply] using h

private theorem quadratic_lower_bound (F : QuadraticForm ℝ E) (hF : F.PosDef) :
    ∃ a : ℝ, 0 < a ∧ ∀ x : E, a * ‖x‖ ^ 2 ≤ F x := by
  obtain ⟨a, ha, h⟩ := (isCompact_sphere (0 : E) 1).exists_forall_le'
    (continuous_quadratic F).continuousOn (a := 0) (by
      intro x hx
      apply hF
      have hx' : ‖x‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hx
      intro hzero
      simp only [hzero, norm_zero] at hx'
      norm_num at hx')
  refine ⟨a, ha, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp only [hx, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
      QuadraticMap.map_zero, le_refl]
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hunit : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := norm_smul_inv_norm hx
  have hb := h ((‖x‖⁻¹ : ℝ) • x) (by
    simpa only [Metric.mem_sphere, dist_zero_right] using hunit)
  rw [QuadraticMap.map_smul, smul_eq_mul] at hb
  calc
    a * ‖x‖ ^ 2 ≤ ((‖x‖⁻¹ * ‖x‖⁻¹) * F x) * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hb (sq_nonneg _)
    _ = F x := by field_simp

private theorem scalar_gaussian_bounded {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    ∃ C : ℝ, ∀ r : ℝ, 0 ≤ r → r ^ s * Real.exp (-a * r ^ 2) ≤ C := by
  let f : C₀(ℝ, ℝ) :=
    { toFun := fun r ↦ |r| ^ s * Real.exp (-a * r ^ 2)
      continuous_toFun := (Real.continuous_rpow_const hs |>.comp continuous_abs).mul
        (by fun_prop)
      zero_at_infty' := tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact ha s }
  obtain ⟨C, hC⟩ := f.isBounded_range.bddAbove
  refine ⟨C, fun r hr ↦ ?_⟩
  have hb : |r| ^ s * Real.exp (-a * r ^ 2) ≤ C := hC (mem_range_self r)
  simpa only [abs_of_nonneg hr] using hb

private theorem quadratic_weight_bounded (F : QuadraticForm ℝ E) (hF : F.PosDef)
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, ∀ x : E, ‖x‖ ^ s * Real.exp (-F x) ≤ C := by
  obtain ⟨a, ha, h⟩ := quadratic_lower_bound F hF
  obtain ⟨C, hC⟩ := scalar_gaussian_bounded ha hs
  refine ⟨C, fun x ↦ le_trans ?_ (hC ‖x‖ (norm_nonneg x))⟩
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg _) _)
  exact Real.exp_le_exp.mpr (by linarith only [h x])

variable [MeasurableSpace E] [BorelSpace E]

private theorem quadratic_moment_integrable (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : QuadraticForm ℝ E) (hF : F.PosDef) {k : ℝ} (hk : 0 ≤ k) :
    Integrable (fun x ↦ ‖x‖ ^ k * Real.exp (-F x)) μ := by
  obtain ⟨C₁, h₁⟩ := quadratic_weight_bounded F hF hk
  obtain ⟨C₂, h₂⟩ := quadratic_weight_bounded F hF
    (s := (μ.integrablePower : ℝ) + k) (by positivity)
  have hnonneg (x : E) : 0 ≤ ‖x‖ ^ k * Real.exp (-F x) := by positivity
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖x‖ ^ k * Real.exp (-F x)) μ :=
    ((Real.continuous_rpow_const hk |>.comp continuous_norm).mul
      ((continuous_quadratic F).neg.rexp)).aestronglyMeasurable
  have hint := integrable_of_le_of_pow_mul_le (μ := μ) (k := 0)
    (f := fun x ↦ ‖x‖ ^ k * Real.exp (-F x))
    (by simpa only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)] using h₁)
    (by
      intro x
      simpa only [zero_add, Real.norm_eq_abs, abs_of_nonneg (hnonneg x),
        ← mul_assoc, ← Real.rpow_natCast,
        ← Real.rpow_add_of_nonneg (norm_nonneg x) (Nat.cast_nonneg _) hk] using h₂ x)
    hmeas
  simpa only [pow_zero, one_mul, Real.norm_eq_abs, abs_of_nonneg (hnonneg _)] using hint

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem quadratic_inv_sqrt_smul (F : QuadraticForm ℝ E)
    {ε : ℝ} (hε : 0 < ε) (x : E) :
    F ((Real.sqrt ε)⁻¹ • x) = F x / ε := by
  rw [QuadraticMap.map_smul, smul_eq_mul, ← mul_inv, Real.mul_self_sqrt hε.le]
  ring

/-- For a positive-definite quadratic form `F`, additive Haar measure, `k ≥ 0` and `ε > 0`,
the Gaussian moment density `‖x‖ ^ k * exp (-F x / ε)` is integrable. Relative to `ε = 1`,
its integral is multiplied by `ε ^ (k / 2) * ε ^ (finrank / 2)`. -/
theorem integrable_and_integral_gaussian_moment_scaled (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : QuadraticForm ℝ E) (hF : F.PosDef) {k : ℝ} (hk : 0 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun x ↦ ‖x‖ ^ k * Real.exp (-F x / ε)) μ ∧
      (∫ x, ‖x‖ ^ k * Real.exp (-F x / ε) ∂μ) =
        ε ^ (k / 2) * ε ^ ((Module.finrank ℝ E : ℝ) / 2) *
          ∫ x, ‖x‖ ^ k * Real.exp (-F x) ∂μ := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hfun (x : E) : ‖x‖ ^ k * Real.exp (-F x / ε) =
      ε ^ (k / 2) * (‖(Real.sqrt ε)⁻¹ • x‖ ^ k *
        Real.exp (-F ((Real.sqrt ε)⁻¹ • x))) := by
    have hn : ‖x‖ ^ k = ε ^ (k / 2) * ‖(Real.sqrt ε)⁻¹ • x‖ ^ k := by
      rw [Real.rpow_div_two_eq_sqrt _ hε.le,
        norm_smul_of_nonneg (inv_nonneg.mpr hs.le),
        Real.mul_rpow (inv_nonneg.mpr hs.le) (norm_nonneg x), Real.inv_rpow hs.le,
        ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hs k).ne', one_mul]
    rw [quadratic_inv_sqrt_smul F hε, neg_div, ← mul_assoc, ← hn]
  constructor
  · have hi := (quadratic_moment_integrable μ F hF hk).comp_smul
      (inv_ne_zero hs.ne')
    simpa only [← hfun] using hi.const_mul (ε ^ (k / 2))
  · simp_rw [hfun]
    rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg μ
      (fun x ↦ ‖x‖ ^ k * Real.exp (-F x)) hs.le,
      smul_eq_mul,
      Real.rpow_div_two_eq_sqrt (Module.finrank ℝ E : ℝ) hε.le, Real.rpow_natCast]
    ring

/-- Positive definite Gaussian densities have every nonnegative real moment, and their
mass outside a fixed positive-radius ball is exponentially small at the Gaussian scale. -/
theorem gaussian_integrable_moments_and_tail (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : QuadraticForm ℝ E) (hF : F.PosDef) :
    (∀ k : ℝ, 0 ≤ k → Integrable (fun x ↦ ‖x‖ ^ k * Real.exp (-F x)) μ) ∧
    ∀ ρ : ℝ, 0 < ρ → ∃ C c : ℝ, 0 < c ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∫ x in (Metric.closedBall (0 : E) ρ)ᶜ, Real.exp (-F x / ε) ∂μ ≤
          C * Real.exp (-c / ε) * ε ^ ((Module.finrank ℝ E : ℝ) / 2) := by
  refine ⟨fun _ hk ↦ quadratic_moment_integrable μ F hF hk, ?_⟩
  intro ρ hρ
  obtain ⟨a, ha, hbound⟩ := quadratic_lower_bound F hF
  let Q : QuadraticForm ℝ E := (1 / 2 : ℝ) • F
  have hQ : Q.PosDef := hF.smul (by norm_num)
  refine ⟨∫ x, Real.exp (-Q x) ∂μ, a * ρ ^ 2 / 2, by positivity, ?_⟩
  intro ε hε _hεone
  have hscaled :
      Integrable (fun x ↦ Real.exp (-Q x / ε)) μ ∧
        (∫ x, Real.exp (-Q x / ε) ∂μ) =
          ε ^ ((Module.finrank ℝ E : ℝ) / 2) * ∫ x, Real.exp (-Q x) ∂μ := by
    simpa only [zero_div, Real.rpow_zero, one_mul] using
      integrable_and_integral_gaussian_moment_scaled μ Q hQ (k := 0) le_rfl hε
  have hdom := hscaled.1.const_mul (Real.exp (-(a * ρ ^ 2 / 2) / ε))
  calc
    ∫ x in (Metric.closedBall (0 : E) ρ)ᶜ, Real.exp (-F x / ε) ∂μ
      ≤ ∫ x in (Metric.closedBall (0 : E) ρ)ᶜ,
          Real.exp (-(a * ρ ^ 2 / 2) / ε) * Real.exp (-Q x / ε) ∂μ := by
        apply setIntegral_mono_of_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _ hdom.integrableOn
        intro x hx
        have hxρ : ρ < ‖x‖ := by
          simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hx
        have hxF : a * ρ ^ 2 ≤ F x :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hxρ.le 2) ha.le).trans (hbound x)
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hQx : Q x = F x / 2 := by simp only [Q, smul_apply, smul_eq_mul]; ring
        rw [hQx, ← add_div]
        apply (div_le_div_iff_of_pos_right hε).mpr
        linarith only [hxF]
    _ ≤ ∫ x, Real.exp (-(a * ρ ^ 2 / 2) / ε) * Real.exp (-Q x / ε) ∂μ :=
      setIntegral_le_integral hdom (ae_of_all _ (fun _ ↦ by positivity))
    _ = (∫ x, Real.exp (-Q x) ∂μ) * Real.exp (-(a * ρ ^ 2 / 2) / ε) *
        ε ^ ((Module.finrank ℝ E : ℝ) / 2) := by
      rw [integral_const_mul, hscaled.2]
      ring

private theorem gaussian_domain_lower (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : QuadraticForm ℝ E) (hF : F.PosDef) (D : Set E) (hD : IsGaussianDomain D) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      c₀ * ε ^ ((Module.finrank ℝ E : ℝ) / 2) ≤
        ∫ x in D, Real.exp (-F x / ε) ∂μ := by
  classical
  obtain ⟨ρ, hρ, hρD⟩ := Metric.mem_nhds_iff.mp hD.mem_nhds
  have hi : Integrable (fun x ↦ Real.exp (-F x)) μ := by
    simpa only [Real.rpow_zero, one_mul] using
      quadratic_moment_integrable μ F hF (k := 0) le_rfl
  refine ⟨∫ x in Metric.ball (0 : E) ρ, Real.exp (-F x) ∂μ, ?_, ?_⟩
  · apply (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ (fun x ↦ (Real.exp_pos (-F x)).le)) hi.integrableOn).2
    have hs : Function.support (fun x ↦ Real.exp (-F x)) = univ := by
      exact Set.eq_univ_of_forall (fun x ↦ (Real.exp_pos (-F x)).ne')
    rw [hs, univ_inter]
    exact Metric.measure_ball_pos μ 0 hρ
  · intro ε hε hεone
    have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    have hsone : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.mpr hεone
    have hiε : Integrable (fun x ↦ Real.exp (-F x / ε)) μ := by
      simpa only [Real.rpow_zero, one_mul] using
        (integrable_and_integral_gaussian_moment_scaled μ F hF (k := 0) le_rfl hε).1
    have hib := (hi.indicator (s := Metric.ball (0 : E) ρ) measurableSet_ball).comp_smul
      (inv_ne_zero hs.ne')
    have hle :
        (∫ x, (Metric.ball (0 : E) ρ).indicator (fun y ↦ Real.exp (-F y))
          ((Real.sqrt ε)⁻¹ • x) ∂μ) ≤
        ∫ x, D.indicator (fun y ↦ Real.exp (-F y / ε)) x ∂μ := by
      apply integral_mono hib (hiε.indicator hD.measurableSet)
      intro x
      dsimp only
      by_cases hx : (Real.sqrt ε)⁻¹ • x ∈ Metric.ball (0 : E) ρ
      · have hxnorm : ‖(Real.sqrt ε)⁻¹ • x‖ < ρ := by
          simpa only [Metric.mem_ball, dist_zero_right] using hx
        have hnorm : ‖x‖ ≤ ‖(Real.sqrt ε)⁻¹ • x‖ := by
          calc
            ‖x‖ = Real.sqrt ε * ‖(Real.sqrt ε)⁻¹ • x‖ := by
              rw [← norm_smul_of_nonneg hs.le, smul_inv_smul₀ hs.ne']
            _ ≤ ‖(Real.sqrt ε)⁻¹ • x‖ :=
              mul_le_of_le_one_left (norm_nonneg _) hsone
        have hxD : x ∈ D := hρD (by
          simpa only [Metric.mem_ball, dist_zero_right] using hnorm.trans_lt hxnorm)
        rw [indicator_of_mem hx, indicator_of_mem hxD,
          quadratic_inv_sqrt_smul F hε, neg_div]
      · rw [indicator_of_notMem hx]
        exact indicator_nonneg (fun y _ ↦ (Real.exp_pos (-F y / ε)).le) x
    rw [Measure.integral_comp_inv_smul_of_nonneg μ _ hs.le,
      integral_indicator measurableSet_ball, smul_eq_mul,
      integral_indicator hD.measurableSet] at hle
    rw [Real.rpow_div_two_eq_sqrt _ hε.le, Real.rpow_natCast, mul_comm]
    exact hle

/-- Gaussian mass on a fixed neighborhood has a uniform lower bound at the Gaussian scale,
and the normalized nonnegative real moments have their expected scaling. -/
theorem gaussian_domain_moments
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : QuadraticForm ℝ E) (hF : F.PosDef) (D : Set E) (hD : IsGaussianDomain D) :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      c₀ * ε ^ ((Module.finrank ℝ E : ℝ) / 2) ≤
        (∫ x in D, Real.exp (-F x / ε) ∂μ)) ∧
      ∀ k : ℝ, 0 ≤ k → ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        (∫ x in D, ‖x‖ ^ k * Real.exp (-(3 * F x) / (4 * ε)) ∂μ) /
          (∫ x in D, Real.exp (-F x / ε) ∂μ) ≤ C * ε ^ (k / 2) := by
  obtain ⟨c₀, hc₀, hlower⟩ := gaussian_domain_lower μ F hF D hD
  refine ⟨⟨c₀, hc₀, hlower⟩, ?_⟩
  intro k hk
  let Q : QuadraticForm ℝ E := (3 / 4 : ℝ) • F
  have hQ : Q.PosDef := hF.smul (by norm_num)
  let M : ℝ := ∫ x, ‖x‖ ^ k * Real.exp (-Q x) ∂μ
  have hM : 0 ≤ M := integral_nonneg (fun x ↦ by positivity)
  refine ⟨M / c₀, ?_⟩
  intro ε hε hεone
  have hd : 0 < ε ^ ((Module.finrank ℝ E : ℝ) / 2) :=
    Real.rpow_pos_of_pos hε _
  have hl := hlower ε hε hεone
  have hden : 0 < ∫ x in D, Real.exp (-F x / ε) ∂μ :=
    (mul_pos hc₀ hd).trans_le hl
  obtain ⟨hi, hscale⟩ := integrable_and_integral_gaussian_moment_scaled μ Q hQ hk hε
  have hexp (x : E) : -Q x / ε = -(3 * F x) / (4 * ε) := by
    simp only [Q, smul_apply, smul_eq_mul]
    ring
  simp_rw [hexp] at hi hscale
  have hnum := (setIntegral_le_integral (s := D) hi
    (ae_of_all _ (fun x ↦ by positivity))).trans_eq hscale
  apply (div_le_iff₀ hden).2
  calc
    (∫ x in D, ‖x‖ ^ k * Real.exp (-(3 * F x) / (4 * ε)) ∂μ)
      ≤ ε ^ (k / 2) * ε ^ ((Module.finrank ℝ E : ℝ) / 2) * M := hnum
    _ = (M / c₀ * ε ^ (k / 2)) *
        (c₀ * ε ^ ((Module.finrank ℝ E : ℝ) / 2)) := by
          field_simp [hc₀.ne']
    _ ≤ (M / c₀ * ε ^ (k / 2)) *
        (∫ x in D, Real.exp (-F x / ε) ∂μ) :=
      mul_le_mul_of_nonneg_left hl (by positivity)

end EyringKramer
