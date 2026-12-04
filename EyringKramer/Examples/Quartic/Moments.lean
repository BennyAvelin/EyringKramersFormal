/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import EyringKramer.Foundations.Gaussian
import EyringKramer.Lib.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Gaussian moments for the quartic saddle and minimum

Gaussian coordinate projection and moment evaluation give the first two saddle and
minimum coefficients, `3/4` and `105/32`.
-/

public section

open scoped NNReal

open MeasureTheory ProbabilityTheory

namespace EyringKramer.Quartic

/-- Coordinate evaluation sends a one-dimensional precision Gaussian to the centered real
Gaussian with the inverse precision as variance. -/
theorem measurePreserving_eval_gaussianOfPrecision (S : Matrix (Fin 1) (Fin 1) ℝ)
    (hS : S.PosDef) :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) => x 0)
      (gaussianOfPrecision S hS) (gaussianReal 0 (S⁻¹ 0 0).toNNReal) := by
  simpa only [gaussianOfPrecision, PiLp.zero_apply] using
    (measurePreserving_eval_multivariateGaussian hS.inv.posSemidef (μ := 0) (i := 0))

/-- For positive variance `v`, the centered Gaussian moment of order `2n` is
`(2n)! v^n / (2^n n!)`. -/
theorem gaussian_even_moment (v : ℝ≥0) (hv : 0 < v) (n : ℕ) :
    (∫ x : ℝ, x ^ (2 * n) ∂gaussianReal 0 v) =
      (Nat.factorial (2 * n) : ℝ) * (v : ℝ) ^ n / (2 ^ n * (n.factorial : ℝ)) := by
  let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal fun _ => (v : ℝ)⁻¹
  have hpos : S.PosDef := Matrix.PosDef.diagonal fun _ => inv_pos.mpr (NNReal.coe_pos.mpr hv)
  have hcov : S⁻¹ 0 0 = (v : ℝ) := by
    rw [Matrix.inv_subsingleton, Matrix.diagonal_apply_eq, Ring.inverse_eq_inv]
    change ((v : ℝ)⁻¹)⁻¹ = (v : ℝ)
    rw [inv_inv]
  have hmap : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) => x 0)
      (gaussianOfPrecision S hpos) (gaussianReal 0 v) := by
    simpa only [hcov, Real.toNNReal_coe] using
      measurePreserving_eval_gaussianOfPrecision S hpos
  calc
    _ = ∫ x : EuclideanSpace ℝ (Fin 1), (x 0) ^ (2 * n) ∂gaussianOfPrecision S hpos := by
      rw [← hmap.map_eq, integral_map hmap.measurable.aemeasurable (by fun_prop)]
    _ = _ := by
      simpa only [hcov] using (gaussian_polynomial_moments S hpos).2.2.1 0 n

/-- The first two Gaussian coefficients in the quartic saddle expansion. -/
theorem saddle_low_moments :
    (∫ x : ℝ, x ^ 4 / 4 ∂gaussianReal 0 1) = 3 / 4 ∧
      (∫ x : ℝ, x ^ 8 / 32 ∂gaussianReal 0 1) = 105 / 32 := by
  constructor
  · rw [integral_div, show 4 = 2 * 2 by rfl, gaussian_even_moment 1 (by norm_num)]
    norm_num [Nat.factorial]
  · rw [integral_div, show 8 = 2 * 4 by rfl, gaussian_even_moment 1 (by norm_num)]
    norm_num [Nat.factorial]

/-- The Gaussian summands and the first two coefficients in the quartic minimum expansion. -/
theorem minimum_low_moments :
    (∫ x : ℝ, -x ^ 4 / 4 ∂gaussianReal 0 (1 / 2)) = -3 / 16 ∧
      (∫ x : ℝ, x ^ 6 / 2 ∂gaussianReal 0 (1 / 2)) = 15 / 16 ∧
      (∫ x : ℝ, x ^ 8 / 32 ∂gaussianReal 0 (1 / 2)) = 105 / 512 ∧
      (∫ x : ℝ, -x ^ 10 / 8 ∂gaussianReal 0 (1 / 2)) = -945 / 256 ∧
      (∫ x : ℝ, x ^ 12 / 24 ∂gaussianReal 0 (1 / 2)) = 10395 / 1536 ∧
      (∫ x : ℝ, -x ^ 4 / 4 + x ^ 6 / 2 ∂gaussianReal 0 (1 / 2)) = 3 / 4 ∧
      (∫ x : ℝ, x ^ 8 / 32 - x ^ 10 / 8 + x ^ 12 / 24 ∂gaussianReal 0 (1 / 2)) =
        105 / 32 := by
  have hmoment := gaussian_even_moment (1 / 2) (by norm_num)
  have h4 : (∫ x : ℝ, -x ^ 4 / 4 ∂gaussianReal 0 (1 / 2)) = -3 / 16 := by
    rw [integral_div, integral_neg, show 4 = 2 * 2 by rfl, hmoment]
    norm_num [Nat.factorial]
  have h6 : (∫ x : ℝ, x ^ 6 / 2 ∂gaussianReal 0 (1 / 2)) = 15 / 16 := by
    rw [integral_div, show 6 = 2 * 3 by rfl, hmoment]
    norm_num [Nat.factorial]
  have h8 : (∫ x : ℝ, x ^ 8 / 32 ∂gaussianReal 0 (1 / 2)) = 105 / 512 := by
    rw [integral_div, show 8 = 2 * 4 by rfl, hmoment]
    norm_num [Nat.factorial]
  have h10 : (∫ x : ℝ, -x ^ 10 / 8 ∂gaussianReal 0 (1 / 2)) = -945 / 256 := by
    rw [integral_div, integral_neg, show 10 = 2 * 5 by rfl, hmoment]
    norm_num [Nat.factorial]
  have h12 : (∫ x : ℝ, x ^ 12 / 24 ∂gaussianReal 0 (1 / 2)) = 10395 / 1536 := by
    rw [integral_div, show 12 = 2 * 6 by rfl, hmoment]
    norm_num [Nat.factorial]
  have hpow := TauCeti.integrable_pow_gaussianReal 0 (1 / 2)
  have h4_int : Integrable (fun x : ℝ => -x ^ 4 / 4) (gaussianReal 0 (1 / 2)) :=
    (hpow 4).neg.div_const 4
  have h8_int := (hpow 8).div_const 32
  have h10_int := (hpow 10).div_const 8
  refine ⟨h4, h6, h8, h10, h12, ?_, ?_⟩
  · rw [integral_add h4_int ((hpow 6).div_const 2), h4, h6]
    norm_num
  · simp only [neg_div, integral_neg] at h10
    rw [integral_add (h8_int.sub' h10_int) ((hpow 12).div_const 24),
      integral_sub h8_int h10_int, sub_eq_add_neg, h8, h10, h12]
    norm_num

end EyringKramer.Quartic
