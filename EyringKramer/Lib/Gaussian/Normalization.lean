/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Gaussian.Density
public import EyringKramer.Foundations.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Density

/-! # Normalization and covariance of the Gaussian with precision `S`

The normalized quadratic density at scale one gives the centered Gaussian measure
whose covariance is the inverse of its positive definite precision.
-/

public noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped RealInnerProductSpace

namespace EyringKramer

private theorem precision_pdf {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 S⁻¹ x =
      quadraticDensity S 1 x / quadraticNormalization S 1 := by
  have hdet : (S⁻¹).det ^ (-(1 : ℝ) / 2) = Real.sqrt S.det := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, ← Real.rpow_neg_eq_inv_rpow]
    rw [neg_div, neg_neg, ← Real.sqrt_eq_rpow]
  have hinner : ⟪x, S.toEuclideanLin x⟫ =
      ∑ i, ∑ j, x i * S i j * x j := by
    change ⟪x, Matrix.toEuclideanCLM (𝕜 := ℝ) S x⟫ = _
    rw [Matrix.inner_toEuclideanCLM]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    congr 1
    ext i
    congr 1
    ext j
    ring
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [sub_zero, S.nonsing_inv_nonsing_inv (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
    Fintype.card_fin, hdet, hinner]
  unfold quadraticDensity quadraticPhase quadraticNormalization
  rw [div_one, mul_one, neg_div, Real.rpow_neg (by positivity : 0 ≤ 2 * Real.pi)]
  simp only [div_eq_mul_inv, _root_.mul_inv_rev, inv_inv]
  ring_nf

/-- At positive definite precision `S`, the quadratic density at scale one is integrable
and its integral is the positive determinant normalization. Dividing by that
normalization gives the density of `gaussianOfPrecision S hS` with respect to volume.
This Gaussian has mean zero and coordinate second moments `S⁻¹ i j`. -/
theorem gaussian_precision_density {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) :
    Integrable (quadraticDensity S 1) ∧ 0 < quadraticNormalization S 1 ∧
      (∫ x, quadraticDensity S 1 x) = quadraticNormalization S 1 ∧
      gaussianOfPrecision S hS = volume.withDensity
        (fun x => ENNReal.ofReal (quadraticDensity S 1 x / quadraticNormalization S 1)) ∧
      (∫ x : EuclideanSpace ℝ (Fin d), x ∂gaussianOfPrecision S hS) = 0 ∧
      ∀ i j : Fin d, (∫ x : EuclideanSpace ℝ (Fin d),
        x i * x j ∂gaussianOfPrecision S hS) = S⁻¹ i j := by
  have hZ := quadraticNormalization_pos S hS zero_lt_one
  have hdensity : gaussianOfPrecision S hS = volume.withDensity
      (fun x => ENNReal.ofReal (quadraticDensity S 1 x / quadraticNormalization S 1)) := by
    rw [gaussianOfPrecision, TauCeti.Probability.multivariateGaussian_eq_withDensity hS.inv]
    congr 1
    funext x
    rw [TauCeti.Probability.multivariateGaussianPDF_def]
    exact congrArg ENNReal.ofReal (precision_pdf S hS x)
  have hnonneg (x : EuclideanSpace ℝ (Fin d)) :
      0 ≤ quadraticDensity S 1 x / quadraticNormalization S 1 :=
    div_nonneg (Real.exp_nonneg _) hZ.le
  have hmeas : Measurable (fun x =>
      ENNReal.ofReal (quadraticDensity S 1 x / quadraticNormalization S 1)) := by
    unfold quadraticDensity quadraticPhase
    fun_prop
  have hint : (∫ x, quadraticDensity S 1 x / quadraticNormalization S 1) = 1 := by
    have h := integral_withDensity_eq_integral_toReal_smul (μ := volume) hmeas
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) (fun _ => (1 : ℝ))
    rw [← hdensity] at h
    simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul,
      ENNReal.toReal_ofReal (hnonneg _), mul_one] using h.symm
  have hi := integrable_of_integral_eq_one hint
  have hiraw : Integrable (quadraticDensity S 1) := by
    simpa only [mul_div_cancel₀ _ hZ.ne'] using hi.const_mul (quadraticNormalization S 1)
  have hraw : (∫ x, quadraticDensity S 1 x) = quadraticNormalization S 1 := by
    rw [integral_div] at hint
    exact (div_eq_one_iff_eq hZ.ne').mp hint
  refine ⟨hiraw, hZ, hraw, hdensity, integral_id_multivariateGaussian, ?_⟩
  intro i j
  have h := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin d)))
    hS.inv.posSemidef i j
  simpa only [gaussianOfPrecision, covariance,
    TauCeti.Probability.integral_eval_multivariateGaussian,
    PiLp.zero_apply, sub_zero] using h

end EyringKramer

end
