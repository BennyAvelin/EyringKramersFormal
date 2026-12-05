/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Gaussian.IntegrationByParts
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate
import EyringKramer.Lib.Gaussian.Moments

/-!
# Coordinate Wick formulas for a Gaussian precision

The covariance form of Gaussian integration by parts evaluates coordinate products.
The sixth-moment pairings are grouped by the partner of the first coordinate.
Both the fourth- and sixth-moment formulas allow repeated coordinate indices.
-/

public noncomputable section

open MeasureTheory Matrix MvPolynomial ProbabilityTheory

namespace EyringKramer

variable {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)

/-- Constants pull out of the polynomial Gaussian mean. -/
theorem gaussMeanLinear_C_mul (a : ℝ) (p : MvPolynomial (Fin d) ℝ) :
    gaussMeanLinear S hS (C a * p) = a * gaussMeanLinear S hS p := by
  simpa only [smul_eq_C_mul, smul_eq_mul] using (gaussMeanLinear S hS).map_smul a p

/-- The Gaussian mean of a constant polynomial is its constant value. -/
@[simp] theorem gaussMeanLinear_C (a : ℝ) : gaussMeanLinear S hS (C a) = a := by
  simp [gaussMeanLinear_apply, gaussMean_eq_integral]

/-- The Gaussian mean is normalized on the constant polynomial one. -/
@[simp] theorem gaussMeanLinear_one : gaussMeanLinear S hS 1 = 1 := by
  simpa only [C_1] using gaussMeanLinear_C S hS 1

/-- Gaussian integration by parts in covariance form (Stein's identity). -/
theorem gaussMeanLinear_X_mul (p : MvPolynomial (Fin d) ℝ) (k : Fin d) :
    gaussMeanLinear S hS (X k * p) =
      ∑ j, S⁻¹ k j * gaussMeanLinear S hS (pderiv j p) := by
  have hint := (gaussian_polynomial_moments S hS).1
  have h :=
    TauCeti.Probability.integral_sub_smul_eq_sum_smul_integral_fderiv_multivariateGaussian
    0 hS.inv.posSemidef (fun x => eval (WithLp.ofLp x) p)
    (by
      simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
        (MvPolynomial.contDiff_eval_euclidean_algebraMap (𝕜 := ℝ) (k := 1) p).differentiable
          one_ne_zero) k
    (by
      simp only [PiLp.zero_apply, sub_zero, smul_eq_mul]
      apply (hint (X k * p)).congr
      refine ae_of_all _ fun x => ?_
      change eval (WithLp.ofLp x) (X k * p) = x k * eval (WithLp.ofLp x) p
      rw [eval_mul, eval_X])
    (fun j => by
      simpa only [gaussianOfPrecision, MvPolynomial.fderiv_eval_euclidean_single] using
        hint (pderiv j p))
  simp only [gaussMeanLinear_apply, gaussMean_eq_integral, gaussianOfPrecision,
    eval_mul, eval_X]
  simpa only [PiLp.zero_apply, sub_zero, smul_eq_mul,
    MvPolynomial.fderiv_eval_euclidean_single] using h

/-- The second coordinate moment is the covariance entry. -/
theorem gaussMeanLinear_X_two (i j : Fin d) :
    gaussMeanLinear S hS (X i * X j) = S⁻¹ i j := by
  classical
  rw [gaussMeanLinear_X_mul]
  simp [-gaussMeanLinear_apply, pderiv_X, Pi.single_apply, apply_ite]

/-- The three pairings of four coordinates, with arbitrary repeated indices. -/
theorem gaussMeanLinear_X_four (i j k l : Fin d) :
    gaussMeanLinear S hS (X i * X j * X k * X l) =
      S⁻¹ i j * S⁻¹ k l + S⁻¹ i k * S⁻¹ j l + S⁻¹ i l * S⁻¹ j k := by
  classical
  rw [show (X i * X j * X k * X l : MvPolynomial (Fin d) ℝ) =
    X i * (X j * X k * X l) by ring, gaussMeanLinear_X_mul]
  simp only [pderiv_mul, mul_add, add_mul, map_add, Finset.sum_add_distrib]
  simp only [pderiv_X, Pi.single_apply, ite_mul, one_mul, mul_one, zero_mul,
    mul_zero, apply_ite, map_zero, gaussMeanLinear_X_two]
  simp [-gaussMeanLinear_apply]

/-- The fifteen pairings of six coordinates, grouped by the partner of `i`. -/
theorem gaussMeanLinear_X_six (i j k l m n : Fin d) :
    gaussMeanLinear S hS (X i * (X j * X k * X l * X m * X n)) =
      S⁻¹ i j * (S⁻¹ k l * S⁻¹ m n + S⁻¹ k m * S⁻¹ l n + S⁻¹ k n * S⁻¹ l m) +
      S⁻¹ i k * (S⁻¹ j l * S⁻¹ m n + S⁻¹ j m * S⁻¹ l n + S⁻¹ j n * S⁻¹ l m) +
      S⁻¹ i l * (S⁻¹ j k * S⁻¹ m n + S⁻¹ j m * S⁻¹ k n + S⁻¹ j n * S⁻¹ k m) +
      S⁻¹ i m * (S⁻¹ j k * S⁻¹ l n + S⁻¹ j l * S⁻¹ k n + S⁻¹ j n * S⁻¹ k l) +
      S⁻¹ i n * (S⁻¹ j k * S⁻¹ l m + S⁻¹ j l * S⁻¹ k m + S⁻¹ j m * S⁻¹ k l) := by
  classical
  rw [gaussMeanLinear_X_mul]
  simp only [pderiv_mul, mul_add, add_mul, map_add, Finset.sum_add_distrib]
  simp only [pderiv_X, Pi.single_apply, ite_mul, one_mul, mul_one, zero_mul,
    mul_zero, apply_ite, map_zero]
  simp only [← mul_assoc, gaussMeanLinear_X_four]
  simp [-gaussMeanLinear_apply]
  ring

end EyringKramer

end
