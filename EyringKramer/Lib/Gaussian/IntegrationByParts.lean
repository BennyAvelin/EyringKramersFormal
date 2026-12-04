/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.Gaussian
import EyringKramer.Lib.Gaussian.Moments
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts.Multivariate

/-! # Gaussian integration by parts for multivariate polynomials

For a positive definite precision matrix `S`, the Gaussian mean is linear on
polynomials. Transferring a coordinate derivative to the other factor introduces
the corresponding linear coordinate of `S x`.
-/

public noncomputable section

open MeasureTheory Matrix MvPolynomial ProbabilityTheory

namespace EyringKramer

/-- The Gaussian mean at positive definite precision `S` as a real-linear functional
on polynomials, using the polynomial integrability of `gaussian_polynomial_moments`. -/
@[expose] def gaussMeanLinear {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] ℝ where
  toFun := gaussMean S hS
  map_add' f g := by
    simp only [gaussMean_eq_integral, map_add]
    exact integral_add ((gaussian_polynomial_moments S hS).1 f)
      ((gaussian_polynomial_moments S hS).1 g)
  map_smul' c f := by
    simp only [gaussMean_eq_integral, smul_eq_C_mul, map_mul, eval_C, smul_eq_mul,
      RingHom.id_apply]
    exact integral_const_mul c _

/-- Application of `gaussMeanLinear` is the Gaussian mean. -/
@[simp]
theorem gaussMeanLinear_apply {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (f : MvPolynomial (Fin d) ℝ) : gaussMeanLinear S hS f = gaussMean S hS f :=
  rfl

/-- Every polynomial is integrable for the Gaussian with positive definite precision `S`.
In the Gaussian pairing, the adjoint of the coordinate derivative `pderiv i` is
multiplication by `∑ j, C (S i j) * X j` minus `pderiv i`. -/
theorem gaussMean_pderiv_mul {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (f g : MvPolynomial (Fin d) ℝ) (i : Fin d) :
    (∀ p : MvPolynomial (Fin d) ℝ,
      Integrable (fun x => eval (WithLp.ofLp x) p) (gaussianOfPrecision S hS)) ∧
    gaussMean S hS (pderiv i f * g) =
      gaussMean S hS (f * ((∑ j, C (S i j) * X j) * g - pderiv i g)) := by
  have hint := (gaussian_polynomial_moments S hS).1
  refine ⟨hint, ?_⟩
  let M := gaussMeanLinear S hS
  have hstein (p : MvPolynomial (Fin d) ℝ) (k : Fin d) :
      M (X k * p) = ∑ j, S⁻¹ k j * M (pderiv j p) := by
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
        exact (eval (WithLp.ofLp x)).map_mul (X k) p |>.trans
          (congrArg (fun a : ℝ => a * eval (WithLp.ofLp x) p) (eval_X _)))
      (fun j => by
        simpa only [gaussianOfPrecision, MvPolynomial.fderiv_eval_euclidean_single] using
          hint (pderiv j p))
    change gaussMean S hS (X k * p) = ∑ j, S⁻¹ k j * gaussMean S hS (pderiv j p)
    simp only [gaussMean_eq_integral, gaussianOfPrecision, eval_mul, eval_X]
    simpa only [PiLp.zero_apply, sub_zero, smul_eq_mul,
      MvPolynomial.fderiv_eval_euclidean_single] using h
  have hscore (p : MvPolynomial (Fin d) ℝ) :
      M ((∑ j, C (S i j) * X j) * p) = M (pderiv i p) := by
    have hv : (fun k => M (X k * p)) = S⁻¹ *ᵥ (fun j => M (pderiv j p)) :=
      funext (hstein p)
    have hinv : S * S⁻¹ = 1 :=
      Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
    have heq : S *ᵥ (fun k => M (X k * p)) = fun j => M (pderiv j p) := by
      rw [hv, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    calc
      _ = ∑ j, S i j * M (X j * p) := by
        rw [Finset.sum_mul, map_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [mul_assoc, ← smul_eq_C_mul, M.map_smul, smul_eq_mul]
      _ = _ := congrFun heq i
  change M (pderiv i f * g) = M (f * ((∑ j, C (S i j) * X j) * g - pderiv i g))
  have hprod := hscore (f * g)
  rw [pderiv_mul, map_add] at hprod
  have halg : f * ((∑ j, C (S i j) * X j) * g - pderiv i g) =
      (∑ j, C (S i j) * X j) * (f * g) - f * pderiv i g := by ring
  rw [halg, map_sub, hprod]
  ring

end EyringKramer

end
