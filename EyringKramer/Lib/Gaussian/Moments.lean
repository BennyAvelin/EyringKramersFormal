/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.Gaussian
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-! # Polynomial moments of the Gaussian of a precision matrix

Coordinate monomial integrability specializes the zero-mean, zero-shift case of
`TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian`.
For a centered Gaussian, odd polynomials have zero mean, the marginal variances determine the
even moments, and monomial moments factor in an orthonormal eigenbasis of the precision matrix.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace Nat

namespace EyringKramer

private theorem integrable_coordinate_monomial {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (α : Fin d → ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => ∏ i, (x i) ^ α i)
      (multivariateGaussian 0 S) := by
  simpa only [PiLp.zero_apply, sub_zero] using
    TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian 0 0 S α

private theorem integrable_polynomial {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (p : MvPolynomial (Fin d) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => eval (WithLp.ofLp x) p)
      (multivariateGaussian 0 S) := by
  induction p using MvPolynomial.induction_on' with
  | monomial α a =>
    simpa only [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)] using
      (integrable_coordinate_monomial S α).const_mul a
  | add p q hp hq =>
    simp only [eval_add]
    exact hp.add hq

private theorem odd_gaussMean {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) (p : MvPolynomial (Fin d) ℝ)
    (hp : ∀ x : EuclideanSpace ℝ (Fin d),
      eval (WithLp.ofLp (-x)) p = -eval (WithLp.ofLp x) p) :
    gaussMean S hS p = 0 := by
  have h := IsGaussian.integral_comp_sub_eq_zero_of_odd (multivariateGaussian 0 S⁻¹)
    (f := fun x => eval (WithLp.ofLp x) p) hp
  simpa only [gaussMean, integral_id_multivariateGaussian', sub_zero] using h

private theorem doubleFactorial_eq_factorial_div (n : ℕ) :
    ((2 * n - 1 : ℕ)‼ : ℝ) = (Nat.factorial (2 * n) : ℝ) /
      (2 ^ n * (n.factorial : ℝ)) := by
  have h : (2 * n).factorial = (2 * n)‼ * (2 * n - 1)‼ := by
    cases n with
    | zero => rfl
    | succ n =>
      convert Nat.factorial_eq_mul_doubleFactorial (2 * n + 1) using 1
      congr 1
  rw [h, Nat.doubleFactorial_two_mul]
  push_cast
  field_simp

private theorem coordinate_even_moment {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) (i : Fin d) (n : ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin d), (x i) ^ (2 * n) ∂gaussianOfPrecision S hS) =
      (Nat.factorial (2 * n) : ℝ) * (S⁻¹ i i) ^ n /
        (2 ^ n * (n.factorial : ℝ)) := by
  have hmap := measurePreserving_eval_multivariateGaussian hS.inv.posSemidef (μ := 0) (i := i)
  change (∫ x : EuclideanSpace ℝ (Fin d), (x i) ^ (2 * n)
    ∂multivariateGaussian 0 S⁻¹) = _
  have h := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal
    0 (S⁻¹ i i).toNNReal n
  simp only [sub_zero, Real.coe_toNNReal _ (hS.inv.posSemidef.diag_nonneg (i := i))] at h
  calc
    _ = ∫ y : ℝ, y ^ (2 * n) ∂gaussianReal 0 (S⁻¹ i i).toNNReal := by
      simpa only [hmap.map_eq, PiLp.zero_apply] using
        (integral_map hmap.measurable.aemeasurable
          (by fun_prop : AEStronglyMeasurable (fun y : ℝ => y ^ (2 * n))
            ((multivariateGaussian 0 S⁻¹).map (fun x => x i)))).symm
    _ = _ := by
      rw [h, doubleFactorial_eq_factorial_div]
      ring

private theorem inverse_eigenvector {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) (v : EuclideanSpace ℝ (Fin d)) (hv : v ≠ 0) (a : ℝ)
    (ha : Matrix.toEuclideanCLM (𝕜 := ℝ) S v = a • v) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹ v = a⁻¹ • v := by
  have hinj : Function.Injective (Matrix.toEuclideanCLM (𝕜 := ℝ) S) := by
    intro x y h
    apply WithLp.ofLp_injective 2
    exact hS.mulVec_injective (congrArg WithLp.ofLp h)
  have hane : a ≠ 0 := by
    intro hzero
    apply hv
    apply hinj
    simp only [ha, hzero, zero_smul, map_zero]
  apply hinj
  calc
    _ = v := by
      rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul,
        Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'), map_one,
        one_apply_eq_self]
    _ = _ := by
      rw [map_smul, ha, smul_smul, inv_mul_cancel₀ hane, one_smul]

private theorem rotated_covariance {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ν : Fin d → ℝ)
    (hO : ∀ i, WithLp.toLp 2 (S *ᵥ WithLp.ofLp (O (EuclideanSpace.single i 1))) =
      ν i • O (EuclideanSpace.single i 1)) (i j : Fin d) :
    cov[fun x => (O.symm x) i, fun x => (O.symm x) j; gaussianOfPrecision S hS] =
      (ν j)⁻¹ * (if i = j then 1 else 0) := by
  have hcoord (k : Fin d) : (fun x => (O.symm x) k) =
      (fun x => ⟪O (EuclideanSpace.single k 1), x⟫) := by
    funext x
    rw [O.inner_map_eq_flip]
    simp only [EuclideanSpace.inner_single_left, map_one, one_mul]
  have hv : O (EuclideanSpace.single j 1) ≠ 0 := by
    intro h
    have hz := O.injective (h.trans (map_zero O).symm)
    have hc := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x j) hz
    apply one_ne_zero (α := ℝ)
    simpa only [PiLp.single_apply, ite_true, PiLp.zero_apply] using hc
  change cov[fun x => (O.symm x) i, fun x => (O.symm x) j;
    multivariateGaussian 0 S⁻¹] = _
  rw [hcoord, hcoord, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
    covarianceBilin_multivariateGaussian hS.inv.posSemidef, ← inner_toEuclideanCLM,
    inverse_eigenvector S hS _ hv (ν j) (hO j), real_inner_smul_right,
    O.inner_map_map, EuclideanSpace.inner_single_left]
  simp only [map_one, PiLp.single_apply, mul_ite, mul_one, mul_zero]

private theorem rotated_independent {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ν : Fin d → ℝ)
    (hO : ∀ i, WithLp.toLp 2 (S *ᵥ WithLp.ofLp (O (EuclideanSpace.single i 1))) =
      ν i • O (EuclideanSpace.single i 1)) :
    iIndepFun (fun i (x : EuclideanSpace ℝ (Fin d)) => (O.symm x) i)
      (gaussianOfPrecision S hS) := by
  have hG : HasGaussianLaw (fun x : EuclideanSpace ℝ (Fin d) =>
      WithLp.ofLp (O.symm x)) (multivariateGaussian 0 S⁻¹) :=
    IsGaussian.hasGaussianLaw_id.map_fun
      ((EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap.comp
        O.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  apply hG.iIndepFun_of_covariance_eq_zero
  intro i j hij
  change cov[fun x => (O.symm x) i, fun x => (O.symm x) j;
    gaussianOfPrecision S hS] = 0
  rw [rotated_covariance S hS O ν hO, ite_eq_right_iff.mpr (fun h => (hij h).elim),
    mul_zero]

private theorem rotated_factorization {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ν : Fin d → ℝ)
    (hO : ∀ i, WithLp.toLp 2 (S *ᵥ WithLp.ofLp (O (EuclideanSpace.single i 1))) =
      ν i • O (EuclideanSpace.single i 1)) (α : Fin d → ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin d), (∏ i, ((O.symm x) i) ^ α i)
      ∂gaussianOfPrecision S hS) =
      ∏ i, ∫ x : EuclideanSpace ℝ (Fin d), ((O.symm x) i) ^ α i
        ∂gaussianOfPrecision S hS := by
  exact (rotated_independent S hS O ν hO).integral_fun_prod_comp
    (f := fun i (y : ℝ) => y ^ α i)
    (fun _ => by fun_prop) (fun _ => by fun_prop)

private theorem rotated_even_moment {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ν : Fin d → ℝ)
    (hO : ∀ i, WithLp.toLp 2 (S *ᵥ WithLp.ofLp (O (EuclideanSpace.single i 1))) =
      ν i • O (EuclideanSpace.single i 1)) (i : Fin d) (n : ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin d), ((O.symm x) i) ^ (2 * n)
      ∂gaussianOfPrecision S hS) =
      (Nat.factorial (2 * n) : ℝ) * (ν i)⁻¹ ^ n /
        (2 ^ n * (n.factorial : ℝ)) := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp O.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hG : HasGaussianLaw L (multivariateGaussian 0 S⁻¹) :=
    IsGaussian.hasGaussianLaw_id.map_fun L
  have hm : (∫ x, L x ∂multivariateGaussian 0 S⁻¹) = 0 := by
    rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian,
      map_zero]
  have hv : Var[L; multivariateGaussian 0 S⁻¹] = (ν i)⁻¹ := by
    rw [← covariance_self (by fun_prop : AEMeasurable L (multivariateGaussian 0 S⁻¹))]
    change cov[fun x => (O.symm x) i, fun x => (O.symm x) i;
      gaussianOfPrecision S hS] = _
    rw [rotated_covariance S hS O ν hO, ite_eq_left rfl, mul_one]
  have h := hG.hasLaw_gaussianReal.integral_sub_pow_two_mul_gaussianReal n
  rw [hm, hv] at h
  simp only [sub_zero, Real.coe_toNNReal _ (hv ▸ variance_nonneg L
    (multivariateGaussian 0 S⁻¹))] at h
  change (∫ x, L x ^ (2 * n) ∂multivariateGaussian 0 S⁻¹) = _
  rw [h, doubleFactorial_eq_factorial_div]
  ring

private theorem diagonal_factorization {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) (ν : Fin d → ℝ) (hdiag : S = Matrix.diagonal ν) (α : Fin d → ℕ) :
    (∫ x : EuclideanSpace ℝ (Fin d), (∏ i, (x i) ^ α i)
      ∂gaussianOfPrecision S hS) =
      ∏ i, ∫ x : EuclideanSpace ℝ (Fin d), (x i) ^ α i
        ∂gaussianOfPrecision S hS := by
  apply rotated_factorization S hS (LinearIsometryEquiv.refl ℝ _) ν
  intro i
  subst S
  ext j
  by_cases h : j = i <;> simp [Matrix.mulVec, Matrix.diagonal, h]

/-- For a centered Gaussian with positive definite precision `S`, all polynomials are
integrable, odd polynomials have mean zero, and even coordinate moments are determined
by `S⁻¹ i i`. Monomial moments factor for diagonal `S` and in any orthonormal
eigenbasis of `S`, where the coordinate variances are the reciprocal eigenvalues. -/
theorem gaussian_polynomial_moments {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) :
    (∀ p : MvPolynomial (Fin d) ℝ,
      Integrable (fun x => eval (WithLp.ofLp x) p) (gaussianOfPrecision S hS)) ∧
    (∀ p : MvPolynomial (Fin d) ℝ,
      (∀ x : EuclideanSpace ℝ (Fin d),
        eval (WithLp.ofLp (-x)) p = -eval (WithLp.ofLp x) p) → gaussMean S hS p = 0) ∧
    (∀ (i : Fin d) (n : ℕ),
      (∫ x : EuclideanSpace ℝ (Fin d), (x i) ^ (2 * n) ∂gaussianOfPrecision S hS) =
        (Nat.factorial (2 * n) : ℝ) * (S⁻¹ i i) ^ n / (2 ^ n * (n.factorial : ℝ))) ∧
    (∀ ν : Fin d → ℝ, S = Matrix.diagonal ν → ∀ α : Fin d → ℕ,
      (∫ x : EuclideanSpace ℝ (Fin d), (∏ i, (x i) ^ (α i))
        ∂gaussianOfPrecision S hS) =
        ∏ i, ∫ x : EuclideanSpace ℝ (Fin d), (x i) ^ (α i) ∂gaussianOfPrecision S hS) ∧
    (∀ (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ν : Fin d → ℝ),
      (∀ i : Fin d,
        WithLp.toLp 2 (S *ᵥ WithLp.ofLp (O (EuclideanSpace.single i 1))) =
          ν i • O (EuclideanSpace.single i 1)) →
      (∀ α : Fin d → ℕ,
        (∫ x : EuclideanSpace ℝ (Fin d), (∏ i, ((O.symm x) i) ^ (α i))
          ∂gaussianOfPrecision S hS) =
          ∏ i, ∫ x : EuclideanSpace ℝ (Fin d), ((O.symm x) i) ^ (α i)
            ∂gaussianOfPrecision S hS) ∧
      (∀ (i : Fin d) (n : ℕ),
        (∫ x : EuclideanSpace ℝ (Fin d), ((O.symm x) i) ^ (2 * n)
          ∂gaussianOfPrecision S hS) =
          (Nat.factorial (2 * n) : ℝ) * (ν i)⁻¹ ^ n / (2 ^ n * (n.factorial : ℝ)))) := by
  refine ⟨integrable_polynomial S⁻¹, odd_gaussMean S hS, coordinate_even_moment S hS,
    diagonal_factorization S hS, ?_⟩
  intro O ν hO
  exact ⟨rotated_factorization S hS O ν hO, rotated_even_moment S hS O ν hO⟩

end EyringKramer

end
