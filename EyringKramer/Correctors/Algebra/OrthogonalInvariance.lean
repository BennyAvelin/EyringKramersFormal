/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Algebra.Frame

/-!
# Orthogonal invariance of polynomial calculus and Gaussian integration

Under orthogonal pullback, polynomial gradients transform by the chain rule and the
polynomial Laplacian commutes with pullback. The same change of variables transports
centered Gaussian polynomial integrals by conjugating the covariance.
-/

public noncomputable section

open Matrix MvPolynomial MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

private theorem pderiv_polyComp
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (q : MvPolynomial (Fin d) ℝ) (k : Fin d) :
    pderiv k (polyComp O q) =
      ∑ i, C (frameMatrix O i k) * polyComp O (pderiv i q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [polyComp]
  | add p q hp hq =>
    simp only [polyComp, map_add] at hp hq ⊢
    rw [hp, hq]
    simp only [mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    have hX : pderiv k (polyComp O (X j)) = C (frameMatrix O j k) := by
      simp [polyComp, Pi.single_apply]
    simp only [polyComp, map_mul, pderiv_mul, map_add, aeval_X] at hp hX ⊢
    rw [hp, hX]
    have hCX (i : Fin d) :
        (aeval fun i => ∑ j, C (frameMatrix O i j) * X j)
          (pderiv i (X j : MvPolynomial (Fin d) ℝ)) =
          if j = i then 1 else 0 := by
      by_cases h : j = i
      · simp only [h, pderiv_X, Pi.single_eq_same, map_one, ↓reduceIte]
      · simp only [pderiv_X, ne_eq, h, not_false_eq_true, Pi.single_eq_of_ne, map_zero,
          ↓reduceIte]
    simp only [hCX, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
      Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      ring
    · simp only [mul_comm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem frameMatrix_symm
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    frameMatrix O.symm = (frameMatrix O)ᵀ := by
  ext i j
  have h := O.inner_map_eq_flip (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  simpa [frameMatrix, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right] using h.symm

private theorem frameMatrix_rows
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    ∑ k, frameMatrix O i k * frameMatrix O j k = if i = j then 1 else 0 := by
  have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i j)
    (mul_eq_one_comm.mp (transpose_frameMatrix_mul_self O))
  simpa only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] using h

private theorem laplacian_polyComp
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (q : MvPolynomial (Fin d) ℝ) :
    ∑ k, pderiv k (pderiv k (polyComp O q)) =
      polyComp O (∑ i, pderiv i (pderiv i q)) := by
  classical
  simp_rw [pderiv_polyComp]
  simp only [map_sum]
  simp_rw [pderiv_C_mul, pderiv_polyComp]
  simp only [Finset.mul_sum]
  calc
    (∑ k, ∑ i, ∑ j, C (frameMatrix O i k) *
        (C (frameMatrix O j k) * polyComp O (pderiv j (pderiv i q)))) =
        ∑ i, ∑ j, C (∑ k, frameMatrix O i k * frameMatrix O j k) *
          polyComp O (pderiv j (pderiv i q)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [map_sum, map_mul, Finset.sum_mul, mul_assoc]
    _ = polyComp O (∑ i, pderiv i (pderiv i q)) := by
      simp [frameMatrix_rows, polyComp]

private theorem map_multivariateGaussian_frame
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.PosDef) :
    (multivariateGaussian 0 K).map O =
      multivariateGaussian 0 (frameMatrix O * K * (frameMatrix O)ᵀ) := by
  have hcov : (frameMatrix O * K * (frameMatrix O)ᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hK.posSemidef.mul_mul_conjTranspose_same (frameMatrix O)
  apply Measure.ext_of_charFun
  funext x
  have hmap : charFun ((multivariateGaussian 0 K).map O) x =
      charFun (multivariateGaussian 0 K) (O.symm x) := by
    simp only [charFun_apply]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp only [O.inner_map_eq_flip]
  rw [hmap, charFun_multivariateGaussian hK.posSemidef,
    charFun_multivariateGaussian hcov]
  have htranspose : (frameMatrix O)ᵀ *ᵥ WithLp.ofLp x = WithLp.ofLp (O.symm x) := by
    rw [← frameMatrix_symm, frameMatrix_mulVec]
  have hquad : WithLp.ofLp x ⬝ᵥ
      (frameMatrix O * K * (frameMatrix O)ᵀ) *ᵥ WithLp.ofLp x =
      WithLp.ofLp (O.symm x) ⬝ᵥ K *ᵥ WithLp.ofLp (O.symm x) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, htranspose, dotProduct_mulVec,
      ← mulVec_transpose, htranspose]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, hquad]

/-- The gradient transforms by the chain rule under orthogonal pullback, and the polynomial
Laplacian commutes with pullback. The pushforward of a centered Gaussian with positive
definite covariance `K` has covariance `O K Oᵀ`. Integrating a polynomial against this
pushforward equals integrating its pullback against the original Gaussian. -/
theorem polyComp_orthogonal_invariance {d : ℕ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (q : MvPolynomial (Fin d) ℝ) (K : Matrix (Fin d) (Fin d) ℝ) (hK : K.PosDef) :
    (∀ k, pderiv k (polyComp O q) =
      ∑ i, C (frameMatrix O i k) * polyComp O (pderiv i q)) ∧
    ∑ k, pderiv k (pderiv k (polyComp O q)) =
      polyComp O (∑ i, pderiv i (pderiv i q)) ∧
    (ProbabilityTheory.multivariateGaussian 0 K).map O =
      ProbabilityTheory.multivariateGaussian 0 (frameMatrix O * K * (frameMatrix O)ᵀ) ∧
    ∫ ξ, eval (WithLp.ofLp ξ) q
        ∂ProbabilityTheory.multivariateGaussian 0 (frameMatrix O * K * (frameMatrix O)ᵀ) =
      ∫ ξ, eval (WithLp.ofLp ξ) (polyComp O q)
        ∂ProbabilityTheory.multivariateGaussian 0 K := by
  refine ⟨pderiv_polyComp O q, laplacian_polyComp O q,
    map_multivariateGaussian_frame O K hK, ?_⟩
  rw [← map_multivariateGaussian_frame O K hK]
  have heval : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) => eval (WithLp.ofLp ξ) q) :=
    q.continuous_eval.comp (PiLp.continuous_ofLp ..)
  rw [integral_map (by fun_prop) heval.aestronglyMeasurable]
  simp only [eval_polyComp]

end EyringKramer
