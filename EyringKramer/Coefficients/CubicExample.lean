/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.IsCorrectorSeq
public import EyringKramer.Foundations.Gaussian
import EyringKramer.Coefficients.FirstProfile
import EyringKramer.Lib.Gaussian.Moments

/-!
# The cubic example and its Gaussian moments

Compute the first corrector and the two Gaussian means for the two-dimensional
cubic saddle example with identity Gaussian precision and cubic jet `β ξ₀ ξ₁²`.
-/

public noncomputable section

open MeasureTheory MvPolynomial

namespace EyringKramer

-- The quartic jet is assumed zero; the profile and moments depend only on the cubic jet.
/-- The first profile and both Gaussian moments for the cubic saddle example. -/
theorem cubicExample_firstProfile_moments (D : CorrectorData 2) (β : ℝ)
    (hlam : D.lam = 1) (he : D.e = EuclideanSpace.single 0 1) (hS : D.S = 1)
    (hP3 : D.P 3 = C β * X 0 * X 1 ^ 2) (_hP4 : D.P 4 = 0)
    (p : ℕ → MvPolynomial (Fin 2) ℝ) (hp : IsCorrectorSeq D p) :
    p 1 = -(C (β / 3) * (X 1 ^ 2 + 2)) ∧
      gaussMean D.S D.posDef (C (1 / 2) * D.P 3 ^ 2) = 3 / 2 * β ^ 2 ∧
      gaussMean D.S D.posDef (pderiv 0 (D.P 3) * -p 1) = 5 / 3 * β ^ 2 := by
  classical
  have hcoeff : (C (β / 3) : MvPolynomial (Fin 2) ℝ) * 3 = C β := by
    rw [← map_ofNat C 3, ← map_mul]
    congr 1
    ring
  have hderiv (i : Fin 2) : pderiv i (2 : MvPolynomial (Fin 2) ℝ) = 0 := by
    rw [← map_ofNat C 2, pderiv_C]
  have hfirst : p 1 = -(C (β / 3) * (X 1 ^ 2 + 2)) := by
    have hq := (correctorSeq_one_eq_neg_inverse D p hp).2
      (C (β / 3) * (X 1 ^ 2 + 2)) (by
        simp only [ouOperator, hlam, hS, he, hP3, Fin.sum_univ_two]
        norm_num [pderiv_mul, pderiv_pow, pderiv_C, hderiv]
        linear_combination X 1 ^ 2 * hcoeff)
    exact neg_injective (by simpa only [neg_neg] using hq.symm)
  have hm := gaussian_polynomial_moments D.S D.posDef
  have htwo (i : Fin 2) :
      (∫ x : EuclideanSpace ℝ (Fin 2), x i ^ 2
        ∂gaussianOfPrecision D.S D.posDef) = 1 := by
    have h := hm.2.2.1 i 1
    norm_num [hS] at h
    simpa only [hS] using h
  have hfour :
      (∫ x : EuclideanSpace ℝ (Fin 2), x 1 ^ 4
        ∂gaussianOfPrecision D.S D.posDef) = 3 := by
    convert hm.2.2.1 1 2 using 1
    norm_num [hS, Nat.factorial]
  have hmixed :
      (∫ x : EuclideanSpace ℝ (Fin 2), x 0 ^ 2 * x 1 ^ 4
        ∂gaussianOfPrecision D.S D.posDef) = 3 := by
    have hf := hm.2.2.2.1 (fun _ => 1)
      (by simpa only [Matrix.diagonal_one] using hS) ![2, 4]
    simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, htwo, hfour, one_mul] using hf
  refine ⟨hfirst, ?_, ?_⟩
  · rw [hP3, gaussMean_eq_integral]
    simp only [eval_mul, eval_C, eval_pow, eval_X]
    have halg (x : EuclideanSpace ℝ (Fin 2)) :
        1 / 2 * (β * x 0 * x 1 ^ 2) ^ 2 =
          (β ^ 2 / 2) * (x 0 ^ 2 * x 1 ^ 4) := by ring
    simp_rw [halg]
    rw [integral_const_mul, hmixed]
    ring
  · rw [hP3, hfirst, neg_neg]
    simp only [pderiv_mul, pderiv_pow, pderiv_C, pderiv_X_self,
      pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, zero_mul,
      zero_add, add_zero, mul_one]
    rw [gaussMean_eq_integral]
    simp only [eval_mul, eval_C, eval_pow, eval_X, map_add, map_ofNat]
    have halg (x : EuclideanSpace ℝ (Fin 2)) :
        β * x 1 ^ 2 * (β / 3 * (x 1 ^ 2 + 2)) =
          (β ^ 2 / 3) * x 1 ^ 4 + (2 * β ^ 2 / 3) * x 1 ^ 2 := by ring
    simp_rw [halg]
    have hi2 := hm.1 ((X 1 : MvPolynomial (Fin 2) ℝ) ^ 2)
    have hi4 := hm.1 ((X 1 : MvPolynomial (Fin 2) ℝ) ^ 4)
    simp only [eval_pow, eval_X] at hi2 hi4
    rw [integral_add (hi4.const_mul _) (hi2.const_mul _),
      integral_const_mul, integral_const_mul, hfour, htwo]
    ring

end EyringKramer

end
