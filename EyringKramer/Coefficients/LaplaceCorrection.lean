/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Coefficients.GaussianContractions

/-!
# The first Laplace correction in derivative coordinates

The Gaussian mean of half the squared cubic jet minus the quartic jet is the
explicit contraction of third and fourth derivative tensors in `laplaceTerm`.
-/

public noncomputable section

open MvPolynomial Matrix

namespace EyringKramer

/-- The first Gaussian weight correction is the derivative-tensor Laplace correction. -/
theorem gaussMean_first_weight_eq_laplaceTerm {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (x : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) :
    gaussMean S hS (C (1 / 2) * jet U hU x 3 ^ 2 - jet U hU x 4) =
      laplaceTerm U hU x S⁻¹ := by
  classical
  let T := fun i j k => derivTensor U hU x 3 ![i, j, k]
  let F := fun i j k l => derivTensor U hU x 4 ![i, j, k, l]
  let P := ∑ i, ∑ j, ∑ k, C (T i j k) * (X i * X j * X k)
  let Q := ∑ i, ∑ j, ∑ k, ∑ l, C (F i j k l) * (X i * X j * X k * X l)
  have hT₁ : ∀ i j k, T j i k = T i j k := derivTensor_3_swap_01 U hU x
  have hT₂ : ∀ i j k, T i k j = T i j k := derivTensor_3_swap_12 U hU x
  have hF₁ : ∀ i j k l, F i k j l = F i j k l := derivTensor_4_swap_12 U hU x
  have hF₂ (i j k l : Fin d) : F i l k j = F i j k l := by
    calc
      _ = F i k l j := derivTensor_4_swap_12 U hU x i k l j
      _ = F i k j l := derivTensor_4_swap_23 U hU x i k j l
      _ = _ := derivTensor_4_swap_12 U hU x i j k l
  have hmul (a c : ℝ) (p : MvPolynomial (Fin d) ℝ) :
      C (a / c) * p = C (1 / c) * (C a * p) := by
    rw [← mul_assoc, ← map_mul]
    congr 2
    ring
  have hP : jet U hU x 3 = C (1 / 6) * P := by
    rw [jet_three_eq]
    simp only [P, Finset.mul_sum]
    repeat' (apply Finset.sum_congr rfl; intro _ _)
    exact hmul _ _ _
  have hQ : jet U hU x 4 = C (1 / 24) * Q := by
    rw [jet_four_eq]
    simp only [Q, Finset.mul_sum]
    repeat' (apply Finset.sum_congr rfl; intro _ _)
    exact hmul _ _ _
  have hscale : C (1 / 2) * (C (1 / 6) * P) ^ 2 = C (1 / 72) * P ^ 2 := by
    calc
      _ = C ((1 / 2 : ℝ) * (1 / 6) ^ 2) * P ^ 2 := by
        rw [map_mul, map_pow]
        ring
      _ = _ := by norm_num
  change gaussMeanLinear S hS _ = _
  rw [hP, hQ, hscale, map_sub, gaussMeanLinear_C_mul, gaussMeanLinear_C_mul]
  rw [gaussMean_cubic_form_sq S hS T hT₁ hT₂, gaussMean_quartic_form S hS F hF₁ hF₂,
    cubic_trace_contraction]
  change (1 / 72 : ℝ) * (9 * _ + 6 * _) - (1 / 24 : ℝ) * (3 * _) = _
  unfold laplaceTerm
  dsimp only
  simp only [mul_assoc]
  ring

end EyringKramer

end
