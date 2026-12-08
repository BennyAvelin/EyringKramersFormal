/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.GaussMean
import EyringKramer.Lib.Gaussian.IntegrationByParts
import EyringKramer.Coefficients.GaussianContractions
import EyringKramer.Coefficients.InverseBasis

/-! # Gaussian contractions and quadratic mode moments -/

public section

open Matrix MvPolynomial

namespace EyringKramer.Multiwell.LocalSaddle

/-- Coordinate and product integration by parts for polynomial Gaussian means at
positive definite precision `S`. -/
theorem gaussian_polynomial_integration_by_parts {d : ℕ}
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (f g : MvPolynomial (Fin d) ℝ) (i : Fin d) :
    gaussMean S hS (pderiv i f) =
      gaussMean S hS ((∑ j, C (S i j) * MvPolynomial.X j) * f) ∧
    gaussMean S hS (pderiv i f * g) =
      gaussMean S hS
        (f * ((∑ j, C (S i j) * MvPolynomial.X j) * g - pderiv i g)) := by
  constructor
  · simpa only [mul_one, one_mul, pderiv_one, sub_zero, mul_comm] using
      (gaussMean_pderiv_mul S hS f 1 i).2
  · exact (gaussMean_pderiv_mul S hS f g i).2

/-- Cubic-square and quartic Gaussian contractions, together with the moments of the
constant, centered-square and cross modes of an orthonormal precision eigenbasis. -/
theorem gaussian_contractions_and_modes {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) :
    (∀ (T : Fin d → Fin d → Fin d → ℝ)
      (D₄ : Fin d → Fin d → Fin d → Fin d → ℝ),
      (∀ i j k, T j i k = T i j k) → (∀ i j k, T i k j = T i j k) →
      (∀ i j k l, D₄ i k j l = D₄ i j k l) → (∀ i j k l, D₄ i l k j = D₄ i j k l) →
      (gaussMean S hS
        ((∑ i, ∑ j, ∑ k, C (T i j k) * (MvPolynomial.X i * MvPolynomial.X j *
          MvPolynomial.X k)) ^ 2) =
        9 * (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n,
          T i j k * T l m n * (S⁻¹ i j * S⁻¹ k n * S⁻¹ l m)) +
        6 * (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n,
          T i j k * T l m n * (S⁻¹ i l * S⁻¹ j m * S⁻¹ k n))) ∧
      (gaussMean S hS
        (∑ i, ∑ j, ∑ k, ∑ l, C (D₄ i j k l) *
          (MvPolynomial.X i * MvPolynomial.X j * MvPolynomial.X k * MvPolynomial.X l)) =
        3 * ∑ i, ∑ j, ∑ k, ∑ l, D₄ i j k l * S⁻¹ i j * S⁻¹ k l)) ∧
    ∀ (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
      (∀ i, S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) →
      (∀ i, 0 < ν i) ∧
      let ℓ : Fin d → MvPolynomial (Fin d) ℝ := (fun i => ∑ k, C (v i k) * MvPolynomial.X k);
      gaussMean S hS 1 = 1 ∧
        (∀ i, gaussMean S hS (ℓ i ^ 2 - C (ν i)⁻¹) = 0) ∧
        (∀ i j, i < j → gaussMean S hS (ℓ i * ℓ j) = 0) ∧
        (∀ i j, gaussMean S hS ((ℓ i ^ 2 - C (ν i)⁻¹) * (ℓ j ^ 2 - C (ν j)⁻¹)) =
          if i = j then 2 / (ν i) ^ 2 else 0) ∧
        (∀ i j k, j < k →
          gaussMean S hS ((ℓ i ^ 2 - C (ν i)⁻¹) * (ℓ j * ℓ k)) = 0) ∧
        ∀ i j k l, i < j → k < l →
          gaussMean S hS ((ℓ i * ℓ j) * (ℓ k * ℓ l)) =
            if i = k ∧ j = l then 1 / (ν i * ν j) else 0 := by
  constructor
  · intro T D₄ hT₁ hT₂ hD₁ hD₂
    exact ⟨gaussMean_cubic_form_sq S hS T hT₁ hT₂,
      gaussMean_quartic_form S hS D₄ hD₁ hD₂⟩
  · intro v ν hv
    cases d with
    | zero =>
      simp only [IsEmpty.forall_iff, and_true, ← gaussMeanLinear_apply,
        gaussMeanLinear_one]
    | succ d =>
      -- Zero jet data specialize the inverse-mode theorem to its Gaussian moment clauses.
      let D : CorrectorData (d + 1) :=
        ⟨1, v 0, S, fun _ => 0, one_pos, v.norm_eq_one 0, hS⟩
      have hp : IsCorrectorSeq D (fun _ => 0) := by
        intro k hk
        simp only [ouOperator, D, map_zero, mul_zero, sub_zero, neg_zero,
          Finset.sum_const_zero]
      have hdecomp : (∑ i, C (D.e i) * pderiv i (D.P 3)) =
          C 0 + ∑ i, C 0 * ((∑ k, C (v i k) * X k) ^ 2 - C (ν i)⁻¹) +
            ∑ i, ∑ j, if i < j then C 0 * (∑ k, C (v i k) * X k) *
              (∑ k, C (v j k) * X k) else 0 := by
        simp only [D, map_zero, mul_zero, zero_mul, ite_self, Finset.sum_const_zero, add_zero]
      obtain ⟨hν, _, _, _, hOne, hSquare, hCross,
        hSquareSquare, hSquareCross, hCrossCross, _⟩ :=
        gaussMean_firstSource_inverse_eigenmodes D (fun _ => 0) hp v ν hv 0
          (fun _ => 0) (fun _ _ => 0) hdecomp
      exact ⟨hν, by simpa only [one_mul] using hOne, by simpa only [one_mul] using hSquare,
        by simpa only [one_mul] using hCross, hSquareSquare, hSquareCross, hCrossCross⟩

end EyringKramer.Multiwell.LocalSaddle
