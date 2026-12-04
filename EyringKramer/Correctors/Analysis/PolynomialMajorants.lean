/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Algebra.Frame

/-! # Polynomial majorants for finite vector polynomial sums

Finite-sum Cauchy–Schwarz bounds the squared norm of a vector polynomial sum by a scalar
polynomial, uniformly for the power parameter in the unit interval. This bound applies to the
corrector current and energy integrals.
-/

public noncomputable section

open Set MvPolynomial

namespace EyringKramer.CorrectorAnalysis

/-- The absolute value of a single scalar polynomial bounds the squared norm of a finite sum of
vector polynomials weighted by powers of `t`, uniformly for `t ∈ [0, 1]`. -/
theorem exists_sum_pow_smul_evalVec_sq_le {d : ℕ}
    (R : ℕ → Fin d → MvPolynomial (Fin d) ℝ) (M : ℕ) :
    ∃ P : MvPolynomial (Fin d) ℝ, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ ξ : EuclideanSpace ℝ (Fin d),
      ‖∑ l ∈ Finset.range (M + 1), t ^ l • evalVec (R l) ξ‖ ^ 2 ≤
        |eval (WithLp.ofLp ξ) P| := by
  classical
  let s := Finset.range (M + 1)
  let P : MvPolynomial (Fin d) ℝ := C (s.card : ℝ) * ∑ l ∈ s, ∑ i, R l i ^ 2
  refine ⟨P, fun t ht ξ => ?_⟩
  have hterm (l : ℕ) : ‖t ^ l • evalVec (R l) ξ‖ ≤ ‖evalVec (R l) ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ht.1 _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht.1 ht.2)
  have hsum : ‖∑ l ∈ s, t ^ l • evalVec (R l) ξ‖ ^ 2 ≤
      (s.card : ℝ) * ∑ l ∈ s, ‖evalVec (R l) ξ‖ ^ 2 := by
    calc
      _ ≤ (∑ l ∈ s, ‖evalVec (R l) ξ‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)).2
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => hterm l))
      _ ≤ _ := by
        simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] using
          s.sum_mul_sq_le_sq_mul_sq (fun _ => (1 : ℝ)) (fun l => ‖evalVec (R l) ξ‖)
  have hP : eval (WithLp.ofLp ξ) P =
      (s.card : ℝ) * ∑ l ∈ s, ‖evalVec (R l) ξ‖ ^ 2 := by
    simp only [P, map_mul, eval_C, map_sum, map_pow,
      EuclideanSpace.real_norm_sq_eq, evalVec]
  rw [hP]
  exact hsum.trans (le_abs_self _)

end EyringKramer.CorrectorAnalysis

end
