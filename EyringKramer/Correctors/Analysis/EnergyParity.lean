/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Local
import EyringKramer.Correctors.Analysis.PolynomialMoments
import EyringKramer.Correctors.Analysis.WeightCoefficients
import EyringKramer.Correctors.Algebra.Parity
import EyringKramer.Correctors.Algebra.LeadingCoefficient
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-! # Parity of the finite energy polynomials

The energy polynomials have the parity of their order. Odd terms integrate to zero against the
saddle Gaussian, and the constant energy coefficient is one.
-/

public noncomputable section

open MvPolynomial

namespace EyringKramer.CorrectorAnalysis

variable {d : ℕ}

private theorem correctorField_parity (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ k, 1 ≤ k → ∀ ξ : Fin d → ℝ,
      eval (-ξ) (p k) = (-1) ^ (k + 1) * eval ξ (p k))
    (k : ℕ) (i : Fin d) (ξ : Fin d → ℝ) :
    eval (-ξ) (correctorField D p k i) =
      (-1) ^ k * eval ξ (correctorField D p k i) := by
  classical
  by_cases hk : k = 0
  · subst k
    simp only [correctorField, ite_true, eval_C, pow_zero, one_mul]
  have hpoly : linearSubst (-(1 : Matrix (Fin d) (Fin d) ℝ)) (p k) =
      C ((-1 : ℝ) ^ (k + 1)) * p k := by
    apply MvPolynomial.funext
    intro x
    simpa only [eval_linearSubst, Matrix.neg_mulVec, Matrix.one_mulVec, eval_mul,
      eval_C] using hp k (by omega) x
  have hderiv := congrArg (fun q => eval ξ (pderiv i q)) hpoly
  simp only [pderiv_linearSubst, Matrix.neg_apply, Matrix.one_apply,
    neg_zero, apply_ite, map_neg, map_one, map_zero, ite_mul, one_mul, neg_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    eval_linearSubst, Matrix.neg_mulVec, Matrix.one_mulVec, pderiv_C_mul,
    eval_mul, eval_C] at hderiv
  have hd : eval (-ξ) (pderiv i (p k)) = (-1) ^ k * eval ξ (pderiv i (p k)) := by
    rw [pow_succ, mul_neg_one, neg_mul] at hderiv
    exact neg_injective hderiv
  simp only [correctorField, hk, ite_false, eval_sub, eval_mul, eval_C, eval_X,
    eval_sum, Pi.neg_apply, hd, hp k (by omega), pow_succ,
    mul_neg, Finset.sum_neg_distrib]
  ring

private theorem energyPolynomial_zero (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M : ℕ) :
    energyPolynomial D p M 0 = energyPolynomial D p 0 0 := by
  classical
  unfold energyPolynomial
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp only [Nat.zero_add, Finset.sum_range_one]
    · intro j _ hj
      simp only [Nat.zero_add, Nat.le_zero, hj, ite_false]
    · simp
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro j _
    rw [ite_eq_right (by omega)]
  · simp

/-- For a corrector sequence truncated at `M`, each `energyPolynomial` of order `l ≤ 2 * M + 1` has
parity `(-1)^l` under reflection, so its Gaussian mean vanishes for odd `l`. The leading
`energyCoeff` equals one. -/
theorem energy_polynomial_parity {d : ℕ} (V : EKPotential d) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ)
        (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p), ∀ M : ℕ,
        (∀ l ≤ 2 * M + 1,
          (∀ ξ : Fin d → ℝ,
            eval (-ξ) (energyPolynomial (saddleCorrectorData V hS) p M l) =
              (-1) ^ l * eval ξ (energyPolynomial (saddleCorrectorData V hS) p M l)) ∧
          (Odd l → gaussMean (saddleAbsHessian V) hS.2.2
            (energyPolynomial (saddleCorrectorData V hS) p M l) = 0)) ∧
        energyCoeff (saddleCorrectorData V hS) p M 0 = 1 := by
  classical
  obtain ⟨hS, hparity⟩ := saddleCorrectorSeq_parity V
  obtain ⟨_, hleading⟩ := capCoeff_zero V
  refine ⟨hS, fun p hp M => ?_⟩
  let D := saddleCorrectorData V hS
  have hfield := correctorField_parity D p (hparity p hp)
  have hweight (n : ℕ) (ξ : Fin d → ℝ) :
      eval (-ξ) (weightPoly D.P n) = (-1) ^ n * eval ξ (weightPoly D.P n) :=
    (weight_coefficients V n).2 ξ
  have henergy (l : ℕ) (ξ : Fin d → ℝ) :
      eval (-ξ) (energyPolynomial D p M l) =
        (-1) ^ l * eval ξ (energyPolynomial D p M l) := by
    simp only [energyPolynomial, eval_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hkj : k + j ≤ l
    · simp only [hkj, ite_true, eval_mul, eval_sum, hweight, hfield, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsign : (-1 : ℝ) ^ (l - k - j) * (-1) ^ k * (-1) ^ j = (-1) ^ l := by
        rw [← pow_add, ← pow_add, show l - k - j + k + j = l by omega]
      calc
        _ = ((-1 : ℝ) ^ (l - k - j) * (-1) ^ k * (-1) ^ j) *
            (eval ξ (weightPoly D.P (l - k - j)) *
              (eval ξ (correctorField D p k i) * eval ξ (correctorField D p j i))) :=
          by ring
        _ = _ := by rw [hsign]
    · simp only [hkj, ite_false, map_zero, mul_zero]
  constructor
  · intro l _
    refine ⟨henergy l, fun hl => ?_⟩
    apply ((polynomial_gaussian_integrable (saddleAbsHessian V) hS.2.2
      (energyPolynomial D p M l) 1 zero_lt_one).2 ?_).2
    intro ξ
    rw [henergy l, hl.neg_one_pow, neg_one_mul]
  · change gaussMean D.S D.posDef (energyPolynomial D p M 0) = 1
    rw [energyPolynomial_zero]
    exact hleading p hp

end EyringKramer.CorrectorAnalysis

end
