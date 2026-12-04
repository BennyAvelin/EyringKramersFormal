/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.WeightPoly

/-!
# The first five weight polynomials and the first two mass coefficients

Compute the coefficients through order four of the defining formal exponential,
including its constant term, and the first two Gaussian mass coefficients.
-/

public noncomputable section

open MvPolynomial

namespace EyringKramer

private theorem coeff_subst_exp {R : Type*} [CommRing R] [Algebra ℚ R]
    (g : PowerSeries R) (hg : g.constantCoeff = 0) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.subst g (PowerSeries.exp R)) =
      ∑ k ∈ Finset.range (m + 1),
        algebraMap ℚ R (1 / (k.factorial : ℚ)) * PowerSeries.coeff m (g ^ k) := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero' hg)]
  simp only [PowerSeries.coeff_exp, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k hk
  by_contra hkm
  have hmk : m < k := by
    simp only [Finset.mem_coe, Finset.mem_range] at hkm
    omega
  have hz : PowerSeries.coeff m (g ^ k) = 0 :=
    PowerSeries.coeff_of_lt_order m
      (lt_of_lt_of_le (by exact_mod_cast hmk)
        (PowerSeries.le_order_pow_of_constantCoeff_eq_zero k hg))
  exact hk (by simp only [hz, mul_zero])

private theorem weightPoly_sum {d : ℕ} (P : ℕ → MvPolynomial (Fin d) ℝ) (m : ℕ) :
    weightPoly P m = ∑ k ∈ Finset.range (m + 1),
      algebraMap ℚ (MvPolynomial (Fin d) ℝ) (1 / (k.factorial : ℚ)) *
        PowerSeries.coeff m
          ((-∑ l ∈ Finset.Icc 1 m, PowerSeries.monomial l (P (l + 2))) ^ k) := by
  apply coeff_subst_exp
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [map_neg, map_sum, PowerSeries.coeff_monomial]
  rw [Finset.sum_eq_zero, neg_zero]
  intro l hl
  simp only [Finset.mem_Icc] at hl
  simp only [ite_eq_right (by omega : ¬0 = l)]

/-- Coefficients through order four of the formal exponential defining the weights. -/
theorem weightPoly_first_five {d : ℕ} (P : ℕ → MvPolynomial (Fin d) ℝ) :
    weightPoly P 0 = 1 ∧ weightPoly P 1 = -P 3 ∧
    weightPoly P 2 = C (1 / 2) * P 3 ^ 2 - P 4 ∧
    weightPoly P 3 = -P 5 + P 3 * P 4 - C (1 / 6) * P 3 ^ 3 ∧
    weightPoly P 4 = -P 6 + P 3 * P 5 + C (1 / 2) * P 4 ^ 2 - C (1 / 2) * P 3 ^ 2 * P 4 +
      C (1 / 24) * P 3 ^ 4 := by
  have half : (C (1 / 2) : MvPolynomial (Fin d) ℝ) * 2 = 1 := by
    rw [← map_ofNat C, ← map_mul]
    norm_num
  have sixth : (C (1 / 6) : MvPolynomial (Fin d) ℝ) * 3 = C (1 / 2) := by
    rw [← map_ofNat C, ← map_mul]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [weightPoly_sum] <;>
    norm_num [Finset.sum_range_succ, Finset.sum_Icc_succ_top, pow_succ,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_monomial, PowerSeries.coeff_one, map_neg, map_add]
  · ring
  · linear_combination P 3 * P 4 * half
  · linear_combination P 3 * P 5 * half - P 3 ^ 2 * P 4 * sixth

/-- The first two mass coefficients are the Gaussian means of the weights at orders two and four. -/
theorem massCoeff_one_two {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (P : ℕ → MvPolynomial (Fin d) ℝ) :
    massCoeff S hS P 1 = gaussMean S hS (C (1 / 2) * P 3 ^ 2 - P 4) ∧
      massCoeff S hS P 2 = gaussMean S hS (weightPoly P 4) := by
  constructor
  · change gaussMean S hS (weightPoly P 2) = _
    rw [(weightPoly_first_five P).2.2.1]
  · rfl

end EyringKramer

end
