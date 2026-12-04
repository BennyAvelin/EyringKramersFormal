/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.Integrals
import EyringKramer.Examples.Quartic.AllOrderRemainders
import EyringKramer.Examples.Quartic.Jacobian
import Mathlib.Data.Nat.Choose.Cast

/-!
# Factorial evaluation of the normalized quartic minimum coefficients

The even inverse-Jacobian coefficients give the factorial expression and the
finite-order expansion of `minimumIntegral` after division by `sqrt(π ε)`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace EyringKramer.Quartic

/-- The even Jacobian coefficients give the factorial coefficients of the
normalized minimum integral at every fixed order. -/
theorem minimum_coefficient_eq_factorial :
    (∀ n : ℕ, minimumCoefficient n = factorialCoefficient n) ∧
      ∀ (ℓ : Ioo (0 : ℝ) (1 / 2)) (N : ℕ), ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |minimumIntegral ℓ ε / Real.sqrt (Real.pi * ε) -
            ∑ n ∈ Finset.range (N + 1), factorialCoefficient n * (ε : ℝ) ^ n| ≤
            C * (ε : ℝ) ^ (N + 1) := by
  have hcoeff (n : ℕ) : minimumCoefficient n = factorialCoefficient n := by
    obtain ⟨hJacobian, hMoment⟩ := jacobian_even_coefficients n
    have hGaussian :
        (∫ x : ℝ, x ^ (2 * n) ∂gaussianReal 0 (1 / 2)) =
          ((2 * n).factorial : ℝ) / (4 ^ n * (n.factorial : ℝ)) := by
      calc
        _ = (∫ x : ℝ, x ^ (2 * n) * Real.exp (-x ^ 2)) / Real.sqrt Real.pi := by
          rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1 / 2 : ℝ≥0) ≠ 0),
            ← integral_div]
          apply integral_congr_ae
          refine ae_of_all _ fun x => ?_
          simp only [gaussianPDFReal, sub_zero, smul_eq_mul,
            show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 from rfl,
            show 2 * Real.pi * (1 / 2) = Real.pi by ring,
            show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one]
          ring
        _ = _ := by
          simpa only [div_one, mul_one, one_pow] using
            hMoment (⟨1, zero_lt_one, le_rfl⟩ : Ioc (0 : ℝ) 1)
    rw [minimumCoefficient, hJacobian, hGaussian, factorialCoefficient,
      Nat.cast_choose ℝ (by omega : 2 * n ≤ 4 * n),
      show 4 * n - 2 * n = 2 * n by omega, pow_mul,
      show (2 : ℝ) ^ 2 = 4 by norm_num]
    have hPower : (16 : ℝ) ^ n = 4 ^ n * 4 ^ n := by
      rw [← mul_pow]
      norm_num
    rw [hPower]
    field_simp
  refine ⟨hcoeff, fun ℓ N => ?_⟩
  obtain ⟨C, ε₀, hC, hε₀, hRemainder⟩ := (all_order_integral_remainders ℓ).1 N
  refine ⟨C, ε₀, hC, hε₀, fun ε hε => ?_⟩
  simpa only [hcoeff] using (hRemainder ε hε).2

end EyringKramer.Quartic

end
