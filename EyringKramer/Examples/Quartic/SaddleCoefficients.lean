/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.Integrals
import EyringKramer.Examples.Quartic.Moments

/-!
# Factorial evaluation of the normalized saddle coefficients

The coefficient at order `ε^n` is the standard Gaussian `4n`-th moment,
divided by `4^n n!`, giving `factorialCoefficient n`.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory

namespace EyringKramer.Quartic

/-- The normalized saddle coefficient `saddleCoefficient n` equals
`factorialCoefficient n = (4n)! / (16^n (2n)! n!)`. -/
theorem saddle_coefficient_eq_factorial (n : ℕ) :
    saddleCoefficient n = factorialCoefficient n := by
  have heven : Even (2 * n) := even_two_mul n
  simp only [saddleCoefficient, saddleWeightCoefficient, ite_eq_left heven,
    show 2 * n / 2 = n by omega, show 2 * (2 * n) = 4 * n by omega, integral_div]
  rw [show 4 * n = 2 * (2 * n) by omega, gaussian_even_moment 1 (by norm_num)]
  simp only [NNReal.coe_one, one_pow, mul_one]
  unfold factorialCoefficient
  have hp : (2 : ℝ) ^ (2 * n) * 4 ^ n = 16 ^ n := by
    rw [pow_mul, ← mul_pow]
    norm_num
  rw [show 2 * (2 * n) = 4 * n by omega, div_div]
  congr 1
  calc
    _ = (2 ^ (2 * n) * 4 ^ n) * ((2 * n).factorial : ℝ) * (n.factorial : ℝ) := by
      ring
    _ = _ := by rw [hp]

end EyringKramer.Quartic

end
