/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.Integrals
import EyringKramer.Examples.Quartic.SaddleCoefficients

/-!
# Growth of the quartic factorial coefficient ratio

The exact factorial ratio is `4n + 3 / (4(n + 1))`. The saddle coefficient
evaluation transfers this identity to the actual Gaussian coefficients. Their
ratio is asymptotic to `4n` and tends to infinity; the same evaluation then
transports both limits to `factorialCoefficient`.
-/

public noncomputable section

open Filter Topology

namespace EyringKramer.Quartic

private theorem factorialCoefficient_ratio (n : ℕ) :
    factorialCoefficient (n + 1) / factorialCoefficient n =
      4 * (n : ℝ) + 3 / (4 * ((n : ℝ) + 1)) := by
  have hf (k : ℕ) : (k.factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold factorialCoefficient
  rw [show 4 * (n + 1) = (((4 * n + 1) + 1) + 1) + 1 by omega,
    show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp [hf, hn]
  ring

private theorem saddle_ratio_growth :
    Tendsto (fun n : ℕ =>
      (saddleCoefficient (n + 1) / saddleCoefficient n) / (4 * (n : ℝ)))
      atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => saddleCoefficient (n + 1) / saddleCoefficient n)
      atTop atTop := by
  constructor
  · have hsmall : Tendsto (fun n : ℕ =>
        (3 / 16 : ℝ) * (1 / ((n : ℝ) + 1)) * (1 / (n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (3 / 16)).mul
          (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hlim := (tendsto_const_nhds (x := (1 : ℝ))).add hsmall
    simp only [add_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [saddle_coefficient_eq_factorial, saddle_coefficient_eq_factorial,
      factorialCoefficient_ratio]
    field_simp [hn0, hn1]
    ring
  · apply tendsto_atTop_mono (f := fun n : ℕ => 4 * (n : ℝ))
    · intro n
      rw [saddle_coefficient_eq_factorial, saddle_coefficient_eq_factorial,
        factorialCoefficient_ratio]
      exact le_add_of_nonneg_right (by positivity)
    · exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 4)

/-- The ratio `factorialCoefficient (n + 1) / factorialCoefficient n` is
asymptotic to `4n` and tends to infinity. -/
theorem factorial_ratio_growth :
    Tendsto (fun n : ℕ =>
      (factorialCoefficient (n + 1) / factorialCoefficient n) / (4 * (n : ℝ)))
      atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => factorialCoefficient (n + 1) / factorialCoefficient n)
      atTop atTop := by
  simpa only [saddle_coefficient_eq_factorial] using saddle_ratio_growth

end EyringKramer.Quartic

end
