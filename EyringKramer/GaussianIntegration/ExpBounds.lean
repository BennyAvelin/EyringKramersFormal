/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Scalar exponential bounds for Gaussian remainders

Prove scalar bounds on the linear and symmetric exponential remainders.
The Lagrange remainder for the linear Taylor polynomial supplies the factor `1 / 2`.
-/

public section

namespace EyringKramer

private theorem abs_exp_remainder_le (t : ℝ) :
    |Real.exp t - 1 - t| ≤ t ^ 2 * Real.exp |t| / 2 := by
  by_cases ht : t = 0
  · norm_num [ht]
  have h0t : (0 : ℝ) ≠ t := Ne.symm ht
  have hd : derivWithin Real.exp (Set.uIcc 0 t) 0 = 1 := by
    rw [(Real.hasDerivAt_exp 0).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_uIcc h0t) 0 Set.left_mem_uIcc), Real.exp_zero]
  obtain ⟨u, hu, heq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (f := Real.exp) (n := 1) h0t Real.contDiff_exp.contDiffOn
  have hTaylor : taylorWithinEval Real.exp 1 (Set.uIcc 0 t) 0 t = 1 + t := by
    rw [taylorWithinEval_succ Real.exp 0]
    norm_num [iteratedDerivWithin_one, hd]
  have heq' : Real.exp t - 1 - t = Real.exp u * t ^ 2 / 2 := by
    rw [hTaylor] at heq
    simpa only [sub_add_eq_sub_sub, Nat.reduceAdd, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
      sub_zero, Nat.factorial, Nat.succ_eq_add_one, zero_add, mul_one, Nat.cast_ofNat] using heq
  have hu_le : u ≤ |t| :=
    hu.2.le.trans (max_le (abs_nonneg t) (le_abs_self t))
  rw [heq', abs_of_nonneg (by positivity)]
  calc
    Real.exp u * t ^ 2 / 2 ≤ Real.exp |t| * t ^ 2 / 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hu_le) (sq_nonneg t))
        (by norm_num)
    _ = t ^ 2 * Real.exp |t| / 2 := by rw [mul_comm (Real.exp |t|)]

/-- Linear and symmetric exponential remainders, with constants valid for every real `t`. -/
theorem exp_remainder_bounds (t : ℝ) :
    |Real.exp t - 1 - t| ≤ t ^ 2 * Real.exp |t| / 2 ∧
      0 ≤ Real.exp t + Real.exp (-t) - 2 ∧
      Real.exp t + Real.exp (-t) - 2 ≤ t ^ 2 * Real.exp |t| := by
  have hp := abs_exp_remainder_le t
  have hn := abs_exp_remainder_le (-t)
  rw [neg_sq, abs_neg] at hn
  refine ⟨hp, ?_, ?_⟩
  · linarith only [Real.add_one_le_exp t, Real.add_one_le_exp (-t)]
  · have hp' := (le_abs_self (Real.exp t - 1 - t)).trans hp
    have hn' := (le_abs_self (Real.exp (-t) - 1 - -t)).trans hn
    linarith only [hp', hn']

/-- For `ε > 0`, if `|r| ≤ a / 4`, then the Gaussian factor `exp (-a / ε)` times either
signed perturbation `exp (±r / ε)` is bounded by `exp (-(3 / 4) * a / ε)`. -/
theorem exp_neg_div_mul_exp_le_of_abs_le {a r ε σ : ℝ} (hε : 0 < ε)
    (hr : |r| ≤ a / 4) (hσ : σ = 1 ∨ σ = -1) :
    Real.exp (-a / ε) * Real.exp (σ * r / ε) ≤
      Real.exp (-((3 / 4 : ℝ) * a) / ε) := by
  have hsr : σ * r ≤ a / 4 := by
    rcases hσ with rfl | rfl
    · simpa only [one_mul] using (le_abs_self r).trans hr
    · simpa only [neg_one_mul] using (neg_le_abs r).trans hr
  rw [← Real.exp_add, ← add_div]
  apply Real.exp_le_exp.mpr
  apply (div_le_div_iff_of_pos_right hε).mpr
  linarith only [hsr]

/-- For a positive gap `c` and positive noise `ε`, `exp (-c / ε) ≤ ε / c`. -/
theorem exp_neg_div_le_div {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    Real.exp (-c / ε) ≤ ε / c := by
  simpa only [Nat.factorial_one, Nat.cast_one, pow_one, one_div_div, neg_div] using
    TauCeti.exp_neg_le_factorial_div_pow (div_pos hc hε) 1

/-- For a positive gap `c` and positive noise `ε`, `exp (-c / ε) ≤ (2 / c²) * ε²`. -/
theorem exp_neg_div_le_mul_sq {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    Real.exp (-c / ε) ≤ (2 / c ^ 2) * ε ^ 2 := by
  calc
    _ = Real.exp (-(c / ε)) := by rw [neg_div]
    _ ≤ (Nat.factorial 2 : ℝ) / (c / ε) ^ 2 :=
      TauCeti.exp_neg_le_factorial_div_pow (div_pos hc hε) 2
    _ = _ := by norm_num; field_simp

end EyringKramer
