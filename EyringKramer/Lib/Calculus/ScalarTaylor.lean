/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Calculus.Taylor

import EyringKramer.Lib.Calculus.FiniteTaylor
import EyringKramer.GaussianIntegration.ExpBounds

/-! # Finite scalar Taylor remainders

The finite scalar Taylor remainder admits a uniform bound on compact subsets of an
open set of smoothness and an oriented integral formula along intervals in that set.
The exponential also admits a global quadratic remainder estimate.
-/

public noncomputable section

open Set
open scoped Interval

namespace EyringKramer

private theorem scalar_integral_remainder {f : ℝ → ℝ} {N : ℕ} {Ω : Set ℝ}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ (N + 1 : ℕ) f Ω) {a x : ℝ}
    (hseg : uIcc a x ⊆ Ω) :
    f x - taylorValue f a N (x - a) =
      ∫ t in a..x, (x - t) ^ N / (N.factorial : ℝ) * iteratedDeriv (N + 1) f t := by
  have hax : a + (x - a) = x := by ring
  have hTaylor : f x = taylorValue f a N (x - a) +
      (∫ s in (0 : ℝ)..1, (1 - s) ^ N *
        iteratedFDeriv ℝ (N + 1) f (a + s • (x - a)) (fun _ => x - a)) /
          (N.factorial : ℝ) := by
    have h := map_add_eq_taylorValue_add_integral
      (f := f) (N := N) (a := a) (x := x - a) (fun s hs =>
        hf.contDiffAt (hΩ.mem_nhds (hseg
          ((convex_uIcc a x).add_smul_sub_mem left_mem_uIcc right_mem_uIcc hs))))
    simpa only [hax, taylorValue, div_eq_inv_mul] using h
  calc
    f x - taylorValue f a N (x - a) =
        (∫ s in (0 : ℝ)..1, (1 - s) ^ N *
          iteratedFDeriv ℝ (N + 1) f (a + s • (x - a)) (fun _ => x - a)) /
            (N.factorial : ℝ) := by linarith only [hTaylor]
    _ = (x - a) * ∫ s in (0 : ℝ)..1,
        (x - (a + (x - a) * s)) ^ N / (N.factorial : ℝ) *
          iteratedDeriv (N + 1) f (a + (x - a) * s) := by
      rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp only
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have harg : a + s * (x - a) = a + (x - a) * s := by ring
      have hbase : x - (a + (x - a) * s) = (1 - s) * (x - a) := by ring
      rw [harg, hbase, mul_pow, pow_succ]
      ring
    _ = ∫ t in a..x,
        (x - t) ^ N / (N.factorial : ℝ) * iteratedDeriv (N + 1) f t := by
      simpa only [smul_eq_mul, mul_zero, mul_one, add_zero, hax] using
        (intervalIntegral.smul_integral_comp_add_mul
          (fun t => (x - t) ^ N / (N.factorial : ℝ) * iteratedDeriv (N + 1) f t)
          (x - a) a (a := 0) (b := 1))

/-- A scalar `C^{N+1}` function on an open set has a degree-`N` Taylor remainder bounded
by `C * |x - a| ^ (N + 1)` uniformly for `x` in a compact subset and fixed base point `a`.
The oriented integral formula applies when the interval between `a` and `x` lies in
the open set. For all real `t`, `|Real.exp t - 1 - t| ≤ t ^ 2 * Real.exp |t| / 2`. -/
theorem finite_scalar_taylor_and_exp_remainder :
    (∀ (f : ℝ → ℝ) (N : ℕ) (Ω : Set ℝ), IsOpen Ω →
      ContDiffOn ℝ (N + 1 : ℕ) f Ω → ∀ (a : ℝ) (K : Set ℝ),
      a ∈ Ω → IsCompact K → K ⊆ Ω → ∃ C > 0, ∀ x ∈ K,
      |f x - taylorValue f a N (x - a)| ≤ C * |x - a| ^ (N + 1) ∧
      (uIcc a x ⊆ Ω → f x - taylorValue f a N (x - a) =
        ∫ t in a..x, (x - t) ^ N / (N.factorial : ℝ) * iteratedDeriv (N + 1) f t)) ∧
    (∀ t : ℝ, |Real.exp t - 1 - t| ≤ t ^ 2 * Real.exp |t| / 2) := by
  constructor
  · intro f N Ω hΩ hf a K ha hK hKΩ
    obtain ⟨C, hC, hbound⟩ := finite_taylor_bound_and_lagrange.1 f N Ω hΩ hf a K ha hK hKΩ
    exact ⟨C, hC, fun x hx =>
      ⟨by simpa only [Real.norm_eq_abs] using hbound x hx,
        fun hseg => scalar_integral_remainder hΩ hf hseg⟩⟩
  · exact fun t => (exp_remainder_bounds t).1

end EyringKramer

end
