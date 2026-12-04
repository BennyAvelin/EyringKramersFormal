/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Calculus.Taylor
import TauCeti.Analysis.Calculus.Taylor.Integral

/-! # A uniform fourth-order bound for the cubic Taylor remainder

A bound for the fourth derivative on a compact convex set controls the error of the
degree-three Taylor polynomial throughout the set.
-/

public section

open Set MeasureTheory

namespace EyringKramer

/-- For a `C⁴` function near a compact convex set `K` and a base point `a ∈ K`, there is a
positive constant `C` that bounds the fourth derivative on `K`. The degree-three Taylor
remainder at each `x ∈ K` has absolute value at most `C * ‖x - a‖ ^ 4 / 24`. -/
theorem cubic_taylor_remainder_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [_finiteDimensional : FiniteDimensional ℝ E]
    (f : E → ℝ) (Ω : Set E)
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 4 f Ω) (K : Set E) (hK : IsCompact K)
    (hconv : Convex ℝ K) (hKΩ : K ⊆ Ω) (a : E) (ha : a ∈ K) :
    ∃ C > 0, (∀ x ∈ K, ‖iteratedFDeriv ℝ 4 f x‖ ≤ C) ∧
      ∀ x ∈ K, |f x - taylorValue f a 3 (x - a)| ≤ C * ‖x - a‖ ^ 4 / 24 := by
  have hcont : ContinuousOn (iteratedFDeriv ℝ 4 f) K :=
    (ContinuousOn.continuousOn_iteratedFDeriv hf hΩ (by norm_num)).mono hKΩ
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont
  let C := max B 1
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  have hC : ∀ x ∈ K, ‖iteratedFDeriv ℝ 4 f x‖ ≤ C :=
    fun x hx => (hB x hx).trans (le_max_left B 1)
  refine ⟨C, hCpos, hC, ?_⟩
  intro x hx
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + t • (x - a) ∈ K :=
    fun t ht => hconv.add_smul_sub_mem ha hx ht
  have hrem := TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le (f := f) (n := 3)
    (x := a) (y := x - a) (fun t ht => hf.contDiffAt (hΩ.mem_nhds (hKΩ (hseg t ht))))
    (fun t ht => hC _ (hseg t (Ioo_subset_Icc_self ht)))
  have hax : a + (x - a) = x := by abel
  have hfac : ((3 + 1).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  simpa only [hax, hfac, taylorValue, Real.norm_eq_abs, div_eq_inv_mul, smul_eq_mul] using hrem

end EyringKramer
