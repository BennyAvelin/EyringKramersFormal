/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Even smooth cutoffs

A smooth bump centered at zero equals one on a prescribed inner ball, vanishes from the outer
radius onward, and has globally bounded derivatives.
-/

public section

open Set

namespace EyringKramer.CorrectorAnalysis

/-- For radii `0 < a < b` in a finite-dimensional real inner product space, there is an even,
compactly supported smooth cutoff valued in `[0, 1]`. It equals one on `‖x‖ ≤ a`, vanishes on
`b ≤ ‖x‖`, and has a global bound for each iterated derivative. -/
theorem exists_even_smooth_cutoff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (a b : ℝ) (ha : 0 < a)
    (hab : a < b) :
    ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      (∀ x, χ (-x) = χ x) ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, ‖x‖ ≤ a → χ x = 1) ∧ (∀ x, b ≤ ‖x‖ → χ x = 0) ∧
      ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k χ x‖ ≤ C := by
  let f : ContDiffBump (0 : E) := ⟨a, b, ha, hab⟩
  refine ⟨f, f.contDiff, f.hasCompactSupport, f.neg, fun x => ⟨f.nonneg, f.le_one⟩,
    ?_, ?_, ?_⟩
  · intro x hx
    exact f.one_of_mem_closedBall (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx)
  · intro x hx
    exact f.zero_of_le_dist (by simpa only [dist_zero_right] using hx)
  · intro k
    obtain ⟨C, _, hC⟩ := f.hasCompactSupport.exists_bound_iteratedFDeriv f.contDiff k
    exact ⟨C, hC k le_rfl⟩

end EyringKramer.CorrectorAnalysis
