/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.Integrals
import EyringKramer.Examples.Quartic.FiniteRemainders
import EyringKramer.Examples.Quartic.Moments

/-!
# The two quartic integral expansions

The uniform finite expansion in powers of `√ε`
has vanishing odd coefficients; the even ones are the explicit Gaussian moments.
-/

public section

open MeasureTheory Set ProbabilityTheory

namespace EyringKramer.Quartic

/-- For each fixed `ℓ`, the integrals `saddleIntegral ℓ ε` and `minimumIntegral ℓ ε`
share the expansion `1 + 3ε/4 + 105ε²/32 + O(ε³)` after their respective Gaussian
normalizations, uniformly for sufficiently small positive noise. -/
theorem two_integral_expansions (ℓ : Ioo (0 : ℝ) (1 / 2)) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |saddleIntegral ℓ ε / Real.sqrt (2 * Real.pi * ε) -
          (1 + 3 / 4 * ε + 105 / 32 * (ε : ℝ) ^ 2)| ≤ C * (ε : ℝ) ^ 3 ∧
      |minimumIntegral ℓ ε / Real.sqrt (Real.pi * ε) -
          (1 + 3 / 4 * ε + 105 / 32 * (ε : ℝ) ^ 2)| ≤ C * (ε : ℝ) ^ 3 := by
  obtain ⟨hodd, C, ε₀, hC, hε₀, h⟩ := integrated_weight_remainders ℓ
  refine ⟨C, ε₀, hC, hε₀, fun ε hε => ?_⟩
  obtain ⟨hs, hm⟩ := h ε hε
  have hsq2 : Real.sqrt (ε : ℝ) ^ 2 = ε := Real.sq_sqrt ε.property.1.le
  have hsq4 : Real.sqrt (ε : ℝ) ^ 4 = (ε : ℝ) ^ 2 := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, hsq2]
  have ho1 := hodd 1 odd_one
  have ho3 := hodd 3 ⟨1, rfl⟩
  have ho5 := hodd 5 ⟨2, rfl⟩
  have hS : ∑ k ∈ Finset.range 6,
      (∫ x : ℝ, saddleWeightCoefficient k x ∂gaussianReal 0 1) * Real.sqrt (ε : ℝ) ^ k =
      1 + 3 / 4 * ε + 105 / 32 * (ε : ℝ) ^ 2 := by
    have h0 : (∫ x : ℝ, saddleWeightCoefficient 0 x ∂gaussianReal 0 1) = 1 := by
      simp [saddleWeightCoefficient]
    have h2 : (∫ x : ℝ, saddleWeightCoefficient 2 x ∂gaussianReal 0 1) = 3 / 4 := by
      rw [← saddle_low_moments.1]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      norm_num [saddleWeightCoefficient]
    have h4 : (∫ x : ℝ, saddleWeightCoefficient 4 x ∂gaussianReal 0 1) = 105 / 32 := by
      rw [← saddle_low_moments.2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      norm_num [saddleWeightCoefficient, Nat.factorial]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h2, h4, ho1.1, ho3.1, ho5.1,
      hsq2, hsq4]
    ring
  have hM : ∑ k ∈ Finset.range 6,
      (∫ x : ℝ, minimumWeightCoefficient k x ∂gaussianReal 0 (1 / 2)) *
        Real.sqrt (ε : ℝ) ^ k =
      1 + 3 / 4 * ε + 105 / 32 * (ε : ℝ) ^ 2 := by
    have h0 : (∫ x : ℝ, minimumWeightCoefficient 0 x ∂gaussianReal 0 (1 / 2)) = 1 := by
      simp [minimumWeightCoefficient]
    have h2 : (∫ x : ℝ, minimumWeightCoefficient 2 x ∂gaussianReal 0 (1 / 2)) = 3 / 4 := by
      rw [← minimum_low_moments.2.2.2.2.2.1]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      norm_num [minimumWeightCoefficient, Finset.sum_range_succ, Nat.factorial]
      ring
    have h4 : (∫ x : ℝ, minimumWeightCoefficient 4 x ∂gaussianReal 0 (1 / 2)) =
        105 / 32 := by
      rw [← minimum_low_moments.2.2.2.2.2.2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      norm_num [minimumWeightCoefficient, Finset.sum_range_succ, Nat.factorial]
      ring
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h2, h4, ho1.2, ho3.2, ho5.2,
      hsq2, hsq4]
    ring
  rw [hS] at hs
  rw [hM] at hm
  exact ⟨hs, hm⟩

end EyringKramer.Quartic

end
