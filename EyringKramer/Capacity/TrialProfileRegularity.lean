/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Capacity.TruncatedProfile
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import EyringKramer.Frozen.Thm.SaddleAxisSpec

/-! # Regularity of the constantly extended Gaussian profile

The constantly extended Gaussian profile `truncatedProfile` is locally Lipschitz and has slope
`truncatedSlope` away from its two truncation points.
-/

public noncomputable section

open MeasureTheory Set Filter Topology

namespace EyringKramer

/-- The two corners of the truncated profile preserve local Lipschitz regularity. -/
theorem truncatedProfile_locallyLipschitz {d : ℕ} (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) (ε : Ioc (0 : ℝ) 1) :
    LocallyLipschitz (truncatedProfile V r ε) := by
  let j := neckj V r
  let f : ℝ → ℝ := fun s => Real.exp (-saddleLongQuad V s / ε)
  let F : ℝ → ℝ := fun s => (∫ t in s..j, f t) / truncatedNormalization V r ε
  have hf : Continuous f := by unfold f saddleLongQuad; fun_prop
  have hF (s : ℝ) : HasDerivAt F (-f s / truncatedNormalization V r ε) s :=
    (intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable s j)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).div_const _
  have hFc : ContDiff ℝ 1 F := contDiff_one_iff_deriv.2
    ⟨fun s => (hF s).differentiableAt,
      (hf.neg.div_const _).congr (fun s => (hF s).deriv.symm)⟩
  have hj : 0 < j := Real.sqrt_pos.mpr
    (div_pos r.property.pos (mul_pos (by norm_num) (saddleAxis_spec V).1))
  have hnorm : F (-j) = 1 := by
    dsimp only [F]
    have hN : truncatedNormalization V r ε = ∫ t in -j..j, f t := by
      rw [truncatedNormalization, neckJ_eq_Ioo V (saddleAxis_spec V).1,
        ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le (by linarith)]
    rw [← hN, div_self (truncated_profile_spec V r ε).1.ne']
  have heq : truncatedProfile V r ε = fun s => F (min (max s (-j)) j) := by
    funext s
    by_cases hl : s ≤ -j
    · rw [(truncated_profile_spec V r ε).2.1 s hl, max_eq_right hl,
        min_eq_left (by linarith), hnorm]
    by_cases hr : j ≤ s
    · rw [(truncated_profile_spec V r ε).2.2.1 s hr,
        max_eq_left (not_le.mp hl).le, min_eq_right hr]
      simp only [F, intervalIntegral.integral_same, zero_div]
    rw [max_eq_left (not_le.mp hl).le, min_eq_left (not_le.mp hr).le]
    rw [truncatedProfile, ite_eq_right hl, ite_eq_right hr, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (not_le.mp hr).le]
  rw [heq]
  exact hFc.locallyLipschitz.comp
    (((LipschitzWith.id.max_const (-j)).min_const j).locallyLipschitz)

/-- Away from its two truncation points the weak slope is the classical slope. -/
theorem truncatedProfile_hasDerivAt {d : ℕ} (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) (ε : Ioc (0 : ℝ) 1) (s : ℝ)
    (hl : s ≠ -neckj V r) (hr : s ≠ neckj V r) :
    HasDerivAt (truncatedProfile V r ε) (truncatedSlope V r ε s) s := by
  have hJ := neckJ_eq_Ioo V (saddleAxis_spec V).1 (r : ℝ)
  by_cases hleft : s < -neckj V r
  · have hs : s ∉ neckJ V r := by rw [hJ]; exact fun h => (hleft.trans h.1).false
    rw [truncatedSlope, indicator_of_notMem hs]
    apply (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hleft] with t ht
    exact (truncated_profile_spec V r ε).2.1 t ht.le
  by_cases hright : neckj V r < s
  · have hs : s ∉ neckJ V r := by rw [hJ]; exact fun h => (h.2.trans hright).false
    rw [truncatedSlope, indicator_of_notMem hs]
    apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hright] with t ht
    exact (truncated_profile_spec V r ε).2.2.1 t ht.le
  have hs : s ∈ neckJ V r := by
    rw [hJ]
    exact ⟨lt_of_le_of_ne (not_lt.mp hleft) hl.symm,
      lt_of_le_of_ne (not_lt.mp hright) hr⟩
  rw [truncatedSlope, indicator_of_mem hs]
  exact (truncated_profile_spec V r ε).2.2.2.2 s hs

end EyringKramer
