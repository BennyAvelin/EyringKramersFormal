/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Capacity.Trial
import EyringKramer.Setting.SaddleTaylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # The truncated longitudinal trial profile

The normalization, constant extensions, range, and interior derivative of the truncated
longitudinal Gaussian profile `truncatedProfile`.
-/

public section

open MeasureTheory Set Filter Topology

namespace EyringKramer

/--
The truncated Gaussian normalization is positive, the profile equals one to the left of
`-neckj V r` and zero to the right of `neckj V r`, and its values lie in `[0, 1]`. On
`neckJ V r` its derivative is the negative Gaussian density divided by
`truncatedNormalization V r ε`.
-/
theorem truncated_profile_spec {d : ℕ} (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) (ε : Ioc (0 : ℝ) 1) :
    0 < truncatedNormalization V r ε ∧
      (∀ s ≤ -neckj V r, truncatedProfile V r ε s = 1) ∧
      (∀ s, neckj V r ≤ s → truncatedProfile V r ε s = 0) ∧
      (∀ s, truncatedProfile V r ε s ∈ Icc (0 : ℝ) 1) ∧
      ∀ s ∈ neckJ V r, HasDerivAt (truncatedProfile V r ε)
        (-Real.exp (-saddleLongQuad V s / ε) / truncatedNormalization V r ε) s := by
  let f : ℝ → ℝ := fun s => Real.exp (-saddleLongQuad V s / ε)
  have hf : Continuous f := by
    dsimp only [f, saddleLongQuad]
    fun_prop
  have hfpos (s : ℝ) : 0 < f s := Real.exp_pos _
  have hlam : 0 < saddleLam V := (saddle_precision_posDef V).1.1
  have hj : 0 < neckj V r := Real.sqrt_pos.mpr
    (div_pos r.property.pos (mul_pos (by norm_num) hlam))
  have hjj : -neckj V r < neckj V r := neg_lt_self hj
  have hJ := neckJ_eq_Ioo V hlam (r : ℝ)
  have hnorm : truncatedNormalization V r ε = ∫ s in -neckj V r..neckj V r, f s := by
    rw [truncatedNormalization, hJ, ← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hjj.le]
  have hpos : 0 < truncatedNormalization V r ε := by
    rw [hnorm]
    exact intervalIntegral.integral_pos hjj hf.continuousOn (fun s _ => (hfpos s).le)
      ⟨0, ⟨(neg_lt_zero.mpr hj).le, hj.le⟩, hfpos 0⟩
  refine ⟨hpos, ?_, ?_, ?_, ?_⟩
  · intro s hs
    simp only [truncatedProfile, ite_eq_left hs]
  · intro s hs
    have hsleft : ¬s ≤ -neckj V r := not_le.mpr (hjj.trans_le hs)
    simp only [truncatedProfile, ite_eq_right hsleft, ite_eq_left hs]
  · intro s
    by_cases hleft : s ≤ -neckj V r
    · simp only [truncatedProfile, ite_eq_left hleft, mem_Icc, zero_le_one, le_refl, and_self]
    by_cases hright : neckj V r ≤ s
    · simp only [truncatedProfile, ite_eq_right hleft, ite_eq_left hright, mem_Icc,
        le_refl, zero_le_one, and_self]
    have hsleft : -neckj V r ≤ s := (lt_of_not_ge hleft).le
    have hsright : s ≤ neckj V r := (lt_of_not_ge hright).le
    rw [truncatedProfile, ite_eq_right hleft, ite_eq_right hright]
    change (∫ t in Icc s (neckj V r), f t) / truncatedNormalization V r ε ∈ Icc 0 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsright]
    refine ⟨div_nonneg ?_ hpos.le, (div_le_one hpos).mpr ?_⟩
    · exact intervalIntegral.integral_nonneg_of_forall hsright (fun t => (hfpos t).le)
    · rw [hnorm]
      exact intervalIntegral.integral_mono_interval hsleft hsright le_rfl
        (Eventually.of_forall fun t => (hfpos t).le) (hf.intervalIntegrable _ _)
  · intro s hs
    rw [hJ] at hs
    have hderiv := (intervalIntegral.integral_hasDerivAt_left
      (hf.intervalIntegrable s (neckj V r)) hf.stronglyMeasurable.stronglyMeasurableAtFilter
      hf.continuousAt).div_const (truncatedNormalization V r ε)
    apply hderiv.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    rw [truncatedProfile, ite_eq_right (not_le.mpr ht.1), ite_eq_right (not_le.mpr ht.2),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2.le]

end EyringKramer
