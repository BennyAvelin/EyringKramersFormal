/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.Competitors
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regularity of the exact quartic neck profile

The constant extensions at the ends of the interval are locally Lipschitz.
Their specified slope is the classical derivative away from the two endpoints.
-/

public noncomputable section

open MeasureTheory Set Filter Topology

namespace EyringKramer.Quartic

/-- Positivity of `saddleIntegral`, the range `[0, 1]` and plateau values of `profile`,
and its derivative on `(-ℓ, ℓ)`. -/
theorem exact_profile_spec (ℓ : Ioo (0 : ℝ) (1 / 2)) (ε : Ioc (0 : ℝ) 1) :
    0 < saddleIntegral ℓ ε ∧
      (∀ s ≤ -(ℓ : ℝ), profile ℓ ε s = 1) ∧
      (∀ s, (ℓ : ℝ) ≤ s → profile ℓ ε s = 0) ∧
      (∀ s, profile ℓ ε s ∈ Icc (0 : ℝ) 1) ∧
      ∀ s ∈ Ioo (-(ℓ : ℝ)) ℓ, HasDerivAt (profile ℓ ε)
        (-Real.exp ((well s - 1 / 4) / ε) / saddleIntegral ℓ ε) s := by
  let f : ℝ → ℝ := fun s => Real.exp ((well s - 1 / 4) / ε)
  have hf : Continuous f := by unfold f well; fun_prop
  have hfpos (s : ℝ) : 0 < f s := Real.exp_pos _
  have hjj : -(ℓ : ℝ) < ℓ := neg_lt_self ℓ.property.1
  have hnorm : saddleIntegral ℓ ε = ∫ s in -(ℓ : ℝ)..ℓ, f s := by
    rw [saddleIntegral, ← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hjj.le]
  have hpos : 0 < saddleIntegral ℓ ε := by
    rw [hnorm]
    exact intervalIntegral.integral_pos hjj hf.continuousOn (fun s _ => (hfpos s).le)
      ⟨0, ⟨(neg_lt_zero.mpr ℓ.property.1).le, ℓ.property.1.le⟩, hfpos 0⟩
  refine ⟨hpos, ?_, ?_, ?_, ?_⟩
  · intro s hs
    simp only [profile, ite_eq_left hs]
  · intro s hs
    have hsleft : ¬s ≤ -(ℓ : ℝ) := not_le.mpr (hjj.trans_le hs)
    simp only [profile, ite_eq_right hsleft, ite_eq_left hs]
  · intro s
    by_cases hleft : s ≤ -(ℓ : ℝ)
    · simp only [profile, ite_eq_left hleft, mem_Icc, zero_le_one, le_refl, and_self]
    by_cases hright : (ℓ : ℝ) ≤ s
    · simp only [profile, ite_eq_right hleft, ite_eq_left hright, mem_Icc,
        le_refl, zero_le_one, and_self]
    have hsleft : -(ℓ : ℝ) ≤ s := (lt_of_not_ge hleft).le
    have hsright : s ≤ (ℓ : ℝ) := (lt_of_not_ge hright).le
    rw [profile, ite_eq_right hleft, ite_eq_right hright]
    change (∫ t in Icc s (ℓ : ℝ), f t) / saddleIntegral ℓ ε ∈ Icc 0 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsright]
    refine ⟨div_nonneg ?_ hpos.le, (div_le_one hpos).mpr ?_⟩
    · exact intervalIntegral.integral_nonneg_of_forall hsright (fun t => (hfpos t).le)
    · rw [hnorm]
      exact intervalIntegral.integral_mono_interval hsleft hsright le_rfl
        (Eventually.of_forall fun t => (hfpos t).le) (hf.intervalIntegrable _ _)
  · intro s hs
    have hd := (intervalIntegral.integral_hasDerivAt_left
      (hf.intervalIntegrable s (ℓ : ℝ)) hf.stronglyMeasurable.stronglyMeasurableAtFilter
      hf.continuousAt).div_const (saddleIntegral ℓ ε)
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
    rw [profile, ite_eq_right (not_le.mpr ht.1), ite_eq_right (not_le.mpr ht.2),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.2.le]

/-- The two endpoint corners preserve local Lipschitz regularity. -/
theorem exact_profile_locallyLipschitz (ℓ : Ioo (0 : ℝ) (1 / 2))
    (ε : Ioc (0 : ℝ) 1) : LocallyLipschitz (profile ℓ ε) := by
  let f : ℝ → ℝ := fun s => Real.exp ((well s - 1 / 4) / ε)
  let F : ℝ → ℝ := fun s => (∫ t in s..(ℓ : ℝ), f t) / saddleIntegral ℓ ε
  have hf : Continuous f := by unfold f well; fun_prop
  have hF (s : ℝ) : HasDerivAt F (-f s / saddleIntegral ℓ ε) s :=
    (intervalIntegral.integral_hasDerivAt_left (hf.intervalIntegrable s (ℓ : ℝ))
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).div_const _
  have hFc : ContDiff ℝ 1 F := contDiff_one_iff_deriv.2
    ⟨fun s => (hF s).differentiableAt,
      (hf.neg.div_const _).congr (fun s => (hF s).deriv.symm)⟩
  have hnorm : F (-(ℓ : ℝ)) = 1 := by
    dsimp only [F]
    have hN : saddleIntegral ℓ ε = ∫ t in -(ℓ : ℝ)..ℓ, f t := by
      rw [saddleIntegral, ← integral_Ioc_eq_integral_Ioo,
        intervalIntegral.integral_of_le (neg_le_self ℓ.property.1.le)]
    rw [← hN, div_self (exact_profile_spec ℓ ε).1.ne']
  have heq : profile ℓ ε = fun s => F (min (max s (-(ℓ : ℝ))) ℓ) := by
    funext s
    by_cases hl : s ≤ -(ℓ : ℝ)
    · rw [(exact_profile_spec ℓ ε).2.1 s hl, max_eq_right hl,
        min_eq_left (neg_le_self ℓ.property.1.le), hnorm]
    by_cases hr : (ℓ : ℝ) ≤ s
    · rw [(exact_profile_spec ℓ ε).2.2.1 s hr,
        max_eq_left (not_le.mp hl).le, min_eq_right hr]
      simp only [F, intervalIntegral.integral_same, zero_div]
    rw [max_eq_left (not_le.mp hl).le, min_eq_left (not_le.mp hr).le]
    rw [profile, ite_eq_right hl, ite_eq_right hr, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (not_le.mp hr).le]
  rw [heq]
  exact hFc.locallyLipschitz.comp
    (((LipschitzWith.id.max_const (-(ℓ : ℝ))).min_const ℓ).locallyLipschitz)

/-- The specified weak slope agrees with the derivative off the two endpoints. -/
theorem exact_profile_hasDerivAt (ℓ : Ioo (0 : ℝ) (1 / 2))
    (ε : Ioc (0 : ℝ) 1) (s : ℝ) (hl : s ≠ -(ℓ : ℝ)) (hr : s ≠ (ℓ : ℝ)) :
    HasDerivAt (profile ℓ ε) (slope ℓ ε s) s := by
  by_cases hleft : s < -(ℓ : ℝ)
  · have hs : s ∉ Ioo (-(ℓ : ℝ)) ℓ := fun h => (hleft.trans h.1).false
    rw [slope, indicator_of_notMem hs]
    apply (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hleft] with t ht
    exact (exact_profile_spec ℓ ε).2.1 t ht.le
  by_cases hright : (ℓ : ℝ) < s
  · have hs : s ∉ Ioo (-(ℓ : ℝ)) ℓ := fun h => (h.2.trans hright).false
    rw [slope, indicator_of_notMem hs]
    apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hright] with t ht
    exact (exact_profile_spec ℓ ε).2.2.1 t ht.le
  have hs : s ∈ Ioo (-(ℓ : ℝ)) ℓ :=
    ⟨lt_of_le_of_ne (not_lt.mp hleft) hl.symm,
      lt_of_le_of_ne (not_lt.mp hright) hr⟩
  rw [slope, indicator_of_mem hs]
  exact (exact_profile_spec ℓ ε).2.2.2.2 s hs

/-- The exact normalization gives a strictly positive capacity scale. -/
theorem capacityLeading_pos (ℓ : Ioo (0 : ℝ) (1 / 2)) (ε : Ioc (0 : ℝ) 1) :
    0 < capacityLeading ℓ ε := by
  unfold capacityLeading
  exact div_pos
    (mul_pos (mul_pos ε.property.1 (Real.exp_pos _))
      (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) ε.property.1)))
    (exact_profile_spec ℓ ε).1

/-- The Gaussian square-root factor dominates the noise on the prescribed noise range. -/
theorem noise_le_sqrt_two_pi_mul (ε : Ioc (0 : ℝ) 1) :
    (ε : ℝ) ≤ Real.sqrt (2 * Real.pi * (ε : ℝ)) := by
  apply Real.le_sqrt_of_sq_le
  have hπ : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
  calc
    (ε : ℝ) ^ 2 ≤ ε := by nlinarith only [ε.property.1, ε.property.2]
    _ ≤ 2 * Real.pi * (ε : ℝ) :=
      le_mul_of_one_le_left ε.property.1.le hπ

/-- On the fixed neck interval, the well potential is at most the saddle height. -/
theorem well_sub_quarter_nonpos (ℓ : Ioo (0 : ℝ) (1 / 2)) {s : ℝ}
    (hs : s ∈ Icc (-(ℓ : ℝ)) ℓ) : well s - 1 / 4 ≤ 0 := by
  have hs2 : s ^ 2 ≤ (ℓ : ℝ) ^ 2 := sq_le_sq' hs.1 hs.2
  have hℓ2 : (ℓ : ℝ) ^ 2 ≤ 1 := by
    nlinarith only [ℓ.property.1, ℓ.property.2]
  have hprod := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr (hs2.trans hℓ2))
  unfold well
  nlinarith only [hprod, sq_nonneg s]

/-- A bound for the normalization independent of epsilon. -/
theorem saddleIntegral_le_length (ℓ : Ioo (0 : ℝ) (1 / 2)) (ε : Ioc (0 : ℝ) 1) :
    saddleIntegral ℓ ε ≤ 2 * (ℓ : ℝ) := by
  let f : ℝ → ℝ := fun s => Real.exp ((well s - 1 / 4) / ε)
  have hf : Continuous f := by unfold f well; fun_prop
  have hab : -(ℓ : ℝ) ≤ ℓ := neg_le_self ℓ.property.1.le
  have hnorm : saddleIntegral ℓ ε = ∫ s in -(ℓ : ℝ)..ℓ, f s := by
    rw [saddleIntegral, ← integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le hab]
  rw [hnorm]
  calc
    _ ≤ ∫ s in -(ℓ : ℝ)..ℓ, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hab (hf.intervalIntegrable _ _)
        (intervalIntegrable_const) (fun s hs => Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (well_sub_quarter_nonpos ℓ hs) ε.property.1.le))
    _ = _ := by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring

end EyringKramer.Quartic

end
