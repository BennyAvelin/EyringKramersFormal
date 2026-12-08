/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.SaddleQuadratics
import EyringKramer.Passage.Profile

/-! # Smooth increasing traces at a saddle -/

public noncomputable section

open Set

namespace EyringKramer.Multiwell.Geometry

/-- A smooth increasing step fixed at the geometric scale, independently of noise. -/
theorem exists_saddle_trace_profile {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) (r : ℝ) (hr : 0 < r) :
    ∃ p : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) p ∧ Monotone p ∧
      (∀ s, p s ∈ Icc (0 : ℝ) 1) ∧
      ∀ s, r / 256 ≤ z.lam * s ^ 2 / 2 → p s = if 0 < s then 1 else 0 := by
  by_cases hlam : 0 < z.lam
  · let j := Real.sqrt (r / (128 * z.lam))
    have hden : 0 < 128 * z.lam := mul_pos (by norm_num) hlam
    have hj : 0 < j := Real.sqrt_pos.2 (div_pos hr hden)
    obtain ⟨p, hp⟩ := EyringKramer.exists_isNeckProfile hj
    refine ⟨fun s => 1 - p s, contDiff_const.sub hp.1, ?_, ?_, ?_⟩
    · intro s t hst
      exact sub_le_sub_left (hp.2.1 hst) 1
    · intro s
      exact ⟨sub_nonneg.mpr (hp.2.2.1 s).2, sub_le_self _ (hp.2.2.1 s).1⟩
    · intro s hs
      change 1 - p s = if 0 < s then 1 else 0
      have hsq : r / (128 * z.lam) ≤ s ^ 2 := by
        apply (div_le_iff₀ hden).2
        nlinarith only [hs]
      by_cases hpos : 0 < s
      · have hjs : j ≤ s := (Real.sqrt_le_iff).2 ⟨hpos.le, hsq⟩
        rw [hp.2.2.2.2.1 s hjs, sub_zero, ite_eq_left hpos]
      · have hsj : s ≤ -j := by
          have hjs : j ≤ -s := (Real.sqrt_le_iff).2
            ⟨neg_nonneg.mpr (le_of_not_gt hpos), by simpa only [neg_sq] using hsq⟩
          linarith only [hjs]
        rw [hp.2.2.2.1 s hsj, sub_self, ite_eq_right hpos]
  · refine ⟨fun _ => 0, contDiff_const, monotone_const, ?_, ?_⟩
    · intro s
      exact ⟨le_rfl, zero_le_one⟩
    · intro s hs
      have hnonpos : z.lam * s ^ 2 / 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hlam) (sq_nonneg s))
          (by norm_num)
      linarith only [hs, hnonpos, hr]

end EyringKramer.Multiwell.Geometry

end
