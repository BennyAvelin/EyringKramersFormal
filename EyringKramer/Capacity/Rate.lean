/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.WeightedSobolev
public import EyringKramer.Frozen.Defs.SaddleK
import EyringKramer.Capacity.LowerBound
import EyringKramer.Capacity.Normalization
import EyringKramer.Capacity.TransverseCutoff
import EyringKramer.Capacity.UpperBound
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.Passage.Profile
import EyringKramer.Passage.SaddlePassage

/-! # First-order relative error for capacity

The upper and lower saddle bounds give a relative error of order `ε` for `capacity Tm ε`
compared with `saddleK V ε`.
-/

public section

open Set
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer

/--
For sufficiently small positive noise, the ratio `(capacity Tm ε).toReal / saddleK V ε` differs
from one by at most `C * ε`, with constants depending on the potential and terminal pair.
-/
theorem capacity_relative_error {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |(capacity Tm ε).toReal / saddleK V ε - 1| ≤ C * ε := by
  obtain ⟨rU, hrU, hupper⟩ := capacity_trial_upper Tm
  obtain ⟨rP, hrP, hpassage⟩ := exists_saddle_passage Tm
  let ρ := min rU rP
  have hρ : 0 < ρ := lt_min hrU hrP
  obtain ⟨hr, _, ⟨ς, hς, _, hseparator⟩, _⟩ :=
    hpassage ρ ⟨hρ, min_le_right _ _⟩
  let r : {r : ℝ // IsNeckScale V r} := ⟨ρ, hr⟩
  have hLam : 0 < saddleLam V := (saddleAxis_spec V).1
  have hj : 0 < neckj V r := Real.sqrt_pos.mpr
    (div_pos hρ (mul_pos (by norm_num) hLam))
  obtain ⟨p, hp⟩ := exists_isNeckProfile hj
  obtain ⟨Z⟩ := hseparator p hp
  obtain ⟨χ, hχ⟩ := (exists_transverse_cutoff V r).1
  obtain ⟨CU, εU, hεU, hU⟩ := hupper r (min_le_left _ _) ς hς p hp Z χ hχ
  obtain ⟨CL, εL, hεL, hL⟩ := capacity_first_order_lower Tm
  let C := |CU| + |CL|
  have hC : 0 ≤ C := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hCU : CU ≤ C :=
    (le_abs_self CU).trans (le_add_of_nonneg_right (abs_nonneg CL))
  have hCL : CL ≤ C :=
    (le_abs_self CL).trans (le_add_of_nonneg_left (abs_nonneg CU))
  refine ⟨C, min εU εL, lt_min hεU hεL, fun ε hεsmall => ?_⟩
  have hε := ε.property.1
  have hK : 0 < saddleK V ε := by
    rw [saddle_capacity_normalization Tm ε]
    have hdet := abs_pos.mpr V.isEKPotential.det_z_ne_zero
    positivity
  have hupperε := hU ε (hεsmall.trans (min_le_left _ _))
  have hcap : capacity Tm ε ≤ ENNReal.ofReal (saddleK V ε * (1 + C * ε)) := by
    refine (hupperε.1.trans hupperε.2).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCU hε.le)) hK.le
  have hfinite : capacity Tm ε ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcap
  have hupperReal : (capacity Tm ε).toReal ≤ saddleK V ε * (1 + C * ε) :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK.le
      (add_nonneg zero_le_one (mul_nonneg hC hε.le))) hcap
  have hlowerReal : saddleK V ε * (1 - CL * ε) ≤ (capacity Tm ε).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfinite).mp
      (hL ε (hεsmall.trans (min_le_right _ _)))
  have hupperRatio : (capacity Tm ε).toReal / saddleK V ε ≤ 1 + C * ε :=
    (div_le_iff₀ hK).mpr (by simpa only [mul_comm] using hupperReal)
  have hlowerRatio : 1 - CL * ε ≤ (capacity Tm ε).toReal / saddleK V ε :=
    (le_div_iff₀ hK).mpr (by simpa only [mul_comm] using hlowerReal)
  have herror := mul_le_mul_of_nonneg_right hCL hε.le
  exact abs_le.mpr ⟨by linarith only [hlowerRatio, herror],
    by linarith only [hupperRatio]⟩

end EyringKramer

end
