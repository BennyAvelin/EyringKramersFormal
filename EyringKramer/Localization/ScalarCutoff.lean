/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects

import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Smooth scalar cutoffs

Rescale the smooth transition so that the zero plateau starts strictly before the upper level.
-/

public section

namespace EyringKramer.Localization

/-- A smooth cutoff with a zero plateau starting strictly below `c`. -/
theorem exists_scalar_cutoff (b c : ℝ) (hbc : b < c) :
    ∃ θ : ℝ → ℝ, IsScalarCutoff b c θ := by
  obtain ⟨a, hba, hac⟩ := exists_between hbc
  have hab : 0 < a - b := sub_pos.mpr hba
  refine ⟨fun t => Real.smoothTransition ((a - t) / (a - b)), ?_, ?_, ?_, a, hac, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const (a - b))
  · intro t
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro t htb
    apply Real.smoothTransition.one_of_one_le
    apply (le_div_iff₀ hab).mpr
    linarith only [htb]
  · intro t hat
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hat) hab.le

end EyringKramer.Localization
