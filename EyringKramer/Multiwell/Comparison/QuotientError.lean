/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Relative error for a product divided by a third factor

Extracted from `Time/CapacityQuotient.lean` (Apache-2.0). This module has only scalar
arithmetic dependencies and serves both the two-well and multiwell comparisons.
-/

public section

namespace EyringKramer

/-- Three relative errors bounded by at most one half yield an eightfold bound for
the product of two factors divided by the third. -/
theorem product_quotient_error {f b a δ : ℝ} (hδ : δ ≤ 1 / 2)
    (hf : |f - 1| ≤ δ) (hb : |b - 1| ≤ δ) (ha : |a - 1| ≤ δ) :
    |f * b / a - 1| ≤ 8 * δ := by
  have haLower : (1 / 2 : ℝ) ≤ a := by
    linarith only [(abs_le.mp ha).1, hδ]
  have haPos : 0 < a := lt_of_lt_of_le (by norm_num) haLower
  have hbBound : |b| ≤ 2 := abs_le.mpr (by
    constructor <;> linarith only [(abs_le.mp hb).1, (abs_le.mp hb).2, hδ])
  calc
    |f * b / a - 1| = |f * b - a| / a := by
      rw [div_sub_one haPos.ne', abs_div, abs_of_pos haPos]
    _ ≤ (|f - 1| * |b| + (|b - 1| + |a - 1|)) / a := by
      apply div_le_div_of_nonneg_right _ haPos.le
      calc
        |f * b - a| = |(f - 1) * b + ((b - 1) - (a - 1))| := by
          congr 1
          ring
        _ ≤ |(f - 1) * b| + |(b - 1) - (a - 1)| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul]
          exact add_le_add le_rfl (abs_sub (b - 1) (a - 1))
    _ ≤ (δ * 2 + (δ + δ)) / a := by
      apply div_le_div_of_nonneg_right _ haPos.le
      exact add_le_add (mul_le_mul hf hbBound (abs_nonneg _)
        ((abs_nonneg _).trans hf)) (add_le_add hb ha)
    _ ≤ (δ * 2 + (δ + δ)) / (1 / 2) :=
      div_le_div_of_nonneg_left (by linarith only [(abs_nonneg _).trans hf])
        (by norm_num) haLower
    _ = 8 * δ := by ring

end EyringKramer
