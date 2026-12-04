/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

/-! # Weighted Young inequality

The scalar estimate follows from Mathlib's square-completion inequality applied to absolute values.
-/

public section

namespace EyringKramer

/-- For real `a` and `b` and positive weight `α`, weighted Young's inequality gives
`2 * |a * b| ≤ α * a ^ 2 + α⁻¹ * b ^ 2`. -/
theorem two_abs_mul_le_weighted_sq (a b α : ℝ) (hα : 0 < α) :
    2 * |a * b| ≤ α * a ^ 2 + α⁻¹ * b ^ 2 := by
  simpa only [abs_mul, mul_assoc, sq_abs] using
    (two_mul_le_add_mul_sq (a := |a|) (b := |b|) hα)

end EyringKramer

end
