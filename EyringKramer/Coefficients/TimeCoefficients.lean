/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.TimeCoeff

/-!
# The first two mean-time coefficients

The quotient recurrence gives the first two corrections for arbitrary real coefficient
sequences `a` and `b`: `a₁ - b₁` and `a₂ - b₂ + b₁² - a₁ b₁`.
-/

public section

namespace EyringKramer

/-- The first two mean-time corrections obtained from the quotient recurrence. -/
theorem timeCoeff_one_two (a b : ℕ → ℝ) :
    timeCoeff a b 1 = a 1 - b 1 ∧
      timeCoeff a b 2 = a 2 - b 2 + b 1 ^ 2 - a 1 * b 1 := by
  have h₁ : timeCoeff a b 1 = a 1 - b 1 := by
    rw [timeCoeff, Fin.sum_univ_one]
    change a 1 - b 1 * timeCoeff a b 0 = a 1 - b 1
    rw [timeCoeff, mul_one]
  refine ⟨h₁, ?_⟩
  rw [timeCoeff, Fin.sum_univ_two]
  change a 2 - (b 1 * timeCoeff a b 1 + b 2 * timeCoeff a b 0) = _
  rw [h₁, timeCoeff]
  ring

end EyringKramer

end
