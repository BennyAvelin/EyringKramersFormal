/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Coefficients.TimeCoefficients

/-!
# The first two mean-time coefficients

The quotient recurrence gives the first two mean-time coefficients from the mass and
capacity coefficients.
-/

public section

namespace EyringKramer.Provider

/-- For any coefficient sequences `a` and `b`, the first two terms of `timeCoeff a b`
are `a 1 - b 1` and `a 2 - b 2 + b 1 ^ 2 - a 1 * b 1`. -/
theorem timeCoeff_explicit (a b : ℕ → ℝ) :
    timeCoeff a b 1 = a 1 - b 1 ∧
      timeCoeff a b 2 = a 2 - b 2 + b 1 ^ 2 - a 1 * b 1 := by
  exact timeCoeff_one_two a b

end EyringKramer.Provider

end
