/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Coefficients.WeightPolynomials

/-!
# The first weight polynomials

The exponential weight expansion expresses the first weight polynomials in terms of
the cubic and higher potential jets.
-/

public noncomputable section

open MvPolynomial

namespace EyringKramer.Provider

/-- The first five weight polynomials have constant term `weightPoly P 0 = 1`, with
orders one through four given by the exponential expansion in the jets `P 3` to `P 6`. -/
theorem weightPoly_explicit {d : ℕ} (P : ℕ → MvPolynomial (Fin d) ℝ) :
    weightPoly P 0 = 1 ∧ weightPoly P 1 = -P 3 ∧
    weightPoly P 2 = C (1 / 2) * P 3 ^ 2 - P 4 ∧
    weightPoly P 3 = -P 5 + P 3 * P 4 - C (1 / 6) * P 3 ^ 3 ∧
    weightPoly P 4 = -P 6 + P 3 * P 5 + C (1 / 2) * P 4 ^ 2 - C (1 / 2) * P 3 ^ 2 * P 4 +
      C (1 / 24) * P 3 ^ 4 := by
  exact weightPoly_first_five P

end EyringKramer.Provider

end
