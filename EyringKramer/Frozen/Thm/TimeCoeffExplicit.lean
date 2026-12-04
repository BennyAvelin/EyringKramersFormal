/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import EyringKramer.Frozen.Defs.TimeCoeff

import EyringKramer.Provider.TimeCoeffExplicit
/-!
# `EyringKramer.timeCoeff_explicit`

The first two mean-time coefficients in terms of the mass and capacity coefficients.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The first two mean-time coefficients: `c_1 = a_1 - b_1` and
`c_2 = a_2 - b_2 + b_1² - a_1 b_1`. -/
theorem timeCoeff_explicit (a b : ℕ → ℝ) :
    timeCoeff a b 1 = a 1 - b 1 ∧
      timeCoeff a b 2 = a 2 - b 2 + b 1 ^ 2 - a 1 * b 1 :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.timeCoeff_explicit a b
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
