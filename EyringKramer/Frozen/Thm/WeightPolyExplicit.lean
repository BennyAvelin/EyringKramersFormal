/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import EyringKramer.Frozen.Defs.WeightPoly

import EyringKramer.Provider.WeightPolyExplicit
/-!
# `EyringKramer.weightPoly_explicit`

The weight polynomials of indices zero through four in terms of the polynomial sequence.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- Explicit weight polynomials `weightPoly P m` for `0 ≤ m ≤ 4`, beginning with `w_0 = 1`,
`w_1 = -P_3` and `w_2 = P_3²/2 - P_4`. -/
theorem weightPoly_explicit {d : ℕ} (P : ℕ → MvPolynomial (Fin d) ℝ) :
    weightPoly P 0 = 1 ∧ weightPoly P 1 = -P 3 ∧
    weightPoly P 2 = C (1 / 2) * P 3 ^ 2 - P 4 ∧
    weightPoly P 3 = -P 5 + P 3 * P 4 - C (1 / 6) * P 3 ^ 3 ∧
    weightPoly P 4 = -P 6 + P 3 * P 5 + C (1 / 2) * P 4 ^ 2 - C (1 / 2) * P 3 ^ 2 * P 4 +
      C (1 / 24) * P 3 ^ 4 :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.weightPoly_explicit P
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
