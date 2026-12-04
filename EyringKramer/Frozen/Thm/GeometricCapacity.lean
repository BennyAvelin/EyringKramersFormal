/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import EyringKramer.Frozen.Defs.Capacity
public import EyringKramer.Frozen.Defs.WeightedDist
public import EyringKramer.Frozen.Defs.MinCut

import EyringKramer.Provider.GeometricCapacity
/-!
# `EyringKramer.geometric_capacity`

The capacity expressed through weighted separating area and weighted distance, with relative
error of order `ε`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- **The geometric capacity formula:** `cap_ε(A,B) = ε e^{H/ε} V_ε(A,B) / d_ε(A,B) [1 + O(ε)]`,
`H = U z`. -/
theorem geometric_capacity {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |(capacity Tm ε).toReal /
          (ε * Real.exp (V.U V.z / ε) * (minCut Tm ε).toReal / (weightedDist Tm ε).toReal) - 1| ≤
        C * ε :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.geometric_capacity V Tm
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
