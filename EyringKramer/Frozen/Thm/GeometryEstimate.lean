/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import EyringKramer.Frozen.Defs.WeightedDist
public import EyringKramer.Frozen.Defs.MinCut
public import EyringKramer.Frozen.Defs.SaddleI
public import EyringKramer.Frozen.Defs.SaddleZ

import EyringKramer.Provider.GeometryEstimate
/-!
# `EyringKramer.geometry_estimate`

Relative errors of order `ε` for the Gaussian approximations to weighted distance and separating
area.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- **Gaussian geometric estimates.** `d_ε(A,B) = e^{H/ε} I_ε [1 + O(ε)]` and
`V_ε(A,B) = e^{-H/ε} Z_ε [1 + O(ε)]`, `H = U z`. -/
theorem geometry_estimate {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |(weightedDist Tm ε).toReal / (Real.exp (V.U V.z / ε) * saddleI V ε) - 1| ≤ C * ε ∧
      |(minCut Tm ε).toReal / (Real.exp (-V.U V.z / ε) * saddleZ V ε) - 1| ≤ C * ε :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.geometry_estimate V Tm
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
