/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import EyringKramer.Frozen.Defs.IsMeanHittingTime

import EyringKramer.Provider.MeanHittingTimeExistsUnique
/-!
# `EyringKramer.meanHittingTime_existsUnique`

Existence and uniqueness of the analytic mean hitting time as a least nonnegative solution of
the exterior Poisson problem.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- Well-definedness of the analytic mean hitting time: for `0 < ε ≤ 1` there is exactly one
minimal nonnegative solution of `-L_ε T = 1` outside `B` with zero boundary data. -/
theorem meanHittingTime_existsUnique {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) : ∃! T, IsMeanHittingTime Tm ε T :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.meanHittingTime_existsUnique V Tm ε
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
