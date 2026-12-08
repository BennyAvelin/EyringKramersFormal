/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.Multiwell.IsNetworkMeanHittingTime

import EyringKramer.Provider.Multiwell.NetworkMeanHittingTimeExistsUnique
/-!
# `EyringKramer.Multiwell.networkMeanHittingTime_existsUnique`

Existence and uniqueness of the analytic time with a finite nonempty union of disjoint
minimum balls as target.
-/
set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- Existence and uniqueness of the analytic time with a finite nonempty union of disjoint
minimum balls as target. -/
theorem networkMeanHittingTime_existsUnique {d : ℕ} (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d)))
    (hB : IsMinimumBallTarget U B)
    (ε : Ioc (0 : ℝ) 1) :
    ∃! T, IsNetworkMeanHittingTime U hB ε T :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.networkMeanHittingTime_existsUnique U B hB ε
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer.Multiwell

end
-- FROZEN_ANCHOR_SUFFIX_END
