/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.IsNetworkMeanHittingTime

import EyringKramer.Multiwell.Analytic.AnalyticTime

/-!
# Provider for `EyringKramer.Multiwell.networkMeanHittingTime_existsUnique`

The theorem `EyringKramer.Provider.Multiwell.networkMeanHittingTime_existsUnique` proves the
statement of `EyringKramer/Frozen/Thm/Multiwell/NetworkMeanHittingTimeExistsUnique.lean` exactly.
-/

public section

open Set

namespace EyringKramer.Provider.Multiwell

/-- The unique least nonnegative classical solution of the exterior Poisson problem. -/
theorem networkMeanHittingTime_existsUnique {d : ℕ}
    (U : EyringKramer.Multiwell.MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d)))
    (hB : EyringKramer.Multiwell.IsMinimumBallTarget U B)
    (ε : Ioc (0 : ℝ) 1) :
    ∃! T, EyringKramer.Multiwell.IsNetworkMeanHittingTime U hB ε T :=
  EyringKramer.Multiwell.Analytic.network_mean_hitting_time_existsUnique U B hB ε

end EyringKramer.Provider.Multiwell

end
