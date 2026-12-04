/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Geometry.GeometricCapacity

/-!
# The geometric capacity estimate

The capacity, weighted distance and minimum-cut bounds give a relative approximation
to capacity in terms of the two geometric quantities.
-/

public section

open Set
open scoped ENNReal

namespace EyringKramer.Provider

/-- For any terminal pair, the ratio of capacity to
`ε * exp (U(z) / ε) * minCut(Tm, ε) / weightedDist(Tm, ε)` differs from one by `O(ε)`. -/
theorem geometric_capacity {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |(capacity Tm ε).toReal /
          (ε * Real.exp (V.U V.z / ε) * (minCut Tm ε).toReal /
            (weightedDist Tm ε).toReal) - 1| ≤ C * ε :=
  capacity_geometric_relative_error V Tm

end EyringKramer.Provider

end
