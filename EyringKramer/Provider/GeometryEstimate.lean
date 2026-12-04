/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Geometry.Asymptotics

/-!
# Weighted distance and minimum-cut estimates

The longitudinal and transverse saddle Gaussian integrals give the leading terms for
weighted distance and minimum cut, respectively.
-/

public section

open Set

namespace EyringKramer.Provider

/-- For any terminal pair, weighted distance and minimum cut satisfy a common `O(ε)`
relative error bound against `exp (U(z) / ε) * saddleI V ε` and
`exp (-U(z) / ε) * saddleZ V ε`, respectively. -/
theorem geometry_estimate {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |(weightedDist Tm ε).toReal / (Real.exp (V.U V.z / ε) * saddleI V ε) - 1| ≤ C * ε ∧
      |(minCut Tm ε).toReal / (Real.exp (-V.U V.z / ε) * saddleZ V ε) - 1| ≤ C * ε :=
  distance_and_area_asymptotics V Tm

end EyringKramer.Provider

end
