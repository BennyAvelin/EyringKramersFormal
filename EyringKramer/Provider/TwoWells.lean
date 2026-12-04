/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.WellA
public import EyringKramer.Frozen.Defs.WellB
import EyringKramer.Passage.Wells

/-!
# The wells below the saddle

The two components of the strict saddle sublevel determine the communication height
between the minima.
-/

public section

namespace EyringKramer.Provider

/-- The strict saddle sublevel is the disjoint union of `wellA V` and `wellB V`. The saddle
height is the infimum, over paths joining the minima, of the supremum of `U` along each path. -/
theorem two_wells {d : ℕ} (V : EKPotential d) :
    {x | V.U x < V.U V.z} = wellA V ∪ wellB V ∧ Disjoint (wellA V) (wellB V) ∧
      V.U V.z = ⨅ γ : Path V.mA V.mB, ⨆ t, V.U (γ t) := by
  exact saddle_sublevel_two_wells V

end EyringKramer.Provider

end
