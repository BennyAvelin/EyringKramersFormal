/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import EyringKramer.Frozen.Defs.WellA
public import EyringKramer.Frozen.Defs.WellB

import EyringKramer.Provider.TwoWells
/-!
# `EyringKramer.two_wells`

The sublevel set below the saddle height consists of two disjoint wells, and the saddle height
is the minimax height of paths between the minima.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- `{U < H}` has exactly the two connected components `Ω_a ∋ mA` and `Ω_b ∋ mB`, and `H = U z`
is their communication height (the infimum over continuous paths from `mA` to `mB` of the
maximum of `U`). -/
theorem two_wells {d : ℕ} (V : EKPotential d) :
    {x | V.U x < V.U V.z} = wellA V ∪ wellB V ∧ Disjoint (wellA V) (wellB V) ∧
      V.U V.z = ⨅ γ : Path V.mA V.mB, ⨆ t, V.U (γ t) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.two_wells V
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
