/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls
/-!
# `EyringKramer.Multiwell.minimumMassLeading`

The leading Gibbs mass factor at a minimum, with its exponential and ε scale removed.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The leading Gibbs mass factor at a minimum, with its exponential and ε scale removed. -/
def minimumMassLeading {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (m : ↥A.minima) : ℝ :=
  (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (hessianMatrix U.U U.smooth m.val).det

end EyringKramer.Multiwell

end
