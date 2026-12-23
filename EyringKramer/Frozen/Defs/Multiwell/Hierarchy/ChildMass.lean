/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerChildren
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MinimumBallFamily

/-! # `EyringKramer.Multiwell.Hierarchy.childMass` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The sum of the unnormalised Gibbs masses of the child's minimum balls. -/
def childMass {d : ℕ} {U : MorsePotential d} (A : MinimumBallFamily U)
    (P : Merger U) (v : ↥P.children) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  ∑ m : ↥(minima U), if m.val ∈ v.val then
    ∫ x in Metric.closedBall m.val (A.radius m), Real.exp (-U.U x / ε)
  else 0

end EyringKramer.Multiwell.Hierarchy

end
