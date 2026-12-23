/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ChildMass
public import EyringKramer.Multiwell.Foundations.BallUnions
public import EyringKramer.Multiwell.Hierarchy.Foundations.Carriers

/-! # Pinned balls and exact masses of the original minimum balls -/

@[expose] public noncomputable section

open MeasureTheory

namespace EyringKramer.Multiwell.Hierarchy

variable {d : ℕ} {U : MorsePotential d}

/-- The closed minimum-ball union carrying the continuum zero data. -/
def pinnedBalls (A : MinimumBallFamily U) (D : Pins U) : Set (Spectral.Point d) :=
  EyringKramer.Multiwell.closedBallUnion Subtype.val A.radius (↑D : Set (Minimum U))

/-- The unnormalized Gibbs mass of one original minimum ball. -/
def minimumBallMass (A : MinimumBallFamily U) (m : Minimum U) (ε : Spectral.Noise) : ℝ :=
  ∫ x in Metric.closedBall m.val (A.radius m), Real.exp (-U.U x / ε)

/-- The pinned set is the union of the closed minimum balls indexed by the pin set. -/
theorem pinnedBalls_eq_iUnion (A : MinimumBallFamily U) (D : Pins U) :
    pinnedBalls A D = ⋃ m ∈ D, Metric.closedBall m.val (A.radius m) := rfl

/-- A point is pinned exactly when it lies in one of the selected closed balls. -/
theorem mem_pinnedBalls {A : MinimumBallFamily U} {D : Pins U} {x : Spectral.Point d} :
    x ∈ pinnedBalls A D ↔ ∃ m ∈ D, x ∈ Metric.closedBall m.val (A.radius m) :=
  EyringKramer.Multiwell.mem_closedBallUnion

/-- The exact mass is the integral of the unnormalized Gibbs density over the ball. -/
theorem minimumBallMass_eq_integral (A : MinimumBallFamily U) (m : Minimum U)
    (ε : Spectral.Noise) :
    minimumBallMass A m ε =
      ∫ x in Metric.closedBall m.val (A.radius m), Real.exp (-U.U x / ε) := rfl

/-- A child mass is the sum of the Gibbs masses of the minimum balls at its leaves. -/
theorem childMass_eq_sum (A : MinimumBallFamily U) (P : Merger U) (v : Child P)
    (ε : Spectral.Noise) :
    childMass A P v ε = ∑ m ∈ childMinima P v, minimumBallMass A m ε := by
  classical
  rw [childMinima, Finset.sum_filter]
  rfl

end EyringKramer.Multiwell.Hierarchy

end
