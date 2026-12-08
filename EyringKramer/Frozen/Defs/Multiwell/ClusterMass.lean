/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls
public import EyringKramer.Frozen.Defs.Multiwell.IsCluster
/-!
# `EyringKramer.Multiwell.clusterMass`

The exact unnormalized Gibbs mass of the union of minimum balls of a cluster.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The exact unnormalized Gibbs mass of the union of minimum balls of a cluster. -/
def clusterMass {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) {v : Set (EuclideanSpace ℝ (Fin d))} (_hv : IsCluster L v)
    (ε : Ioc (0 : ℝ) 1) : ℝ :=
  ∫ x in ⋃ m : ↥A.minima, ⋃ _ : m.val ∈ v, Metric.closedBall m.val (A.radius m),
    Real.exp (-U.U x / ε)

end EyringKramer.Multiwell

end
