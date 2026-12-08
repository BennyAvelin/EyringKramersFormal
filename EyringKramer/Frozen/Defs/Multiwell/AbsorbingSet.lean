/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
/-!
# `EyringKramer.Multiwell.absorbingSet`

The union of the balls about every minimum of each target cluster.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The union of the balls about every minimum of each target cluster. -/
def absorbingSet {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ m : ↥A.minima, ⋃ _ : ∃ v ∈ P.D, m.val ∈ v, Metric.closedBall m.val (A.radius m)

end EyringKramer.Multiwell

end
