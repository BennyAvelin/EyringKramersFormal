/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassLeading
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassCoeff
/-!
# `EyringKramer.Multiwell.clusterMassFirst`

The first relative coefficient of a cluster mass, zero for clusters with no leading load.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The first relative coefficient of a cluster mass, zero for clusters with no leading load. -/
def clusterMassFirst {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (h : ℝ) {v : Set (EuclideanSpace ℝ (Fin d))} (hv : IsCluster L v)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef) : ℝ :=
  if 0 < clusterMassLeading A h hv then
    clusterMassCoeff A h hv Q 1 / clusterMassLeading A h hv
  else 0

end EyringKramer.Multiwell

end
