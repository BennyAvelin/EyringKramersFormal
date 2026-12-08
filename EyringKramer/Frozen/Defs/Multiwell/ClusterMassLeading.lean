/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.MinimumMassLeading
public import EyringKramer.Frozen.Defs.Multiwell.IsCluster
/-!
# `EyringKramer.Multiwell.clusterMassLeading`

The sum of leading factors over precisely the minima of height h in the cluster.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The sum of leading factors over precisely the minima of height h in the cluster. -/
def clusterMassLeading {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (h : ℝ) {v : Set (EuclideanSpace ℝ (Fin d))} (_hv : IsCluster L v) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : ↥A.minima => m.val ∈ v ∧ U.U m.val = h),
    minimumMassLeading A m

end EyringKramer.Multiwell

end
