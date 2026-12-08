/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.IsCluster
public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls
public import EyringKramer.Frozen.Defs.Multiwell.SaddleBoxDomain
/-!
# `EyringKramer.Multiwell.SaddleNeighborhoods`

Compatible fixed local boxes at every height saddle and a common internal connecting level.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- Compatible fixed local boxes at every height saddle and a common internal connecting level. -/
structure SaddleNeighborhoods {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (h : ℝ) where
  s : ℝ
  above_h : h < s
  below_H : s < L.H
  above_critical : ∀ x, fderiv ℝ U.U x = 0 → U.U x < L.H → U.U x < s
  connected_below : ∀ v, IsCluster L v → IsPathConnected (v ∩ {x | U.U x < s})
  above_balls : ∀ m : ↥A.minima, U.U m.val < L.H →
    Metric.closedBall m.val (A.radius m) ⊆ {x | U.U x < s}
  box : ∀ z : HeightSaddle L, SaddleBox z
  above_level : ∀ z, closure (box z).domain ⊆ {x | s < U.U x}
  disjoint : Pairwise fun z w => Disjoint (closure (box z).domain) (closure (box w).domain)
  avoids_balls : ∀ z, ∀ m : ↥A.minima,
    Disjoint (closure (box z).domain) (Metric.closedBall m.val (A.radius m))

end EyringKramer.Multiwell

end
