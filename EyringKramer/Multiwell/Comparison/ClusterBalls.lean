/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Foundations.BallUnions

/-! # Membership in a cluster's minimum-ball union -/

public section

open Set

namespace EyringKramer.Multiwell.Comparison

/-- A below-height minimum ball meeting a cluster belongs to that cluster's ball union.
Extracted from the target-domain disjointness argument for reuse by the Poisson extension. -/
theorem mem_clusterBalls_of_mem_ball_of_lt_height {d : ℕ}
    {U : MorsePotential d} {L : CommonHeight U} {A : MinimumBalls L}
    {v : Set (EuclideanSpace ℝ (Fin d))} (hv : IsCluster L v)
    {m : ↥A.minima} (hmH : U.U m.val < L.H) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ v) (hxm : x ∈ A.ball m) : x ∈ A.clusterBalls v := by
  have hxc := A.below m hmH hxm
  obtain ⟨a, _, hva⟩ := hv
  have hxa : x ∈ connectedComponentIn {y | U.U y < L.H} a := hva ▸ hx
  have hmv : m.val ∈ v := by
    rw [hva, connectedComponentIn_eq hxa, ← connectedComponentIn_eq hxc]
    exact mem_connectedComponentIn hmH
  exact A.mem_clusterBalls.mpr ⟨m, hmv, hxm⟩

end EyringKramer.Multiwell.Comparison

end
