/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Foundations.BallUnions
public import EyringKramer.Frozen.Defs.Multiwell.IsMinimumBallTarget
import EyringKramer.Multiwell.Geometry.Sublevels

/-!
# Minimum-ball certificate for the absorbing set
-/

public section

open Set

namespace EyringKramer.Multiwell.Geometry

/-- The absorbing set is a nonempty finite union of the supplied disjoint minimum balls. -/
theorem absorbingSet_isMinimumBallTarget {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) : IsMinimumBallTarget U (absorbingSet P) := by
  classical
  let M := A.minima.filter fun m => ∃ v ∈ P.D, m ∈ v
  let inclusion : ↥M → ↥A.minima := fun m => ⟨m.val, (Finset.mem_filter.mp m.property).1⟩
  let r : ↥M → ℝ := fun m => A.radius (inclusion m)
  have hnonempty : M.Nonempty := by
    obtain ⟨v, hv⟩ := P.targets_nonempty
    obtain ⟨x, hx, hvC⟩ := G.vertex_cluster v (P.targets_subset hv)
    obtain ⟨m, hm, hmin, _⟩ :=
      (sublevel_component_geometry U.U U.smooth (isCompact_sublevel U) L.H x hx).2.2.1
    exact ⟨m, Finset.mem_filter.mpr
      ⟨(A.mem_minima m).mpr hmin, v, hv, hvC.symm ▸ hm⟩⟩
  refine ⟨M, r, hnonempty, ?_, ?_, ?_⟩
  · intro m
    exact ⟨(A.mem_minima m.val).mp (inclusion m).property, A.radius_pos (inclusion m)⟩
  · intro m n hmn
    apply A.disjoint (show inclusion m ≠ inclusion n from ?_)
    intro h
    exact hmn (Subtype.ext (congrArg (fun a : ↥A.minima => a.val) h))
  · rw [absorbingSet_eq_closedBallUnion]
    ext x
    rw [mem_closedBallUnion, mem_iUnion]
    constructor
    · rintro ⟨m, hm, hx⟩
      let n : ↥M := ⟨m.val, Finset.mem_filter.mpr ⟨m.property, hm⟩⟩
      refine ⟨n, ?_⟩
      have hnm : inclusion n = m := Subtype.ext rfl
      change x ∈ Metric.closedBall m.val (A.radius (inclusion n))
      rw [hnm]
      exact hx
    · rintro ⟨m, hx⟩
      exact ⟨inclusion m, (Finset.mem_filter.mp m.property).2, hx⟩

end EyringKramer.Multiwell.Geometry

end
