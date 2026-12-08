/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.ReferenceObjects
import EyringKramer.Multiwell.Geometry.ConnectingLevels

/-! # Depth and climb bounds for cluster minima

These bounds are shared by reference selection and the choice of pairing parameters.
-/

public section

open Set

namespace EyringKramer.Multiwell.Comparison

/-- Every minimum in a non-target cluster lies at least at the starting depth. -/
theorem cluster_minimum_depth_of_nontarget {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) (v : ↥G.V) (hv : v.val ∉ P.D)
    (m : ClusterMinimum A v.val) : P.h ≤ U.U m.val.val := by
  apply P.nontarget_depth m.val
  intro w hw hmw
  obtain ⟨x, _, hvC⟩ := G.vertex_cluster v.val v.property
  obtain ⟨y, _, hwC⟩ := G.vertex_cluster w (P.targets_subset hw)
  have hmv : m.val.val ∈ connectedComponentIn {z | U.U z < L.H} x := by
    rw [← hvC]
    exact m.property
  have hmw' : m.val.val ∈ connectedComponentIn {z | U.U z < L.H} y := by
    rw [← hwC]
    exact hmw
  have hvw : v.val = w :=
    (hvC.trans (connectedComponentIn_eq hmv)).trans
      (hwC.trans (connectedComponentIn_eq hmw')).symm
  exact hv (hvw.symm ▸ hw)

/-- The internal connecting level bounds climbs above any common lower minimum height. -/
theorem reference_climb_le_sub_of_minimum_heights {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L} {h b : ℝ}
    (N : SaddleNeighborhoods A h) (v : ↥G.V) (r : ClusterMinimum A v.val)
    (hmin : ∀ m : ClusterMinimum A v.val, b ≤ U.U m.val.val) :
    referenceClimb v r ≤ N.s - b := by
  have hpath (m : ClusterMinimum A v.val) : referencePathHeight v m r ≤ N.s := by
    obtain ⟨γ, hγ⟩ := (Geometry.connecting_level_of_neighborhoods N v.val
      (G.vertex_cluster v.val v.property)).2 m.val m.property r.val r.property
    let height (p : Path m.val.val r.val.val) := sSup (U.U '' range p)
    let paths : Set (Path m.val.val r.val.val) := {p | MapsTo p univ v.val}
    have hbelow : BddBelow (height '' paths) := by
      refine ⟨U.U m.val.val, ?_⟩
      rintro _ ⟨p, _, rfl⟩
      exact le_csSup ((isCompact_range p.continuous).image U.smooth.continuous).bddAbove
        (mem_image_of_mem U.U p.source_mem_range)
    have hγmem : γ ∈ paths :=
      mapsTo_univ_iff_range_subset.mpr (hγ.trans inter_subset_left)
    calc
      referencePathHeight v m r ≤ height γ :=
        csInf_le hbelow (mem_image_of_mem height hγmem)
      _ ≤ N.s := by
        refine csSup_le ⟨_, mem_image_of_mem U.U γ.source_mem_range⟩ ?_
        rintro _ ⟨x, hx, rfl⟩
        exact (hγ hx).2.le
  unfold referenceClimb
  refine csSup_le ⟨_, mem_range_self r⟩ ?_
  rintro _ ⟨m, rfl⟩
  exact sub_le_sub (hpath m) (hmin m)

end EyringKramer.Multiwell.Comparison

end
