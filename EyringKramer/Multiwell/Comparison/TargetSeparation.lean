/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Geometry.Targets

/-! # Separation of the starting ball and absorbing set

This geometry API is used by the low-potential pairing estimate. It extracts the
starting-ball separation argument so other committor comparisons can consume the same export.
-/

public section

open Set

namespace EyringKramer.Multiwell.Geometry

/-- The starting minimum ball is disjoint from the absorbing minimum balls. -/
theorem starting_ball_disjoint_absorbingSet {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) : Disjoint (A.ball P.m) (absorbingSet P) := by
  apply disjoint_left.mpr
  intro x hx hxB
  rw [absorbingSet_eq_closedBallUnion] at hxB
  obtain ⟨m, ⟨a, ha, hma⟩, hxm⟩ := mem_closedBallUnion.mp hxB
  have hne : P.m ≠ m := by
    intro heq
    have hm : P.m.val ∈ a := heq ▸ hma
    obtain ⟨y, _, hu⟩ := G.vertex_cluster P.u.val.val P.u.val.property
    obtain ⟨t, _, haC⟩ := G.vertex_cluster a (P.targets_subset ha)
    have huv : P.u.val.val = a :=
      (hu.trans (connectedComponentIn_eq (hu ▸ P.m_mem))).trans
        (haC.trans (connectedComponentIn_eq (haC ▸ hm))).symm
    exact P.u.property (huv.symm ▸ ha)
  exact disjoint_left.mp (A.disjoint hne) hx hxm

end EyringKramer.Multiwell.Geometry
