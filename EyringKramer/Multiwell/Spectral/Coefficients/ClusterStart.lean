/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DepthCondition
public import EyringKramer.Multiwell.Comparison.ReferenceObjects
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
import EyringKramer.Multiwell.Geometry.Neighborhoods
import EyringKramer.Multiwell.Spectral.Geometry.FastBarrier

/-! # A cluster start from a slow vertex

When a slow vertex exists, its prescribed lowest reference minimum and the global depth
condition supply the start record used by the cluster-mass expansion.
-/

public section

namespace EyringKramer.Multiwell.Spectral

/-- Choose a slow cluster and retain its prescribed lowest reference minimum. -/
theorem exists_clusterStart_of_slowVertices_nonempty
    {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (h : ℝ) (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (hslow : (slowVertices G A D h).Nonempty)
    (ref : ∀ v : ↥G.V, EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val)
    (hlowest : ∀ v (m : EyringKramer.Multiwell.Comparison.ClusterMinimum A v.val),
      U.U (ref v).val.val ≤ U.U m.val.val) :
    ∃ P : ClusterStart G A, ∃ u : SlowVertex G A D h,
      P.h = h ∧ P.D = D ∧ P.u.val.val = u.val.val.val ∧ P.m = (ref u.val.val).val := by
  obtain ⟨v, hv⟩ := hslow
  let u : SlowVertex G A D h := ⟨v, hv⟩
  obtain ⟨N⟩ := Geometry.exists_saddle_neighborhoods A h hh
  have hheight : U.U (ref u.val.val).val.val = h :=
    (slow_reference_height_and_climb G A D hD hne h N ref hlowest hdepth u).1
  let P : ClusterStart G A := {
    h := h
    h_lt_H := hh
    D := D
    targets_subset := hD
    targets_nonempty := hne
    u := u.val
    m := (ref u.val.val).val
    m_mem := (ref u.val.val).property
    m_height := hheight
    nontarget_depth := fun a ha => (hdepth a ha).1
    depth_in_component := fun a ha heq => by
      obtain ⟨w, hw, _, haw⟩ := (hdepth a ha).2 heq
      exact ⟨w, hw, haw⟩
  }
  exact ⟨P, u, rfl, rfl, rfl, rfl⟩

end EyringKramer.Multiwell.Spectral
