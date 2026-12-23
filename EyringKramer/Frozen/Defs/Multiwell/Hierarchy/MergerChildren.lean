/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.Merger
import EyringKramer.Multiwell.Spectral.Interfaces.Sublevels

/-! # `EyringKramer.Multiwell.Hierarchy.Merger.children` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The vertices of the merger component, enumerated as a finite set. -/
def Merger.children {d : ℕ} {U : MorsePotential d} (P : Merger U) :
    Finset (Set (EuclideanSpace ℝ (Fin d))) :=
  let V := {x | U.U x < P.val.1}
  Set.Finite.toFinset (s := P.val.2) (by
    let cluster := fun v => ∃ x ∈ V, v = connectedComponentIn V x
    have adjacent_clusters {v w : Set (EuclideanSpace ℝ (Fin d))}
        (h : ∃ z, U.U z = P.val.1 ∧ (SeparatingEdge U z v w ∨ SeparatingEdge U z w v)) :
        cluster v ∧ cluster w := by
      obtain ⟨z, hz, h | h⟩ := h
      · obtain ⟨_, _, _, hv, hw, _⟩ := h
        simpa only [cluster, V, hz] using And.intro hv hw
      · obtain ⟨_, _, _, hw, hv, _⟩ := h
        simpa only [cluster, V, hz] using And.intro hv hw
    refine ((Spectral.Interfaces.finite_local_minima U).image (connectedComponentIn V)).subset ?_
    intro w hw
    obtain ⟨v, ⟨a, hva⟩, hcomponent⟩ := P.property
    have hpath := hcomponent ▸ hw
    have hwCluster : cluster w := by
      cases hpath with
      | refl => exact (adjacent_clusters hva).1
      | tail _ h => exact (adjacent_clusters h).2
    obtain ⟨x, hx, rfl⟩ := hwCluster
    obtain ⟨m, hm, hmin, _⟩ := Spectral.Interfaces.sublevel_component_minimum U P.val.1 x hx
    exact ⟨m, hmin, (connectedComponentIn_eq hm).symm⟩)

end EyringKramer.Multiwell.Hierarchy

end
