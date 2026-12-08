/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterGraph
public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls
/-!
# `EyringKramer.Multiwell.ClusterStart`

The levels, target clusters and starting minimum for one retained graph component.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The levels, target clusters and starting minimum for one retained graph component. -/
structure ClusterStart {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) where
  h : ℝ
  h_lt_H : h < L.H
  D : Finset (Set (EuclideanSpace ℝ (Fin d)))
  targets_subset : D ⊆ G.V
  targets_nonempty : D.Nonempty
  u : {v : ↥G.V // v.val ∉ D}
  m : ↥A.minima
  m_mem : m.val ∈ u.val.val
  m_height : U.U m.val = h
  nontarget_depth : ∀ a : ↥A.minima, (∀ v ∈ D, a.val ∉ v) → h ≤ U.U a.val
  depth_in_component : ∀ a : ↥A.minima, (∀ v ∈ D, a.val ∉ v) →
    U.U a.val = h → ∃ v ∈ G.V, a.val ∈ v

end EyringKramer.Multiwell

end
