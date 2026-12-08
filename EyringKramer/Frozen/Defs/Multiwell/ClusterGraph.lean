/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.IsCluster
public import EyringKramer.Frozen.Defs.Multiwell.HeightSaddleAxis
/-!
# `EyringKramer.Multiwell.ClusterGraph`

A retained component of the saddle multigraph, with orientations for all height saddles.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- A retained component of the saddle multigraph, with orientations for all height saddles. -/
structure ClusterGraph {d : ℕ} {U : MorsePotential d} (L : CommonHeight U) where
  V : Finset (Set (EuclideanSpace ℝ (Fin d)))
  vertices_nonempty : V.Nonempty
  E : Finset (HeightSaddle L)
  orientation : HeightSaddle L → {s : ℝ // s = 1 ∨ s = -1}
  tail : HeightSaddle L → Set (EuclideanSpace ℝ (Fin d))
  head : HeightSaddle L → Set (EuclideanSpace ℝ (Fin d))
  vertex_cluster : ∀ v ∈ V, IsCluster L v
  tail_cluster : ∀ z, IsCluster L (tail z)
  head_cluster : ∀ z, IsCluster L (head z)
  sides : ∀ z, ∃ a > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) a,
    let e := (orientation z).val • z.axis
    z.val - t • e ∈ tail z ∧ z.val + t • e ∈ head z
  endpoints_mem : ∀ z ∈ E, tail z ∈ V ∧ head z ∈ V
  complete : ∀ z, tail z ≠ head z → (tail z ∈ V ∨ head z ∈ V) → z ∈ E
  connected : ∀ v ∈ V, ∀ w ∈ V,
    Relation.ReflTransGen (fun a b =>
      ∃ z ∈ E, (tail z = a ∧ head z = b) ∨ (tail z = b ∧ head z = a)) v w

end EyringKramer.Multiwell

end
