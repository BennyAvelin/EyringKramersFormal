/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.SlowVertices
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassLeading

/-!
# Vertex mass weights
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

/-- The share of normalized leading mass carried by a slow vertex. -/
def massShare {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) (φ : ↥(slowVertices G A D h) → ℝ)
    (v : ↥(slowVertices G A D h)) : ℝ :=
  clusterMassLeading A h (G.vertex_cluster v.val.val.val v.val.val.property) * φ v ^ 2

end EyringKramer.Multiwell.Spectral

end
