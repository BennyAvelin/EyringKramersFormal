/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterGraph
/-!
# `EyringKramer.Multiwell.edgeDifference`

Oriented head minus tail for a vector extended by zero at the grounded vertices.
The graph sign selects the endpoints through `ClusterGraph.sides`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- Oriented head minus tail for a vector extended by zero at the grounded vertices.
The graph sign selects the endpoints through `ClusterGraph.sides`. -/
def edgeDifference {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (D : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (z : ↥G.E) (f : {v : ↥G.V // v.val ∉ D} → ℝ) : ℝ :=
  (∑ v, if v.val.val = G.head z.val then f v else 0) -
    ∑ v, if v.val.val = G.tail z.val then f v else 0

end EyringKramer.Multiwell

end
