/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.SaddleLeading
public import EyringKramer.Frozen.Defs.Multiwell.EdgeDifference

/-!
# Edge energy weights
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

/-- The share of leading energy carried by an edge. -/
def energyShare {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (ν : {r : ℝ // 0 < r})
    (ψ : {v : ↥G.V // v.val ∉ D} → ℝ) (e : ↥G.E) : ℝ :=
  saddleLeading e.val * edgeDifference G D e ψ ^ 2 / ν.val

end EyringKramer.Multiwell.Spectral

end
