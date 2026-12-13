/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterGraph
public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls

/-!
# Slow vertices
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

open Classical in
/-- Free clusters containing a minimum at the specified height. -/
def slowVertices {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) : Finset {v : ↥G.V // v.val ∉ D} :=
  Finset.univ.filter fun v => ∃ m : ↥A.minima, m.val ∈ v.val.val ∧ U.U m.val = h

end EyringKramer.Multiwell.Spectral

end
