/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.TargetBarrier
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.SlowVertices

/-!
# Fast minima
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

open Classical in
/-- Local minima outside the target, excluding free height-h minima. -/
def fastMinima {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) : Finset ↥A.minima :=
  Finset.univ.filter fun m =>
    m.val ∉ (⋃ a : ↥A.minima, ⋃ _ : ∃ v ∈ D, a.val ∈ v, Metric.closedBall a.val (A.radius a)) ∧
    ¬ (U.U m.val = h ∧ ∃ v ∈ G.V, v ∉ D ∧ m.val ∈ v)

end EyringKramer.Multiwell.Spectral

end
