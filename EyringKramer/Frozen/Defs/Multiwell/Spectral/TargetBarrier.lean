/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls
public import EyringKramer.Frozen.Defs.Multiwell.ClusterGraph

/-!
# Communication height to the target
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

/-- The infimum of maximum potential along paths from a minimum to the targets. -/
def targetBarrier {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (_hD : D ⊆ G.V) (_hne : D.Nonempty) (m : ↥A.minima) : ℝ :=
  sInf {r : ℝ | ∃ y ∈
      (⋃ a : ↥A.minima, ⋃ _ : ∃ v ∈ D, a.val ∈ v, Metric.closedBall a.val (A.radius a)),
    ∃ γ : Path m.val y, r = sSup (U.U '' Set.range γ)}

end EyringKramer.Multiwell.Spectral

end
