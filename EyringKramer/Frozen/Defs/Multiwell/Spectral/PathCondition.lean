/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.FastMinima

/-!
# The strict path hypothesis
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

/-- For every fast minimum, the climb to the target is strictly less than `L.H - h`. -/
def PathCondition {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (hD : D ⊆ G.V) (hne : D.Nonempty)
    (h : ℝ) : Prop :=
  ∀ m ∈ fastMinima G A D h, targetBarrier G A D hD hne m - U.U m.val < L.H - h

end EyringKramer.Multiwell.Spectral

end
