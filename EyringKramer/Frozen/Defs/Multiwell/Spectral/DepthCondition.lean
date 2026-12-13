/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.SlowVertices

/-!
# The global depth hypothesis
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

/-- Every minimum outside the target has height at least `h`, and every such minimum
of height `h` belongs to a free cluster. -/
def DepthCondition {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) : Prop :=
  ∀ m : ↥A.minima, (∀ v ∈ D, m.val ∉ v) →
    h ≤ U.U m.val ∧ (U.U m.val = h → ∃ v ∈ G.V, v ∉ D ∧ m.val ∈ v)

end EyringKramer.Multiwell.Spectral

end
