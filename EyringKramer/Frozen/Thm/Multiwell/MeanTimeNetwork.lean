/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.Multiwell.AbsorbingSet
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMass
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.GroundedGreen
public import EyringKramer.Frozen.Defs.Multiwell.IsNetworkMeanHittingTime

import EyringKramer.Provider.Multiwell.MeanTimeNetwork
/-!
# `EyringKramer.Multiwell.meanTime_network`

Exponential accuracy of the exact grounded network mean on compacts of the starting
cluster.
-/
set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- Exponential accuracy of the exact grounded network mean on compacts of the starting
cluster. -/
theorem meanTime_network {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) :
    let B := absorbingSet P
    Nonempty (SaddleNeighborhoods A P.h) ∧
    ∃ hB : IsMinimumBallTarget U B, ∀ N : SaddleNeighborhoods A P.h,
      ∃ (κ : Ioc (0 : ℝ) 1 → ↥G.E → ℝ)
          (Q : ∀ ε, IsUnit (groundedLaplacian G P.D (κ ε)).det)
          (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ),
        (∀ ε z, IsSaddleConductance (N.box z.val) ε (κ ε z)) ∧
        (∀ ε, IsNetworkMeanHittingTime U hB ε (T ε)) ∧
        let S := fun ε => (groundedGreen G P.D (κ ε) (Q ε) *ᵥ fun v =>
          clusterMass A (G.vertex_cluster v.val.val v.val.property) ε) P.u
        (∀ ε, 0 < S ε) ∧
        (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ P.u.val.val →
          ∃ C c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            ∀ x ∈ K, |T ε x / S ε - 1| ≤ C * Real.exp (-c / ε)) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.meanTime_network P
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer.Multiwell

end
-- FROZEN_ANCHOR_SUFFIX_END
