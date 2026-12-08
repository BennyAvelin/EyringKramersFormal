/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMass
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassCoeff

import EyringKramer.Provider.Multiwell.ClusterMassExpansion
/-!
# `EyringKramer.Multiwell.clusterMass_expansion`

Local minimum mass series and their sum at the common minimum height on each free cluster.
-/
set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- Local minimum mass series and their sum at the common minimum height on each free cluster. -/
theorem clusterMass_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) :
    ∃ Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef,
      (∀ (v : {v : ↥G.V // v.val ∉ P.D}) (m : ↥A.minima), m.val ∈ v.val.val →
        ∀ N : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |(∫ x in Metric.closedBall m.val (A.radius m), Real.exp (-U.U x / ε)) /
              ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-U.U m.val / ε)) -
            minimumMassLeading A m * ∑ n ∈ Finset.range (N + 1),
              massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) n *
                (ε : ℝ) ^ n| ≤ C * (ε : ℝ) ^ (N + 1)) ∧
      ∀ (v : {v : ↥G.V // v.val ∉ P.D}) (N : ℕ),
        let hv := G.vertex_cluster v.val.val v.val.property
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |clusterMass A hv ε / ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε)) -
            ∑ n ∈ Finset.range (N + 1), clusterMassCoeff A P.h hv Q n * (ε : ℝ) ^ n| ≤
              C * (ε : ℝ) ^ (N + 1) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.clusterMass_expansion P
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer.Multiwell

end
-- FROZEN_ANCHOR_SUFFIX_END
