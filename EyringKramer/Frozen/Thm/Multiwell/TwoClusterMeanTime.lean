/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.Multiwell.AbsorbingSet
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassFirst
public import EyringKramer.Frozen.Defs.Multiwell.SaddleLeading
public import EyringKramer.Frozen.Defs.Multiwell.IsNetworkMeanHittingTime
public import EyringKramer.Frozen.Defs.Multiwell.SaddleCorrection
public import EyringKramer.Frozen.Defs.LaplaceTerm

import EyringKramer.Provider.Multiwell.TwoClusterMeanTime
/-!
# `EyringKramer.Multiwell.twoCluster_meanTime`

With one free cluster and one saddle joining it to the target, the first correction is
the depth-h mass average minus the single saddle correction to the conductance.
-/
set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- With one free cluster and one saddle joining it to the target, the first correction is
the depth-h mass average minus the single saddle correction to the conductance. -/
theorem twoCluster_meanTime {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (target : Set (EuclideanSpace ℝ (Fin d))) (hD : P.D = {target})
    (hV : G.V = {P.u.val.val, target}) (z : ↥G.E)
    (hz : G.tail z.val ≠ G.head z.val)
    (hE : ∀ e : ↥G.E, G.tail e.val ≠ G.head e.val → e = z) :
    let B := absorbingSet P
    let hv := G.vertex_cluster P.u.val.val P.u.val.property
    let M₀ := clusterMassLeading A P.h hv
    let g₀ := saddleLeading z.val
    ∃ (hB : IsMinimumBallTarget U B)
        (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
        (F : SaddleFrame z.val)
        (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq F.data p)
        (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ),
      let c₁ := clusterMassFirst A P.h hv Q - capCoeff F.data p hp 1
      let lead := fun (ε : Ioc (0 : ℝ) 1) =>
        ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε) * M₀) /
          ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε) * g₀)
      (∀ ε, IsNetworkMeanHittingTime U hB ε (T ε)) ∧
      0 < M₀ ∧ 0 < g₀ ∧
      c₁ = ((∑ m ∈ Finset.univ.filter (fun m : ↥A.minima =>
          m.val ∈ P.u.val.val ∧ U.U m.val = P.h),
        minimumMassLeading A m *
          laplaceTerm U.U U.smooth m.val (hessianMatrix U.U U.smooth m.val)⁻¹) / M₀) -
        laplaceTerm U.U U.smooth z.val.val z.val.precision⁻¹ + saddleCorrection F p hp ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ P.u.val.val →
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          ∀ x ∈ K, |T ε x / lead ε - (1 + (ε : ℝ) * c₁)| ≤ C * (ε : ℝ) ^ 2) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.twoCluster_meanTime P target hD hV z hz hE
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer.Multiwell

end
-- FROZEN_ANCHOR_SUFFIX_END
