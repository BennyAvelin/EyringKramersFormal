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
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Frozen.Defs.Multiwell.GroundedGreen
public import EyringKramer.Frozen.Defs.Multiwell.NetworkTimeCoeff
public import EyringKramer.Frozen.Defs.Multiwell.IsNetworkMeanHittingTime
public import EyringKramer.Frozen.Defs.CapCoeff

import EyringKramer.Provider.Multiwell.NetworkMeanTimeExpansion
/-!
# `EyringKramer.Multiwell.networkMeanTime_expansion`

The all-orders mean time expansion on compacts of the starting cluster, the positive
leading time, and the normalized first correction with both weight sums.
-/
set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The all-orders mean time expansion on compacts of the starting cluster, the positive
leading time, and the normalized first correction with both weight sums. -/
theorem networkMeanTime_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) :
    let B := absorbingSet P
    let g₀ := fun z : ↥G.E => saddleLeading z.val
    ∃ (hB : IsMinimumBallTarget U B)
        (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
        (F : ∀ z : ↥G.E, SaddleFrame z.val)
        (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
        (hp : ∀ z : ↥G.E, IsCorrectorSeq (F z).data (p z))
        (h₀ : IsUnit (groundedLaplacian G P.D g₀).det)
        (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ),
      let I := {v : ↥G.V // v.val ∉ P.D}
      let hv (v : I) : IsCluster L v.val.val := G.vertex_cluster v.val.val v.val.property
      let G₀ : Matrix I I ℝ := groundedGreen G P.D g₀ h₀
      let M₀ (v : I) : ℝ := clusterMassLeading A P.h (v := v.val.val) (hv v)
      let M (n : ℕ) (v : I) : ℝ := clusterMassCoeff A P.h (v := v.val.val) (hv v) Q n
      let b (z : ↥G.E) : ℕ → ℝ :=
        @capCoeff d (F z).data (p z)
          (show IsCorrectorSeq (F z).data (p z) from hp z)
      let C (n : ℕ) : Matrix I I ℝ := groundedLaplacian G P.D (fun z => g₀ z * b z n)
      let t : ℕ → I → ℝ := networkTimeCoeff G₀ C M
      let t₀ : I → ℝ := G₀ *ᵥ M₀
      let wM (v : I) : ℝ := M₀ v * G₀ P.u v / t₀ P.u
      let wE (z : ↥G.E) : ℝ := g₀ z * edgeDifference G P.D z (G₀ P.u) *
        edgeDifference G P.D z t₀ / t₀ P.u
      (∀ ε, IsNetworkMeanHittingTime U hB ε (T ε)) ∧
      t 0 = t₀ ∧ 0 < t₀ P.u ∧
      t 1 P.u / t₀ P.u =
        (∑ v, wM v * clusterMassFirst A P.h (v := v.val.val) (hv v) Q) -
          (∑ z, wE z * b z 1) ∧
      (∑ v, wM v) = 1 ∧ (∑ z, wE z) = 1 ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ P.u.val.val →
        ∀ N : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          ∀ x ∈ K, |T ε x / Real.exp ((L.H - P.h) / ε) -
            ∑ n ∈ Finset.range (N + 1), t n P.u * (ε : ℝ) ^ n| ≤ C * (ε : ℝ) ^ (N + 1)) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.networkMeanTime_expansion P
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer.Multiwell

end
-- FROZEN_ANCHOR_SUFFIX_END
