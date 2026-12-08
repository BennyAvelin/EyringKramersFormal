/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassFirst
public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
public import EyringKramer.Frozen.Defs.Multiwell.GroundedGreen
public import EyringKramer.Frozen.Defs.Multiwell.NetworkTimeCoeff
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Frozen.Defs.Multiwell.SaddleLeading
public import EyringKramer.Multiwell.Network.Normalization

import EyringKramer.Multiwell.Network.GroundedForm
import EyringKramer.Multiwell.Network.LeadingGreen

/-! # First-order network coefficients and weights -/

public section

open Matrix
open scoped BigOperators

namespace EyringKramer.Multiwell.Network

/-- The first absolute cluster mass coefficient is the leading mass times the relative
coefficient, including for clusters with no depth-`h` minima. -/
theorem cluster_mass_coeff_one_eq_mul {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (v : {v : ↥G.V // v.val ∉ P.D}) :
    let hv := G.vertex_cluster v.val.val v.val.property
    clusterMassCoeff A P.h hv Q 1 = clusterMassLeading A P.h hv * clusterMassFirst A P.h hv Q := by
  classical
  intro hv
  by_cases hpos : 0 < clusterMassLeading A P.h hv
  · rw [clusterMassFirst, ite_eq_left hpos, mul_div_cancel₀ _ hpos.ne']
  · have hempty : Finset.univ.filter
        (fun m : ↥A.minima => m.val ∈ v.val.val ∧ U.U m.val = P.h) = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      intro hnonempty
      apply hpos
      unfold clusterMassLeading
      refine Finset.sum_pos (fun m _ => ?_) hnonempty
      unfold minimumMassLeading
      exact div_pos (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _)
        (Real.sqrt_pos.mpr (Q m).det_pos)
    simp only [clusterMassFirst, ite_eq_right hpos, mul_zero, clusterMassCoeff, hempty,
      Finset.sum_empty]

/-- Pairing the first matrix coefficient with the leading Green row gives the signed edge sum.
Reversing both edge differences preserves their product. -/
theorem first_edge_pairing {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (F : ∀ z : ↥G.E, SaddleFrame z.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ z : ↥G.E, IsCorrectorSeq (F z).data (p z))
    (h₀ : IsUnit (groundedLaplacian G P.D (fun z => saddleLeading z.val)).det) :
    let I := {v : ↥G.V // v.val ∉ P.D}
    let g₀ := fun z : ↥G.E => saddleLeading z.val
    let G₀ := groundedGreen G P.D g₀ h₀
    let M₀ (v : I) := clusterMassLeading A P.h (G.vertex_cluster v.val.val v.val.property)
    let t₀ := G₀ *ᵥ M₀
    let b (z : ↥G.E) (n : ℕ) := capCoeff (F z).data (p z) (hp z) n
    let C₁ := networkMatrixCoeff G P.D g₀ b 1
    let dg z := edgeDifference G P.D z (G₀ P.u)
    let dt z := edgeDifference G P.D z t₀
    (G₀ *ᵥ (C₁ *ᵥ t₀)) P.u = ∑ z, g₀ z * b z 1 * dg z * dt z ∧
      ∀ z, (-dg z) * (-dt z) = dg z * dt z := by
  intro I g₀ G₀ M₀ t₀ b C₁ dg dt
  refine ⟨?_, fun z => neg_mul_neg (dg z) (dt z)⟩
  exact (groundedEdgeForm_eq_dotProduct_mulVec G P.D (fun z => g₀ z * b z 1) (G₀ P.u) t₀).symm

/-- The first relative time coefficient is the weighted mass correction minus the weighted
saddle correction. -/
theorem network_time_coeff_one_div_zero {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : ∀ z : ↥G.E, SaddleFrame z.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ z : ↥G.E, IsCorrectorSeq (F z).data (p z))
    (h₀ : IsUnit (groundedLaplacian G P.D (fun z => saddleLeading z.val)).det) :
    let I := {v : ↥G.V // v.val ∉ P.D}
    let hv (v : I) := G.vertex_cluster v.val.val v.val.property
    let g₀ := fun z : ↥G.E => saddleLeading z.val
    let G₀ := groundedGreen G P.D g₀ h₀
    let M₀ (v : I) := clusterMassLeading A P.h (hv v)
    let M (n : ℕ) (v : I) := clusterMassCoeff A P.h (hv v) Q n
    let b (z : ↥G.E) (n : ℕ) := capCoeff (F z).data (p z) (hp z) n
    let C := networkMatrixCoeff G P.D g₀ b
    let t := networkTimeCoeff G₀ C M
    let t₀ := G₀ *ᵥ M₀
    let wM (v : I) := M₀ v * G₀ P.u v / t₀ P.u
    let wE (z : ↥G.E) :=
      g₀ z * edgeDifference G P.D z (G₀ P.u) * edgeDifference G P.D z t₀ / t₀ P.u
    0 < t₀ P.u →
      t 1 P.u / t₀ P.u =
        (∑ v, wM v * clusterMassFirst A P.h (hv v) Q) - ∑ z, wE z * b z 1 := by
  intro I hv g₀ G₀ M₀ M b C t t₀ wM wE _
  have hzero : t 0 = t₀ := (network_time_coeff_zero_eq_and_pos P h₀).2 Q F p hp
  have hone : t 1 = G₀ *ᵥ (M 1 - C 1 *ᵥ t₀) := by
    change networkTimeCoeff G₀ C M 1 = _
    rw [networkTimeCoeff]
    simpa only [Fin.sum_univ_one, Fin.val_zero, zero_add, Nat.sub_self] using
      congrArg (fun x => G₀ *ᵥ (M 1 - C 1 *ᵥ x)) hzero
  have hmass : (G₀ *ᵥ M 1) P.u / t₀ P.u =
      ∑ v, wM v * clusterMassFirst A P.h (hv v) Q := by
    rw [Matrix.mulVec_apply_eq_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hv₁ : M 1 v = M₀ v * clusterMassFirst A P.h (hv v) Q :=
      cluster_mass_coeff_one_eq_mul P Q v
    dsimp only [wM]
    rw [hv₁, div_mul_eq_mul_div, mul_left_comm (G₀ P.u v), ← mul_assoc]
  have hedge : (G₀ *ᵥ (C 1 *ᵥ t₀)) P.u / t₀ P.u = ∑ z, wE z * b z 1 := by
    have hpair := (first_edge_pairing P F p hp h₀).1
    rw [show (G₀ *ᵥ (C 1 *ᵥ t₀)) P.u = _ from hpair, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ => ?_
    dsimp only [wE]
    rw [div_mul_eq_mul_div]
    congr 1
    ac_rfl
  rw [hone, Matrix.mulVec_sub, Pi.sub_apply, sub_div, hmass, hedge]

/-- The first-order mass weights and the signed edge weights each sum to one. -/
theorem first_weight_sums_eq_one {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (h₀ : IsUnit (groundedLaplacian G P.D (fun z => saddleLeading z.val)).det) :
    let I := {v : ↥G.V // v.val ∉ P.D}
    let g₀ := fun z : ↥G.E => saddleLeading z.val
    let G₀ := groundedGreen G P.D g₀ h₀
    let M₀ (v : I) := clusterMassLeading A P.h (G.vertex_cluster v.val.val v.val.property)
    let t₀ := G₀ *ᵥ M₀
    let wM (v : I) := M₀ v * G₀ P.u v / t₀ P.u
    let wE (z : ↥G.E) :=
      g₀ z * edgeDifference G P.D z (G₀ P.u) * edgeDifference G P.D z t₀ / t₀ P.u
    (∑ v, wM v) = 1 ∧ (∑ z, wE z) = 1 := by
  classical
  intro I g₀ G₀ M₀ t₀ wM wE
  have ht : t₀ P.u ≠ 0 := (network_time_coeff_zero_eq_and_pos P h₀).1.ne'
  constructor
  · dsimp only [wM]
    rw [← Finset.sum_div]
    simp only [mul_comm (M₀ _) (G₀ P.u _), ← Matrix.mulVec_apply_eq_sum]
    exact div_self ht
  · let C₀ := groundedLaplacian G P.D g₀
    have hGC : G₀ * C₀ = 1 := Matrix.nonsing_inv_mul C₀ h₀
    have hpair : groundedEdgeForm G P.D g₀ (G₀ P.u) t₀ = t₀ P.u := by
      rw [groundedEdgeForm_eq_dotProduct_mulVec]
      change (G₀ *ᵥ (C₀ *ᵥ t₀)) P.u = t₀ P.u
      rw [Matrix.mulVec_mulVec, hGC, Matrix.one_mulVec]
    dsimp only [wE]
    rw [← Finset.sum_div]
    change groundedEdgeForm G P.D g₀ (G₀ P.u) t₀ / t₀ P.u = 1
    rw [hpair, div_self ht]

end EyringKramer.Multiwell.Network

end
