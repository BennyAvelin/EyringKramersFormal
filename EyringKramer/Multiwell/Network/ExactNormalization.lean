/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.AbsorbingSet
public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
public import EyringKramer.Frozen.Defs.Multiwell.GroundedGreen
public import EyringKramer.Frozen.Defs.Multiwell.IsNetworkMeanHittingTime
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Multiwell.Network.Normalization

import EyringKramer.Multiwell.Analytic.AnalyticTime
import EyringKramer.Multiwell.Comparison.ExactNetwork
import EyringKramer.Multiwell.Comparison.GreenLoad
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Multiwell.Network.Committor

/-! # Exact normalization of the network mean -/

public section

open Matrix Set

namespace EyringKramer.Multiwell.Network

/-- The normalized Green load approximates the normalized mean time with an absolute
exponential error on every compact subset of the starting cluster. -/
theorem normalized_mean_time_eq_green_mulVec {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) (N : SaddleNeighborhoods A P.h)
    (κ : Ioc (0 : ℝ) 1 → ↥G.E → ℝ)
    (_hκ : ∀ ε z, IsSaddleConductance (N.box z.val) ε (κ ε z))
    (hB : IsMinimumBallTarget U (absorbingSet P))
    (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ)
    (_hT : ∀ ε, IsNetworkMeanHittingTime U hB ε (T ε)) :
    let I := {v : ↥G.V // v.val ∉ P.D}
    let g (ε : Ioc (0 : ℝ) 1) (z : ↥G.E) := normalizedConductance L ε (κ ε z)
    let M (ε : Ioc (0 : ℝ) 1) (v : I) :=
      normalizedClusterMass A P.h (G.vertex_cluster v.val.val v.val.property) ε
    ∃ hdet : ∀ ε, IsUnit (groundedLaplacian G P.D (g ε)).det,
      ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ P.u.val.val →
        ∃ C c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          ∀ x ∈ K, |T ε x / Real.exp ((L.H - P.h) / ε) -
            (groundedGreen G P.D (g ε) (hdet ε) *ᵥ M ε) P.u| ≤ C * Real.exp (-c / ε) := by
  classical
  obtain ⟨_, hB₀, hexact⟩ := Comparison.mean_time_network P
  obtain ⟨κ₀, hdetκ, T₀, hκ₀, hT₀, hpos, herror⟩ := hexact N
  have hκeq : κ₀ = κ := by
    funext ε z
    exact (LocalSaddle.conductance_exists_unique (N.box z.val) ε).1.unique (hκ₀ ε z) (_hκ ε z)
  have hTeq : T₀ = T := by
    funext ε
    exact (Analytic.network_mean_hitting_time_existsUnique U (absorbingSet P) hB₀ ε).unique
      (hT₀ ε) (_hT ε)
  subst κ₀ T₀
  let I := {v : ↥G.V // v.val ∉ P.D}
  let g (ε : Ioc (0 : ℝ) 1) (z : ↥G.E) := normalizedConductance L ε (κ ε z)
  let M (ε : Ioc (0 : ℝ) 1) (v : I) :=
    normalizedClusterMass A P.h (G.vertex_cluster v.val.val v.val.property) ε
  let m (ε : Ioc (0 : ℝ) 1) (v : I) :=
    clusterMass A (G.vertex_cluster v.val.val v.val.property) ε
  let S (ε : Ioc (0 : ℝ) 1) := (groundedGreen G P.D (κ ε) (hdetκ ε) *ᵥ m ε) P.u
  let R (ε : Ioc (0 : ℝ) 1) := Real.exp ((L.H - P.h) / ε)
  let scale (h : ℝ) (ε : Ioc (0 : ℝ) 1) := (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-h / ε)
  have hscale (h : ℝ) (ε : Ioc (0 : ℝ) 1) : 0 < scale h ε :=
    mul_pos (Real.rpow_pos_of_pos ε.property.1 _) (Real.exp_pos _)
  have hmatrix (ε : Ioc (0 : ℝ) 1) :
      groundedLaplacian G P.D (g ε) = (scale L.H ε)⁻¹ • groundedLaplacian G P.D (κ ε) := by
    ext v w
    simp only [groundedLaplacian, Matrix.of_apply, g, normalizedConductance, scale,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, div_eq_inv_mul, mul_assoc]
  have hdet (ε : Ioc (0 : ℝ) 1) : IsUnit (groundedLaplacian G P.D (g ε)).det := by
    rw [hmatrix, Matrix.det_smul, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (hscale L.H ε).ne')) (hdetκ ε).ne_zero
  have hload (ε : Ioc (0 : ℝ) 1) :
      (groundedGreen G P.D (g ε) (hdet ε) *ᵥ M ε) P.u = S ε / R ε := by
    have hmass : M ε = (scale P.h ε)⁻¹ • m ε := by
      funext v
      exact div_eq_inv_mul _ _
    have hratio : scale P.h ε / scale L.H ε = R ε := by
      dsimp only [scale, R]
      rw [mul_div_mul_left _ _ (Real.rpow_pos_of_pos ε.property.1 _).ne', ← Real.exp_sub,
        ← sub_div, neg_sub_neg]
    let := invertibleOfNonzero (inv_ne_zero (hscale L.H ε).ne')
    simp only [groundedGreen, hmatrix, Matrix.inv_smul _ _ (hdetκ ε), invOf_eq_inv, inv_inv,
      hmass, Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, S]
    rw [← hratio, div_div_eq_mul_div, div_eq_mul_inv]
    ring
  have hweight (ε : Ioc (0 : ℝ) 1) (z : ↥G.E) : 0 < κ ε z :=
    LocalSaddle.saddle_conductance_pos (N.box z.val) ε (κ ε z) (_hκ ε z)
  choose cstar hu hmin _ using fun ε => exists_unique_network_committor
    G P.D P.targets_subset P.targets_nonempty P.u (κ ε) (hweight ε)
  obtain ⟨_, b, η, _, hb, hη, hbounds⟩ :=
    (Comparison.green_load_pos_and_comparable P N κ _hκ hdetκ cstar hu hmin).2
  refine ⟨hdet, ?_⟩
  intro K hK hKu
  obtain ⟨C, c, ε₀, hc, hε₀, hrel⟩ := herror K hK hKu
  refine ⟨C * b, c, min ε₀ η, hc, lt_min hε₀ hη, ?_⟩
  intro ε hε x hx
  have hR : 0 < R ε := Real.exp_pos _
  have hupper : S ε / R ε ≤ b :=
    (div_le_iff₀ hR).mpr (hbounds ε (hε.trans (min_le_right _ _))).2
  have hdiff : (T ε x / S ε - 1) * (S ε / R ε) = T ε x / R ε - S ε / R ε := by
    rw [sub_mul, one_mul, ← mul_div_assoc, div_mul_cancel₀ _ (hpos ε).ne']
  change |T ε x / R ε - (groundedGreen G P.D (g ε) (hdet ε) *ᵥ M ε) P.u| ≤ _
  rw [hload, ← hdiff, abs_mul, abs_of_pos (div_pos (hpos ε) hR)]
  calc
    _ ≤ |T ε x / S ε - 1| * b := mul_le_mul_of_nonneg_left hupper (abs_nonneg _)
    _ ≤ (C * Real.exp (-c / ε)) * b :=
      mul_le_mul_of_nonneg_right (hrel ε (hε.trans (min_le_left _ _)) x hx) hb.le
    _ = _ := mul_right_comm _ _ _

end EyringKramer.Multiwell.Network

end
