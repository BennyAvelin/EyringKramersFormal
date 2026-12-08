/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.Multiwell.AbsorbingSet
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassCoeff
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassFirst
public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
public import EyringKramer.Frozen.Defs.Multiwell.GroundedGreen
public import EyringKramer.Frozen.Defs.Multiwell.IsNetworkMeanHittingTime
public import EyringKramer.Frozen.Defs.Multiwell.NetworkTimeCoeff
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Frozen.Defs.Multiwell.SaddleLeading
public import EyringKramer.Multiwell.Network.Normalization

import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Comparison.ExactNetwork
import EyringKramer.Multiwell.Network.CoefficientData
import EyringKramer.Multiwell.Network.ExactNormalization
import EyringKramer.Multiwell.Network.FirstCoefficient
import EyringKramer.Multiwell.Network.LeadingGreen
import EyringKramer.Multiwell.Network.SeriesResidual
import TauCeti.Analysis.Matrix.Normed

/-! # Expansion of the normalized network mean time -/

public section

open Filter Matrix Set
open scoped BigOperators Matrix.Norms.Elementwise Topology

namespace EyringKramer.Multiwell.Network

/-- The network time coefficients expand the normalized mean time uniformly on each
compact subset of the starting cluster. -/
theorem normalized_mean_time_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : ∀ z : ↥G.E, SaddleFrame z.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ z : ↥G.E, IsCorrectorSeq (F z).data (p z))
    (h₀ : IsUnit (groundedLaplacian G P.D (fun z => saddleLeading z.val)).det)
    (hB : IsMinimumBallTarget U (absorbingSet P))
    (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ)
    (_hT : ∀ ε, IsNetworkMeanHittingTime U hB ε (T ε)) (K : Set (EuclideanSpace ℝ (Fin d)))
    (_hK : IsCompact K) (_hKu : K ⊆ P.u.val.val) (N : ℕ) :
    let I := {v : ↥G.V // v.val ∉ P.D}
    let g₀ := fun z : ↥G.E => saddleLeading z.val
    let G₀ := groundedGreen G P.D g₀ h₀
    let b (z : ↥G.E) (n : ℕ) := capCoeff (F z).data (p z) (hp z) n
    let C := networkMatrixCoeff G P.D g₀ b
    let M (n : ℕ) (v : I) :=
      clusterMassCoeff A P.h (G.vertex_cluster v.val.val v.val.property) Q n
    let t := networkTimeCoeff G₀ C M
    ∃ B ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ x ∈ K,
      |T ε x / Real.exp ((L.H - P.h) / ε) -
        ∑ n ∈ Finset.range (N + 1), t n P.u * (ε : ℝ) ^ n| ≤ B * (ε : ℝ) ^ (N + 1) := by
  classical
  intro I g₀ G₀ b C M t
  obtain ⟨⟨boxes⟩, _, hexact⟩ := Comparison.mean_time_network P
  obtain ⟨κ, _, _, hκ, _, _, _⟩ := hexact boxes
  let g (ε : Ioc (0 : ℝ) 1) (z : ↥G.E) := normalizedConductance L ε (κ ε z)
  let Cexact (ε : Ioc (0 : ℝ) 1) := groundedLaplacian G P.D (g ε)
  let m (ε : Ioc (0 : ℝ) 1) (v : I) :=
    normalizedClusterMass A P.h (G.vertex_cluster v.val.val v.val.property) ε
  obtain ⟨hdet, hcompare⟩ := normalized_mean_time_eq_green_mulVec P boxes κ hκ hB T _hT
  obtain ⟨Bcompare, c, ηcompare, hc, hηcompare, hcompare⟩ := hcompare K _hK _hKu
  obtain ⟨hC₀, hpos, _, hseries⟩ := (normalized_network_coefficient_data P boxes).2 F p hp Q
  have hC : C 0 = groundedLaplacian G P.D g₀ := hC₀
  have hdet₀ : IsUnit (C 0).det := hC.symm ▸ h₀
  have hGreen : (C 0)⁻¹ = G₀ := by rw [hC]; rfl
  obtain ⟨Bres, ηres, hηres, hres⟩ :=
    network_time_series_residual C M hdet₀ Cexact m N (hseries κ hκ N)
  let val : Ioc (0 : ℝ) 1 → ℝ := Subtype.val
  let l := comap val (𝓝 0)
  have hval : Tendsto val l (𝓝 0) := tendsto_comap
  have hlim : Tendsto Cexact l (𝓝 (C 0)) := by
    obtain ⟨B₀, _, η, hη, hzero⟩ := hseries κ hκ 0
    have hbound : ∀ᶠ ε in l, ‖Cexact ε - C 0‖ ≤ B₀ * val ε := by
      filter_upwards [hval.eventually (Iio_mem_nhds hη)] with ε hε
      simpa only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul,
        pow_one] using (hzero ε (le_of_lt hε)).1
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound ?_
    simpa only [mul_zero] using (tendsto_const_nhds (x := B₀)).mul hval
  obtain ⟨Binv, ηinv, hηinv, hinv⟩ := norm_inv_le_of_tendsto_posDef (C 0) Cexact hpos hlim
  obtain ⟨Bexp, _, hexp⟩ := Analytic.inv_rpow_mul_exp_le (↑(N + 1) : ℝ) (by positivity) c hc
  let Brow := (Fintype.card I : ℝ) * Binv
  refine ⟨|Bcompare| * Bexp + Brow * Bres, min ηcompare (min ηres ηinv),
    lt_min hηcompare (lt_min hηres hηinv), ?_⟩
  intro ε hε x hx
  have hεcompare := hε.trans (min_le_left _ _)
  have hεrest := hε.trans (min_le_right _ _)
  have hεres := hεrest.trans (min_le_left _ _)
  have hεinv := hεrest.trans (min_le_right _ _)
  let s := ∑ n ∈ Finset.range (N + 1), (ε : ℝ) ^ n • t n
  let r := Cexact ε *ᵥ s - m ε
  let y := (Cexact ε)⁻¹ *ᵥ m ε
  have hresidual : ‖r‖ ≤ Bres * (ε : ℝ) ^ (N + 1) := by
    simpa only [hGreen] using hres ε hεres
  have hsolve : (Cexact ε)⁻¹ *ᵥ r = s - y := by
    change (Cexact ε)⁻¹ *ᵥ (Cexact ε *ᵥ s - m ε) = s - y
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (hdet ε),
      Matrix.one_mulVec]
  have hrow : (∑ j, ‖(Cexact ε)⁻¹ P.u j‖) ≤ Brow := by
    calc
      _ ≤ ∑ _j : I, Binv := Finset.sum_le_sum fun j _ =>
        (Matrix.norm_apply_le_norm (Cexact ε)⁻¹).trans (hinv ε hεinv)
      _ = _ := by simp only [Brow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hrow_nonneg : 0 ≤ Brow :=
    (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans hrow
  have hnetwork : |y P.u - s P.u| ≤ (Brow * Bres) * (ε : ℝ) ^ (N + 1) := by
    rw [abs_sub_comm, ← Pi.sub_apply, ← hsolve, ← Real.norm_eq_abs]
    calc
      _ ≤ (∑ j, ‖(Cexact ε)⁻¹ P.u j‖) * ‖r‖ := Matrix.norm_mulVec_apply_le _ _ _
      _ ≤ Brow * (Bres * (ε : ℝ) ^ (N + 1)) :=
        mul_le_mul hrow hresidual (norm_nonneg _) hrow_nonneg
      _ = _ := (mul_assoc _ _ _).symm
  have hdecay : Real.exp (-c / ε) ≤ Bexp * (ε : ℝ) ^ (N + 1) := by
    have h := (hexp ε).1
    rw [Real.rpow_neg ε.property.1.le, Real.rpow_natCast,
      inv_mul_le_iff₀' (pow_pos ε.property.1 _)] at h
    exact h
  have hpoint : |T ε x / Real.exp ((L.H - P.h) / ε) - y P.u| ≤
      (|Bcompare| * Bexp) * (ε : ℝ) ^ (N + 1) := by
    calc
      _ ≤ Bcompare * Real.exp (-c / ε) := hcompare ε hεcompare x hx
      _ ≤ |Bcompare| * (Bexp * (ε : ℝ) ^ (N + 1)) :=
        mul_le_mul (le_abs_self _) hdecay (Real.exp_pos _).le (abs_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  have hs : s P.u = ∑ n ∈ Finset.range (N + 1), t n P.u * (ε : ℝ) ^ n := by
    simp only [s, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [← hs, add_mul]
  exact (abs_sub_le _ (y P.u) _).trans (add_le_add hpoint hnetwork)

/-- The network mean time has an all-orders expansion on compact subsets of the starting
cluster, with a positive leading time and a first correction whose two weight sums are one. -/
theorem network_mean_time_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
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
        ∀ N : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧
          ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            ∀ x ∈ K, |T ε x / Real.exp ((L.H - P.h) / ε) -
              ∑ n ∈ Finset.range (N + 1), t n P.u * (ε : ℝ) ^ n| ≤
                C * (ε : ℝ) ^ (N + 1)) := by
  classical
  obtain ⟨⟨boxes⟩, hB, hexact⟩ := Comparison.mean_time_network P
  obtain ⟨_, _, T, _, hT, _⟩ := hexact boxes
  have hdata := normalized_network_coefficient_data P boxes
  obtain ⟨F, p, hp, ⟨Q⟩⟩ := hdata.1
  obtain ⟨hC, hCpos, _⟩ := hdata.2 F p hp Q
  have h₀ : IsUnit (groundedLaplacian G P.D (fun z => saddleLeading z.val)).det := by
    rw [← hC]
    exact isUnit_iff_ne_zero.mpr hCpos.det_pos.ne'
  obtain ⟨hpos, hzero⟩ := network_time_coeff_zero_eq_and_pos P h₀
  obtain ⟨hM, hE⟩ := first_weight_sums_eq_one P h₀
  refine ⟨hB, Q, F, p, hp, h₀, T, hT, hzero Q F p hp, hpos,
    network_time_coeff_one_div_zero P Q F p hp h₀ hpos, hM, hE, ?_⟩
  intro K hK hKu N
  exact normalized_mean_time_expansion P Q F p hp h₀ hB T hT K hK hKu N

end EyringKramer.Multiwell.Network

end
