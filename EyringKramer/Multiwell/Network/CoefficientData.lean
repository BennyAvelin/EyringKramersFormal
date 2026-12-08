/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Network.Normalization
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassCoeff
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassLeading
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
public import EyringKramer.Frozen.Defs.Multiwell.SaddleLeading
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
import EyringKramer.Multiwell.LocalSaddle.ConductanceExpansion
import EyringKramer.Multiwell.LocalSaddle.FrameTransport
import EyringKramer.Multiwell.LocalSaddle.PolynomialRecursion
import EyringKramer.Multiwell.LocalSaddle.EnergySeries
import EyringKramer.Multiwell.Mass.ClusterExpansion
import EyringKramer.Multiwell.Mass.MinimumCoefficients
import EyringKramer.Multiwell.Network.LeadingWeights
import EyringKramer.Multiwell.Network.GroundedForm
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Order.LeftRightNhds

/-! # Fixed coefficient families for the normalized network

Combine the fixed-box saddle series and depth-filtered cluster series over their finite index
sets. The grounded Laplacian is linear in all real edge weights, including signed coefficients.
-/

noncomputable section

open Asymptotics Filter Set
open scoped BigOperators Matrix.Norms.Elementwise Topology

namespace EyringKramer.Multiwell.Network

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

private def coefficientWeightMap (G : ClusterGraph L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) :
    (↥G.E → ℝ) →ₗ[ℝ] Matrix {v : ↥G.V // v.val ∉ D} {v : ↥G.V // v.val ∉ D} ℝ where
  toFun := groundedLaplacian G D
  map_add' g h := by
    ext v w
    simp only [groundedLaplacian, Matrix.of_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib, Matrix.add_apply]
  map_smul' c g := by
    ext v w
    simp only [groundedLaplacian, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.smul_apply, RingHom.id_apply, mul_assoc, Finset.mul_sum]

private theorem coefficient_uniform_remainder {ι : Type} [Fintype ι]
    (r : Ioc (0 : ℝ) 1 → ι → ℝ) (n : ℕ)
    (h : ∀ i, ∃ B η : ℝ, 0 < η ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
      |r ε i| ≤ B * (ε : ℝ) ^ (n + 1)) :
    ∃ B η : ℝ, 0 ≤ B ∧ 0 < η ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
      ‖r ε‖ ≤ B * (ε : ℝ) ^ (n + 1) := by
  let val : Ioc (0 : ℝ) 1 → ℝ := Subtype.val
  let l := comap val (𝓝[>] (0 : ℝ))
  have cutoff (P : Ioc (0 : ℝ) 1 → Prop) :
      (∀ᶠ ε in l, P ε) ↔ ∃ η : ℝ, 0 < η ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η → P ε := by
    rw [show l = comap val (𝓝[>] (0 : ℝ)) from rfl, ((nhdsGT_basis_Ioc _).comap val).eventually_iff]
    exact exists_congr fun η => and_congr_right fun _ => forall_congr' fun ε =>
      ⟨fun hε hle => hε ⟨ε.property.1, hle⟩, fun hε hmem => hε hmem.2⟩
  have norm_power (ε : Ioc (0 : ℝ) 1) : ‖(ε : ℝ) ^ (n + 1)‖ = (ε : ℝ) ^ (n + 1) :=
    Real.norm_of_nonneg (pow_nonneg ε.property.1.le _)
  have hr : r =O[l] (fun ε => (ε : ℝ) ^ (n + 1)) :=
    isBigO_pi.mpr fun i => by
      simpa only [isBigO_iff, cutoff, norm_power, Real.norm_eq_abs] using h i
  obtain ⟨B, hB, hbound⟩ := isBigO_iff'.mp hr
  obtain ⟨η, hη, hcut⟩ := (cutoff _).mp hbound
  exact ⟨B, η, hB.le, hη, fun ε hε => by simpa only [norm_power] using hcut ε hε⟩

public section

/-- Fixed corrector and Hessian certificates give the normalized matrix and mass expansions. -/
theorem normalized_network_coefficient_data
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (N : SaddleNeighborhoods A P.h) :
    let I := {v : ↥G.V // v.val ∉ P.D}
    let g₀ := fun z : ↥G.E => saddleLeading z.val
    let hv (v : I) := G.vertex_cluster v.val.val v.val.property
    (∃ (F : ∀ z : ↥G.E, SaddleFrame z.val)
      (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
      (_ : ∀ z : ↥G.E, IsCorrectorSeq (F z).data (p z)),
        Nonempty (∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)) ∧
    ∀ (F : ∀ z : ↥G.E, SaddleFrame z.val)
      (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
      (hp : ∀ z : ↥G.E, IsCorrectorSeq (F z).data (p z))
      (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef),
      let b (z : ↥G.E) (n : ℕ) := capCoeff (F z).data (p z) (hp z) n
      let C := networkMatrixCoeff G P.D g₀ b
      let M (n : ℕ) (v : I) := clusterMassCoeff A P.h (hv v) Q n
      C 0 = groundedLaplacian G P.D g₀ ∧ (C 0).PosDef ∧
      (∀ v, M 0 v = clusterMassLeading A P.h (hv v)) ∧
      ∀ (κ : Ioc (0 : ℝ) 1 → ↥G.E → ℝ),
        (∀ ε z, IsSaddleConductance (N.box z.val) ε (κ ε z)) →
        ∀ n : ℕ, ∃ BC BM ε₀ : ℝ, 0 < ε₀ ∧
          ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          ‖groundedLaplacian G P.D (fun z => normalizedConductance L ε (κ ε z)) -
            ∑ j ∈ Finset.range (n + 1), (ε : ℝ) ^ j • C j‖ ≤
              BC * (ε : ℝ) ^ (n + 1) ∧
          ‖(fun v : I => normalizedClusterMass A P.h (hv v) ε) -
            ∑ j ∈ Finset.range (n + 1), (ε : ℝ) ^ j • M j‖ ≤
              BM * (ε : ℝ) ^ (n + 1) := by
  classical
  dsimp only
  constructor
  · choose F κ hκ hseries using fun z : ↥G.E =>
      LocalSaddle.conductance_expansion (N.box z.val) A (N.avoids_balls z.val)
    choose p hp using fun z : ↥G.E => (LocalSaddle.canonical_corrector_transport (F z)).1
    obtain ⟨Q, _⟩ := Mass.cluster_mass_expansion P
    exact ⟨F, p, hp, ⟨Q⟩⟩
  intro F p hp Q
  have hzero :
      networkMatrixCoeff G P.D (fun z => saddleLeading z.val)
        (fun z n => capCoeff (F z).data (p z) (hp z) n) 0 =
        groundedLaplacian G P.D (fun z => saddleLeading z.val) := by
    unfold networkMatrixCoeff
    congr 1
    funext z
    dsimp only
    rw [(LocalSaddle.saddle_series_coefficient_formula (F z) (p z) (hp z)).1, mul_one]
  refine ⟨hzero, ?_, fun v => Mass.clusterMassCoeff_zero P Q v, ?_⟩
  · rw [hzero]
    exact (grounded_laplacian_posDef G P.D P.targets_subset P.targets_nonempty
      (fun z => saddleLeading z.val) (saddle_leading_pos G)).2.1
  intro κ hκ n
  let a (j : ℕ) (z : ↥G.E) := saddleLeading z.val * capCoeff (F z).data (p z) (hp z) j
  let g (ε : Ioc (0 : ℝ) 1) (z : ↥G.E) := normalizedConductance L ε (κ ε z)
  have he (z : ↥G.E) : ∃ B η : ℝ, 0 < η ∧
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
      |(g ε - ∑ j ∈ Finset.range (n + 1), (ε : ℝ) ^ j • a j) z| ≤
        B * (ε : ℝ) ^ (n + 1) := by
    obtain ⟨B, η, hη, hb⟩ := LocalSaddle.canonical_conductance_expansion
      (N.box z.val) (F z) (p z) (hp z) A (N.avoids_balls z.val)
      (fun ε => κ ε z) (fun ε => hκ ε z) n
    refine ⟨B, η, hη, fun ε hε => ?_⟩
    simpa only [g, a, normalizedConductance, LocalSaddle.energyScale,
      Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      mul_comm, mul_left_comm, mul_assoc] using hb ε hε
  obtain ⟨BE, ηE, _, hηE, hbE⟩ := coefficient_uniform_remainder
    (fun ε => g ε - ∑ j ∈ Finset.range (n + 1), (ε : ℝ) ^ j • a j) n he
  let M (j : ℕ) (v : {v : ↥G.V // v.val ∉ P.D}) :=
    clusterMassCoeff A P.h (G.vertex_cluster v.val.val v.val.property) Q j
  let m (ε : Ioc (0 : ℝ) 1) (v : {v : ↥G.V // v.val ∉ P.D}) :=
    normalizedClusterMass A P.h (G.vertex_cluster v.val.val v.val.property) ε
  have hm (v : {v : ↥G.V // v.val ∉ P.D}) : ∃ B η : ℝ, 0 < η ∧
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
      |(m ε - ∑ j ∈ Finset.range (n + 1), (ε : ℝ) ^ j • M j) v| ≤
        B * (ε : ℝ) ^ (n + 1) := by
    obtain ⟨B, η, hη, hb⟩ := (Mass.cluster_mass_series P Q v n).1
    refine ⟨B, η, hη, fun ε hε => ?_⟩
    simpa only [m, M, normalizedClusterMass, Pi.sub_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm] using hb ε hε
  obtain ⟨BM, ηM, _, hηM, hbM⟩ := coefficient_uniform_remainder
    (fun ε => m ε - ∑ j ∈ Finset.range (n + 1), (ε : ℝ) ^ j • M j) n hm
  let T := (coefficientWeightMap G P.D).toContinuousLinearMap
  obtain ⟨K, hK, hTK⟩ := T.bound
  refine ⟨K * BE, BM, min ηE ηM, lt_min hηE hηM, fun ε hε => ⟨?_, ?_⟩⟩
  · have hmap :
        groundedLaplacian G P.D (g ε) -
          ∑ j ∈ Finset.range (n + 1), (ε : ℝ) ^ j •
            networkMatrixCoeff G P.D (fun z => saddleLeading z.val)
              (fun z k => capCoeff (F z).data (p z) (hp z) k) j =
        T (g ε - ∑ j ∈ Finset.range (n + 1), (ε : ℝ) ^ j • a j) := by
      rw [map_sub, map_sum]
      simp only [map_smul]
      rfl
    rw [hmap]
    exact (hTK _).trans ((mul_le_mul_of_nonneg_left
      (hbE ε (hε.trans (min_le_left _ _))) hK.le).trans_eq (mul_assoc _ _ _).symm)
  · exact hbM ε (hε.trans (min_le_right _ _))

end

end EyringKramer.Multiwell.Network

end
