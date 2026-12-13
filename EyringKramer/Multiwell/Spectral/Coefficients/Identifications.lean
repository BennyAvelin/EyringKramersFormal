/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.LaplaceTerm
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassCoeff
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassFirst
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.SaddleCorrection
public import EyringKramer.Frozen.Defs.Multiwell.SaddleLeading
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DepthCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PathCondition
public import EyringKramer.Multiwell.Network.Normalization
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Spectral.Network.DataObjects

import EyringKramer.Multiwell.LocalSaddle.EnergySeries
import EyringKramer.Multiwell.LocalSaddle.FirstLocalCoefficients
import EyringKramer.Multiwell.LocalSaddle.FrameTransport
import EyringKramer.Multiwell.Mass.MinimumCoefficients
import EyringKramer.Multiwell.Network.LeadingWeights
import EyringKramer.Multiwell.Spectral.Coefficients.Objects
import EyringKramer.Multiwell.Spectral.Coefficients.Witnesses
import EyringKramer.Multiwell.Spectral.Foundations.Indexing
import EyringKramer.Multiwell.Spectral.Network.GeneralizedMinmax

/-! # Identification of local spectral coefficients -/

public section

namespace EyringKramer.Multiwell.Spectral

set_option linter.unusedVariables false in
/-- The zeroth capacity coefficient is one and the first is the Laplace term minus the saddle
correction. Each normalized edge conductance has a full expansion that uniquely determines
its capacity coefficients. -/
theorem saddle_coefficient_identification {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ)
    (N : SaddleNeighborhoods A h) (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (F : ∀ e : ↥G.E, SaddleFrame e.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ e, IsCorrectorSeq (F e).data (p e)) :
    (∀ e : ↥G.E, capCoeff (F e).data (p e) (hp e) 0 = 1 ∧
      capCoeff (F e).data (p e) (hp e) 1 =
        laplaceTerm U.U U.smooth e.val.val e.val.precision⁻¹ -
          saddleCorrection (F e) (p e) (hp e)) ∧
    (∀ e : ↥G.E, (∀ K : ℕ, ∃ B ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
      |Network.normalizedConductance L ε (κ ε e) - ∑ n ∈ Finset.range (K + 1),
        saddleLeading e.val * capCoeff (F e).data (p e) (hp e) n * (ε : ℝ) ^ n| ≤
          B * (ε : ℝ) ^ (K + 1))) ∧
    ∀ (b : ↥G.E → ℕ → ℝ),
      (∀ e : ↥G.E, (∀ K : ℕ, ∃ B ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
        |Network.normalizedConductance L ε (κ ε e) - ∑ n ∈ Finset.range (K + 1),
          saddleLeading e.val * b e n * (ε : ℝ) ^ n| ≤ B * (ε : ℝ) ^ (K + 1))) →
      ∀ e n, b e n = capCoeff (F e).data (p e) (hp e) n := by
  have hexp (e : ↥G.E) (K : ℕ) :
      ∃ B ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
        |Network.normalizedConductance L ε (κ ε e) - ∑ n ∈ Finset.range (K + 1),
          saddleLeading e.val * capCoeff (F e).data (p e) (hp e) n * (ε : ℝ) ^ n| ≤
            B * (ε : ℝ) ^ (K + 1) := by
    have hseries := LocalSaddle.canonical_conductance_expansion (N.box e.val) (F e) (p e) (hp e)
      A (N.avoids_balls e.val) (fun ε => κ ε e) (fun ε => hκ ε e) K
    simpa only [Network.normalizedConductance, LocalSaddle.energyScale, Finset.mul_sum,
      ← mul_assoc] using hseries
  refine ⟨fun e => ⟨(LocalSaddle.saddle_series_coefficient_formula (F e) (p e) (hp e)).1,
    (LocalSaddle.first_saddle_coefficient (F e) (p e) (hp e)).1⟩, hexp, ?_⟩
  intro b hb e n
  have heq := asymptotic_coefficients_unique 1 zero_lt_one
    (fun ε => Network.normalizedConductance L ε (κ ε e))
    (fun j => saddleLeading e.val * b e j)
    (fun j => saddleLeading e.val * capCoeff (F e).data (p e) (hp e) j) (hb e) (hexp e) n
  exact mul_left_cancel₀ (Network.saddle_leading_pos G e).ne' heq

set_option linter.unusedVariables false in
open Classical in
/-- The cluster mass coefficients sum the Gaussian weights of the minima at height `h`.
Every coefficient vanishes on a relay vertex. -/
theorem mass_coefficient_identification {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (hslow : (slowVertices G A D h).Nonempty)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef) :
    (∀ (v : FreeVertex G D) (n : ℕ),
      clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n =
        (∑ m ∈ Finset.univ.filter (fun m : ↥A.minima => m.val ∈ v.val.val ∧ U.U m.val = h),
          minimumMassLeading A m * gaussMean (hessianMatrix U.U U.smooth m.val) (Q m)
            (weightPoly (jet U.U U.smooth m.val) (2 * n)))) ∧
    ∀ (v : RelayVertex G A D h) (n : ℕ),
      clusterMassCoeff A h (G.vertex_cluster v.val.val.val v.val.val.property) Q n = 0 := by
  constructor
  · intro v n
    simp only [clusterMassCoeff, Mass.minimum_massCoeff_eq_gaussMean]
  · intro v n
    have hnotSlow := (mem_relayVertices_iff G A D h v.val).mp v.property
    unfold clusterMassCoeff
    apply Finset.sum_eq_zero
    intro m hm
    exact (hnotSlow (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, m, (Finset.mem_filter.mp hm).2⟩)).elim

set_option linter.unusedVariables false in
open Classical in
/-- At a slow vertex the leading mass is positive, and the first relative and absolute
mass coefficients are given by the weighted Laplace correction. -/
theorem first_mass_identification {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef) :
    ∀ v : SlowVertex G A D h,
      0 < clusterMassLeading A h (G.vertex_cluster v.val.val.val v.val.val.property) ∧
      clusterMassFirst A h (G.vertex_cluster v.val.val.val v.val.val.property) Q =
        (∑ m ∈ Finset.univ.filter (fun m : ↥A.minima =>
            m.val ∈ v.val.val.val ∧ U.U m.val = h),
          minimumMassLeading A m *
            laplaceTerm U.U U.smooth m.val (hessianMatrix U.U U.smooth m.val)⁻¹) /
          clusterMassLeading A h (G.vertex_cluster v.val.val.val v.val.val.property) ∧
      clusterMassCoeff A h (G.vertex_cluster v.val.val.val v.val.val.property) Q 1 =
        clusterMassLeading A h (G.vertex_cluster v.val.val.val v.val.val.property) *
          ((∑ m ∈ Finset.univ.filter (fun m : ↥A.minima =>
              m.val ∈ v.val.val.val ∧ U.U m.val = h),
            minimumMassLeading A m *
              laplaceTerm U.U U.smooth m.val (hessianMatrix U.U U.smooth m.val)⁻¹) /
            clusterMassLeading A h (G.vertex_cluster v.val.val.val v.val.val.property)) := by
  obtain ⟨_, _, _, hpos, hfirst⟩ := leading_factors_eq G A D h Q
  intro v
  refine ⟨hpos v, hfirst v, ?_⟩
  rw [← hfirst v, clusterMassFirst, ite_eq_left (hpos v), mul_div_cancel₀ _ (hpos v).ne']

open Classical in
/-- The normalized conductance expansion has a common remainder bound over all edges. -/
theorem conductance_expansion_uniform {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ)
    (N : SaddleNeighborhoods A h) (κ : Noise → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (F : ∀ e : ↥G.E, SaddleFrame e.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ e, IsCorrectorSeq (F e).data (p e)) :
    (∀ e, capCoeff (F e).data (p e) (hp e) 0 = 1) ∧
    ∀ K : ℕ, ∃ B ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ → ∀ e,
      |Network.normalizedConductance L ε (κ ε e) - saddleLeading e.val *
        ∑ n ∈ Finset.range (K + 1), capCoeff (F e).data (p e) (hp e) n * (ε : ℝ) ^ n| ≤
          B * (ε : ℝ) ^ (K + 1) := by
  obtain ⟨hcoeff, hseries, _⟩ := saddle_coefficient_identification G A D h N κ hκ F p hp
  refine ⟨fun e => (hcoeff e).1, fun K => ?_⟩
  choose B η hη hrem using fun e => hseries e K
  obtain ⟨C, hC⟩ := Finite.exists_le B
  obtain ⟨ε₀, hε₀⟩ := Finite.exists_ge fun e => (⟨η e, hη e⟩ : Set.Ioi (0 : ℝ))
  refine ⟨C, ε₀, ε₀.property, fun ε hε e => ?_⟩
  have hr := hrem e ε (hε.trans (hε₀ e))
  simpa only [Finset.mul_sum, mul_assoc] using
    hr.trans (mul_le_mul_of_nonneg_right (hC e) (pow_nonneg ε.property.1.le _))

set_option linter.unusedVariables false in
open Classical in
/-- One fixed family identifies all local spectral coefficients and expands every
characterized edge conductance uniformly over the finite graph. -/
theorem coefficient_interface {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d))) (h : ℝ)
    (hh : h < L.H) (hD : D ⊆ G.V) (hne : D.Nonempty) (hdepth : DepthCondition G A D h)
    (hpath : PathCondition G A D hD hne h) (N : SaddleNeighborhoods A h) :
    ∃ (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
      (F : ∀ e : ↥G.E, SaddleFrame e.val) (p : ↥G.E → ℕ → MvPolynomial (Fin d) ℝ)
      (hp : ∀ e, IsCorrectorSeq (F e).data (p e)),
      (∀ e : ↥G.E, saddleLeading e.val = (2 * Real.pi) ^ ((d : ℝ) / 2) * e.val.lam /
        (2 * Real.pi * Real.sqrt |(hessianMatrix U.U U.smooth e.val.val).det|)) ∧
      (∀ v : FreeVertex G D,
        clusterMassLeading A h (G.vertex_cluster v.val.val v.val.property) =
          ∑ m ∈ Finset.univ.filter (fun m : ↥A.minima => m.val ∈ v.val.val ∧ U.U m.val = h),
            ((2 * Real.pi) ^ ((d : ℝ) / 2) /
              Real.sqrt (hessianMatrix U.U U.smooth m.val).det)) ∧
      (∀ n, Network.networkMatrixCoeff G D (fun e : ↥G.E => saddleLeading e.val)
        (fun e n => capCoeff (F e).data (p e) (hp e) n) n =
          groundedLaplacian G D
            (fun e => saddleLeading e.val * capCoeff (F e).data (p e) (hp e) n)) ∧
      (∀ n, massCoefficientMatrix G A D h Q n = Matrix.diagonal (fun v : FreeVertex G D =>
        clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n)) ∧
      (∀ e, capCoeff (F e).data (p e) (hp e) 0 = 1 ∧
        capCoeff (F e).data (p e) (hp e) 1 =
          laplaceTerm U.U U.smooth e.val.val e.val.precision⁻¹ -
            saddleCorrection (F e) (p e) (hp e)) ∧
      ((slowVertices G A D h).Nonempty →
        (∀ v : FreeVertex G D, ∀ n,
          clusterMassCoeff A h (G.vertex_cluster v.val.val v.val.property) Q n =
            (∑ m ∈ Finset.univ.filter (fun m : ↥A.minima => m.val ∈ v.val.val ∧ U.U m.val = h),
              minimumMassLeading A m * gaussMean (hessianMatrix U.U U.smooth m.val) (Q m)
                (weightPoly (jet U.U U.smooth m.val) (2 * n)))) ∧
        (∀ v : SlowVertex G A D h,
          clusterMassFirst A h (G.vertex_cluster v.val.val.val v.val.val.property) Q =
            (∑ m ∈ Finset.univ.filter (fun m : ↥A.minima =>
                m.val ∈ v.val.val.val ∧ U.U m.val = h),
              minimumMassLeading A m *
                laplaceTerm U.U U.smooth m.val (hessianMatrix U.U U.smooth m.val)⁻¹) /
              clusterMassLeading A h (G.vertex_cluster v.val.val.val v.val.val.property))) ∧
      ∀ (κ : Noise → ↥G.E → ℝ),
        (∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) →
        ∀ K : ℕ, ∃ B ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Noise, (ε : ℝ) ≤ ε₀ → ∀ e,
          |Network.normalizedConductance L ε (κ ε e) - saddleLeading e.val *
            ∑ n ∈ Finset.range (K + 1), capCoeff (F e).data (p e) (hp e) n * (ε : ℝ) ^ n| ≤
              B * (ε : ℝ) ^ (K + 1) := by
  obtain ⟨Q, _⟩ := hessian_witnesses A
  obtain ⟨F, κ₀, hκ₀, _⟩ := frame_witnesses A h N
  obtain ⟨p, hp, _⟩ := corrector_witnesses F
  have hlead := leading_coefficient_identification G A D h
  have hsaddle := saddle_coefficient_identification G A D h N
    (fun ε e => κ₀ ε e.val) (fun ε e => hκ₀ ε e.val)
    (fun e => F e.val) (fun e => p e.val) (fun e => hp e.val)
  refine ⟨Q, (fun e => F e.val), (fun e => p e.val), (fun e => hp e.val),
    hlead.1, hlead.2, (fun _ => rfl), (fun _ => rfl), hsaddle.1, ?_, ?_⟩
  · intro hslow
    exact ⟨(mass_coefficient_identification G A D h hh hD hne hdepth hslow Q).1,
      fun v => (first_mass_identification G A D h hh hD hne hdepth Q v).2.1⟩
  · intro κ hκ
    exact (conductance_expansion_uniform G A D h N κ hκ
      (fun e => F e.val) (fun e => p e.val) (fun e => hp e.val)).2

end EyringKramer.Multiwell.Spectral

end
