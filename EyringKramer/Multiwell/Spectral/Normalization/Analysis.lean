/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.IsNetworkMeanHittingTime
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Spectral.Foundations.MinmaxBridge
public import EyringKramer.Multiwell.Network.Normalization
public import EyringKramer.Multiwell.Foundations.BallUnions
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Spectral.Interfaces.Measures
import EyringKramer.Multiwell.Spectral.Interfaces.Targets
import EyringKramer.Multiwell.Spectral.Normalization.Geometry
import EyringKramer.Multiwell.Spectral.Normalization.MinmaxTransport

/-! # Gibbs measure and energy under a constant potential shift -/

public section

open MeasureTheory

namespace EyringKramer.Multiwell.Spectral.Normalization

/-- Subtracting a constant scales the measure, integrals and both Gibbs energy pairings
by the same exponential factor. -/
theorem shifted_measure_energy {d : ℕ} {U : MorsePotential d} (c : ℝ)
    (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - c) (ε : Noise) :
    EyringKramer.Multiwell.gibbs Uhat.U ε =
        ENNReal.ofReal (Real.exp (c / ε)) • EyringKramer.Multiwell.gibbs U.U ε ∧
      (∀ f : Point d → ℝ,
        (∫ x, f x ∂EyringKramer.Multiwell.gibbs Uhat.U ε) =
          Real.exp (c / ε) * ∫ x, f x ∂EyringKramer.Multiwell.gibbs U.U ε) ∧
      (∀ g k : Point d → Point d,
        gibbsEnergy Uhat.U ε g k = Real.exp (c / ε) * gibbsEnergy U.U ε g k) ∧
      ∀ (S : Set (Point d)) (g k : Point d → Point d),
        gibbsEnergyOn Uhat.U ε S g k =
          Real.exp (c / ε) * gibbsEnergyOn U.U ε S g k := by
  have hshift := Analytic.gibbs_add_const U.U U.smooth (-c) ε
  simp only [neg_neg, ← sub_eq_add_neg, ← hU] at hshift
  refine ⟨hshift.1, ?_, hshift.2.2, ?_⟩
  · intro f
    rw [hshift.1, integral_smul_measure,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
  · intro S g k
    simp only [gibbsEnergyOn, hshift.1, Measure.restrict_smul, integral_smul_measure,
      ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, mul_left_comm (ε : ℝ)]

/-- Subtracting a constant preserves the analytic mean hitting time for the same ball target. -/
theorem shifted_analytic_time {d : ℕ} {U : MorsePotential d} (c : ℝ)
    (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - c)
    (B : Set (Point d)) (hB : IsMinimumBallTarget U B) :
    ∃ hBhat : IsMinimumBallTarget Uhat B, ∀ (ε : Noise) (T : Point d → ℝ),
      IsNetworkMeanHittingTime Uhat hBhat ε T ↔ IsNetworkMeanHittingTime U hB ε T := by
  have hBhat : IsMinimumBallTarget Uhat B := by
    obtain ⟨M, r, hM, hmin, hdisjoint, hBalls⟩ := hB
    refine ⟨M, r, hM, fun m => ⟨?_, (hmin m).2⟩, hdisjoint, hBalls⟩
    rw [hU]
    exact (hmin m).1.sub isLocalMax_const
  refine ⟨hBhat, fun ε T => ?_⟩
  have hgenerator (f : Point d → ℝ) :
      gibbsGenerator Uhat.U ε f = gibbsGenerator U.U ε f := by
    rw [hU]
    simpa only [sub_eq_add_neg] using (Analytic.gibbs_add_const U.U U.smooth (-c) ε).2.1 f
  let solution (V f : Point d → ℝ) : Prop :=
    Continuous f ∧ (∀ x ∈ B, f x = 0) ∧ ContDiffOn ℝ 2 f Bᶜ ∧
      (∀ x ∈ Bᶜ, gibbsGenerator V ε f x = -1) ∧ ∀ x, 0 ≤ f x
  change (solution Uhat.U T ∧ ∀ f, solution Uhat.U f → ∀ x, T x ≤ f x) ↔
    (solution U.U T ∧ ∀ f, solution U.U f → ∀ x, T x ≤ f x)
  simp only [solution, hgenerator]

/-- Subtracting a constant scales ball and cluster masses and preserves normalized masses. -/
theorem shifted_mass {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} (c : ℝ)
    (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - c)
    (Lhat : CommonHeight Uhat) (hL : Lhat.H = L.H - c)
    (A : MinimumBalls L) (Ahat : MinimumBalls Lhat) (em : ↥A.minima ≃ ↥Ahat.minima)
    (hm : ∀ m, (em m).val = m.val) (hr : ∀ m, Ahat.radius (em m) = A.radius m)
    (ε : Noise) :
    (∀ m, EyringKramer.Multiwell.gibbs Uhat.U ε (Ahat.ball (em m)) =
      ENNReal.ofReal (Real.exp (c / ε)) *
        EyringKramer.Multiwell.gibbs U.U ε (A.ball m)) ∧
      ∀ (v : Set (Point d)) (hv : IsCluster L v) (hvhat : IsCluster Lhat v),
        clusterMass Ahat hvhat ε = Real.exp (c / ε) * clusterMass A hv ε ∧
          EyringKramer.Multiwell.Network.normalizedClusterMass Ahat 0 hvhat ε =
            EyringKramer.Multiwell.Network.normalizedClusterMass A c hv ε := by
  classical
  have hmeasure := (shifted_measure_energy c Uhat hU ε).1
  have hballs (v : Set (Point d)) : Ahat.clusterBalls v = A.clusterBalls v := by
    have hshift := ((shifted_clusters_targets c Uhat hU Lhat hL).2.2
      A Ahat em hm hr {v}).1
    rw [(Interfaces.targetSet_eq_clusterBalls Ahat {v}).1,
      (Interfaces.targetSet_eq_clusterBalls A {v}).1] at hshift
    simpa only [Finset.set_biUnion_singleton] using hshift
  constructor
  · intro m
    have hball : Ahat.ball (em m) = A.ball m := by
      simp only [MinimumBalls.ball, hm m, hr m]
    rw [hball, hmeasure, smul_apply, smul_eq_mul]
  · intro v hv hvhat
    have hmass : clusterMass Ahat hvhat ε = Real.exp (c / ε) * clusterMass A hv ε := by
      rw [(Interfaces.clusterMass_eq_gibbs Ahat v hvhat ε).1,
        (Interfaces.clusterMass_eq_gibbs A v hv ε).1, hballs, hmeasure,
        smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    refine ⟨hmass, ?_⟩
    rw [Network.normalizedClusterMass, Network.normalizedClusterMass, hmass]
    simp only [neg_zero, zero_div, Real.exp_zero, mul_one, neg_div, Real.exp_neg]
    rw [div_mul_eq_div_mul_one_div, div_inv_eq_mul, mul_div_assoc,
      mul_comm (Real.exp _), one_mul]

/-- A constant potential shift preserves representatives, Dirichlet gradients, Rayleigh
quotients, subspace dimensions and every continuum min–max value. -/
theorem shifted_minmax {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} (c : ℝ)
    (Uhat : MorsePotential d) (hU : Uhat.U = fun x => U.U x - c)
    (Lhat : CommonHeight Uhat) (hL : Lhat.H = L.H - c)
    (A : MinimumBalls L) (Ahat : MinimumBalls Lhat) (em : ↥A.minima ≃ ↥Ahat.minima)
    (hm : ∀ m, (em m).val = m.val) (hr : ∀ m, Ahat.radius (em m) = A.radius m)
    (D : Finset (Set (Point d))) (ε : Noise) :
    ∃ (ef : ScalarL2 U ε ≃ₗ[ℝ] ScalarL2 Uhat ε)
      (eg : VectorL2 U ε ≃ₗ[ℝ] VectorL2 Uhat ε),
      (∀ f, (fun x => ef f x) =ᵐ[volume] (fun x => f x)) ∧
      (∀ g, (fun x => eg g x) =ᵐ[volume] (fun x => g x)) ∧
      (∀ f g, DirichletGradient Uhat ε (targetSet Ahat D) (ef f) (eg g) ↔
        DirichletGradient U ε (targetSet A D) f g) ∧
      (∀ f g, rayleighValue Uhat ε (ef f) (eg g) = rayleighValue U ε f g) ∧
      (∀ W : Submodule ℝ (ScalarL2 U ε),
        Module.finrank ℝ (W.map ef.toLinearMap) = Module.finrank ℝ W) ∧
      ∀ k : ℕ+, minmaxValue Ahat D ε k = minmaxValue A D ε k := by
  exact exists_minmax_transport A Ahat D ε (Real.exp (c / ε)) (Real.exp_pos _)
    (shifted_measure_energy c Uhat hU ε).1
    (((shifted_clusters_targets c Uhat hU Lhat hL).2.2 A Ahat em hm hr D).1)

end EyringKramer.Multiwell.Spectral.Normalization
