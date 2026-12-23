/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Foundations.BallData
public import EyringKramer.Multiwell.Foundations.Gibbs
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Order.Compact

/-! # Exact Gibbs mass of an original minimum ball -/

public section

open MeasureTheory
open scoped ENNReal

namespace EyringKramer.Multiwell.Hierarchy

/-- Each original minimum ball has positive finite Gibbs mass, and an a.e. constant on
that ball has squared integral equal to its squared value times the exact ball mass. -/
theorem minimum_ball_weighted_mass {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (m : Minimum U) (ε : Spectral.Noise) :
    let K := Metric.closedBall m.val (A.radius m)
    let μ := EyringKramer.Multiwell.gibbs U.U ε
    IsCompact K ∧ MeasurableSet K ∧
      0 < (volume : Measure (Spectral.Point d)) K ∧
      (volume : Measure (Spectral.Point d)) K < ∞ ∧
      IntegrableOn (EyringKramer.Multiwell.gibbsDensity U.U ε) K ∧
      (∃ c > (0 : ℝ), ∀ x ∈ K, c ≤ EyringKramer.Multiwell.gibbsDensity U.U ε x) ∧
      0 < μ K ∧ μ K < ∞ ∧ minimumBallMass A m ε = (μ K).toReal ∧
      ∀ (f : Spectral.Point d → ℝ) (a : ℝ),
        f =ᵐ[μ.restrict K] (fun _ => a) →
        (∫ x in K, |f x| ^ 2 ∂μ) = |a| ^ 2 * minimumBallMass A m ε := by
  let K := Metric.closedBall m.val (A.radius m)
  let μ := EyringKramer.Multiwell.gibbs U.U ε
  have hK : IsCompact K := isCompact_closedBall _ _
  have hvol : 0 < (volume : Measure (Spectral.Point d)) K :=
    Metric.measure_closedBall_pos volume m.val (A.radius_pos m)
  have hcont := continuous_gibbsDensity U.smooth.continuous ε
  have hint : IntegrableOn (gibbsDensity U.U ε) K :=
    hcont.continuousOn.integrableOn_compact hK
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn
    ⟨m.val, Metric.mem_closedBall_self (A.radius_pos m).le⟩ hcont.continuousOn
  have hlower : ∃ c > (0 : ℝ), ∀ x ∈ K, c ≤ gibbsDensity U.U ε x :=
    ⟨gibbsDensity U.U ε x₀, gibbsDensity_pos U.U ε x₀, hmin⟩
  have hpos : 0 < μ K := by
    apply pos_iff_ne_zero.mpr
    intro hzero
    exact hvol.ne' (volume_absolutelyContinuous_gibbs U.smooth.continuous.measurable ε hzero)
  let : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have hfinite : μ K < ∞ := hK.measure_lt_top
  have hmass : minimumBallMass A m ε = (μ K).toReal := by
    rw [minimumBallMass_eq_integral]
    change (∫ x in K, gibbsDensity U.U ε x) = (gibbs U.U ε K).toReal
    rw [gibbs_eq_withDensity, withDensity_apply _ hK.measurableSet]
    exact integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le) hint.aestronglyMeasurable
  refine ⟨hK, hK.measurableSet, hvol, hK.measure_lt_top, hint, hlower,
    hpos, hfinite, hmass, ?_⟩
  intro f a hfa
  calc
    (∫ x in K, |f x| ^ 2 ∂μ) = ∫ _ in K, |a| ^ 2 ∂μ :=
      integral_congr_ae (hfa.fun_comp fun t => |t| ^ 2)
    _ = |a| ^ 2 * minimumBallMass A m ε := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, hmass, mul_comm]

end EyringKramer.Multiwell.Hierarchy
