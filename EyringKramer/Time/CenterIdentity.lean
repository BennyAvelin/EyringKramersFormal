/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import EyringKramer.Localization.MassLocalization
import EyringKramer.Localization.RelativeFlatness
import EyringKramer.Poisson.Flux
import EyringKramer.Poisson.Poisson
import EyringKramer.Setting.Assumptions
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr

/-!
# Capacity averaging at the starting minimum

Construct a boundary measure of total mass `capacity Tm ε` whose integral of the
mean hitting time equals the committor mass. Compare both integrals with their
local approximations at the starting minimum for sufficiently small mass balls.
-/

public section

open Filter MeasureTheory Set Topology
open scoped Laplacian RealInnerProductSpace

namespace EyringKramer.Time

/-- The boundary average of the mean hitting time is the committor mass. The average differs
from the center time times capacity, and the committor mass differs from the well mass, by
exponentially small relative errors. -/
theorem mean_time_center_averaging {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    ∃ r₀ > 0, ∀ Ba : MassBall V, Ba.r ≤ r₀ → ∃ C > 0, ∃ c > 0, ∃ c' > 0, ∃ ε₀ > 0,
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ T : EuclideanSpace ℝ (Fin d) → ℝ,
        IsMeanHittingTime Tm ε T → ∃ h : C(EuclideanSpace ℝ (Fin d), ℝ),
          ∃ g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
            ∃ η : Measure (EuclideanSpace ℝ (Fin d)),
              IsCommittor Tm ε h g ∧ IsFiniteMeasure η ∧ η (frontier Tm.A)ᶜ = 0 ∧
              η (frontier Tm.A) = capacity Tm ε ∧ (∫ x, T x ∂η) = ∫ x, h x ∂gibbs V ε ∧
              |(∫ x, T x ∂η) / (T V.mA * (capacity Tm ε).toReal) - 1| ≤
                C * Real.exp (-c / (ε : ℝ)) ∧
              |(∫ x, h x ∂gibbs V ε) / wellMass Ba ε - 1| ≤ C * Real.exp (-c' / (ε : ℝ)) := by
  obtain ⟨⟨Da, hDa, hA⟩, ⟨Db, _, hB⟩, hAB, hmA, hWellA, _⟩ := terminals_assumptions Tm
  have hCompactA : IsCompact Tm.A := hA ▸ hDa.2.2.1.isCompact_closure
  have hFrontierA : frontier Tm.A ⊆ Tm.A := hCompactA.isClosed.frontier_subset
  have hmAOutside : V.mA ∈ Tm.Bᶜ := disjoint_left.mp hAB (interior_subset hmA)
  have hOpenB : IsOpen Tm.Bᶜ := (hB ▸ isClosed_closure (s := Db)).isOpen_compl
  obtain ⟨Cf, hCf, cf, hcf, εf, hεf, hflat⟩ :=
    Localization.mean_hitting_time_relative_flatness V Tm Tm.A hCompactA hWellA
  obtain ⟨r₀, hr₀, hlocal⟩ := Localization.committor_mass_localization V Tm
  refine ⟨r₀, hr₀, fun Ba hBa => ?_⟩
  obtain ⟨Cm, hCm, cm, hcm, εm, hεm, hmass⟩ := hlocal Ba hBa
  -- Below this cutoff the localized committor mass is strictly positive.
  have hdecay : Tendsto (fun e : ℝ => Cm * Real.exp (-cm / e)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_inv_nhdsGT_zero.const_mul_atTop hcm)).const_mul Cm
  obtain ⟨εs, hεs, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hdecay.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max Cf Cm, hCf.trans_le (le_max_left _ _), cf, hcf, cm, hcm,
    min εf (min εm εs), lt_min hεf (lt_min hεm hεs), fun ε hε T hT => ?_⟩
  have hεms : (ε : ℝ) ≤ min εm εs := hε.trans (min_le_right _ _)
  obtain ⟨h, S, g, k, hh, _, _, hWeak, _, hS, _⟩ :=
    (Poisson.poisson_variational_and_averaging V Tm).1 ε
  have hTS : T = ⇑S := le_antisymm (hT.2 S hS.1) (hS.2 T hT.1)
  subst T
  obtain ⟨η, hη, hOutside, hCap, hAverage⟩ := Poisson.capacity_averaging V Tm ε h g hh S k hWeak
  have hCenter : 0 < S V.mA := by
    obtain ⟨_, _, hSmooth, hEquation, hNonneg⟩ := hS.1
    by_contra! hle
    have hmin : IsLocalMin (⇑S) V.mA :=
      Eventually.of_forall fun x => hle.trans (hNonneg x)
    have hlap := TauCeti.laplacian_nonneg_of_isLocalMin
      (hSmooth.contDiffAt (hOpenB.mem_nhds hmAOutside)) hmin
    have hEq := hEquation V.mA hmAOutside
    rw [TauCeti.gradient_eq_zero_iff.mpr hmin.fderiv_eq_zero, inner_zero_right,
      sub_zero] at hEq
    exact (not_lt_of_ge (mul_nonneg ε.property.1.le hlap)) (hEq.trans_lt neg_one_lt_zero)
  have hWellMass : 0 < wellMass Ba ε := by
    let : NeZero (volume.restrict (Metric.ball V.mA Ba.r)) :=
      ⟨fun hzero => (Metric.measure_ball_pos volume V.mA Ba.r_pos).ne'
        (Measure.restrict_eq_zero.mp hzero)⟩
    apply integral_exp_pos
    exact ((continuous_gibbsDensity V ε).continuousOn.integrableOn_compact
      (isCompact_closedBall V.mA Ba.r)).mono_set Metric.ball_subset_closedBall
  have hMass := hmass ε h g hh (hεms.trans (min_le_left _ _))
  have hGibbs : 0 < ∫ x, h x ∂gibbs V ε := by
    have hlt : Cm * Real.exp (-cm / (ε : ℝ)) < 1 :=
      hsmall ⟨ε.property.1, hεms.trans (min_le_right _ _)⟩
    apply (div_pos_iff_of_pos_right (a := ∫ x, h x ∂gibbs V ε) hWellMass).mp
    linarith only [(abs_le.mp hMass).1, hlt]
  have hTotal : η univ = capacity Tm ε := by
    rw [← measure_add_measure_compl isClosed_frontier.measurableSet, hOutside, add_zero, hCap]
  have hCapacity : 0 < (capacity Tm ε).toReal := by
    rw [← hTotal]
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    intro hzero
    rw [← hAverage, Measure.measure_univ_eq_zero.mp hzero, integral_zero_measure] at hGibbs
    exact (lt_irrefl 0) hGibbs
  refine ⟨h, g, η, hh, hη, hOutside, hCap, hAverage, ?_,
    hMass.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)⟩
  have hAE : ∀ᵐ x ∂η, x ∈ frontier Tm.A := ae_iff.mpr hOutside
  have hInt : Integrable (⇑S) η := by
    rw [← Measure.restrict_eq_self_of_ae_mem hAE]
    exact S.continuous.continuousOn.integrableOn_compact
      (hCompactA.of_isClosed_subset isClosed_frontier hFrontierA)
  have hBound := norm_integral_le_of_norm_le_const (f := fun x => S x / S V.mA - 1)
    (hAE.mono fun x hx => by
      rw [Real.norm_eq_abs]
      exact hflat ε S hS (hε.trans (min_le_left _ _)) x (hFrontierA hx))
  rw [integral_sub (hInt.div_const _) (integrable_const _), integral_div, integral_const,
    smul_eq_mul, mul_one, Real.norm_eq_abs, measureReal_def, hTotal] at hBound
  rw [div_mul_eq_div_div, div_sub_one hCapacity.ne', abs_div, abs_of_pos hCapacity]
  exact ((div_le_iff₀ hCapacity).mpr hBound).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

end EyringKramer.Time

end
