/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.Integrals
public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Frozen.Defs.TimeCoeff
import EyringKramer.Examples.Quartic.Admissibility
import EyringKramer.Examples.Quartic.ExactCoordinates
import EyringKramer.Examples.Quartic.TimeConvolution
import EyringKramer.Frozen.Thm.MeanHittingTimeExistsUnique
import EyringKramer.Time.MeanTime
import TauCeti.Analysis.Asymptotics.Expansion.Basic

/-!
# The quartic mean-time recurrence coefficients

Uniqueness of asymptotic expansions identifies the mean-time recurrence coefficients
with `convolutionCoefficient` for every corrector sequence.
-/

public noncomputable section

open Asymptotics Filter Set Topology

namespace EyringKramer.Quartic

private theorem ekTime_eq_quartic (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) (ε : Ioc (0 : ℝ) 1) :
    ekTime V ε = Real.sqrt 2 * Real.pi * Real.exp (1 / (4 * ε)) := by
  obtain ⟨_, _, hHa, _, hHz, hUa, _, hUz, _⟩ := small_terminals.2 V hU hA
  rw [ekTime, (exact_saddle_data V hU hA).1, hHa, hHz, hUa, hUz]
  norm_num [Matrix.det_diagonal, Fin.prod_univ_two]
  have hPrefactor : 2 * Real.pi * (Real.sqrt 2)⁻¹ = Real.sqrt 2 * Real.pi := calc
    _ = (2 / Real.sqrt 2) * Real.pi := by ring
    _ = _ := by rw [Real.div_sqrt]
  have hBarrier : (1 / 4 : ℝ) / (ε : ℝ) = (ε : ℝ)⁻¹ * (1 / 4) := by ring
  rw [hPrefactor, hBarrier]

private theorem hasAsymptoticExpansion_of_remainder {a : ℕ → ℝ} {f : ℝ → ℝ}
    (h : ∀ n : ℕ, ∃ C δ : ℝ, 0 < δ ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ε ≤ δ →
        |f ε - ∑ k ∈ Finset.range (n + 1), a k * ε ^ k| ≤ C * ε ^ (n + 1)) :
    HasAsymptoticExpansion (𝓝[>] (0 : ℝ)) (fun k ε => ε ^ k) a f := by
  have hlimit : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hscale := isAsymptoticScale_pow hlimit
  apply hscale.hasAsymptoticExpansion_iff_isLittleO.mpr
  intro n
  obtain ⟨C, δ, hδ, hN⟩ := h n
  have hO : (fun ε : ℝ => f ε - ∑ k ∈ Finset.range (n + 1), ε ^ k • a k)
      =O[𝓝[>] (0 : ℝ)] fun ε => ε ^ (n + 1) := by
    refine IsBigO.of_bound C ?_
    rw [← nhdsWithin_Ioc_eq_nhdsGT (lt_min zero_lt_one hδ)]
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ∈ Ioc (0 : ℝ) (min 1 δ))
    have hε₁ : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
    simpa only [smul_eq_mul, mul_comm (ε ^ _), Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hε.1.le _)] using hN ε hε₁ (hε.2.trans (min_le_right _ _))
  exact hO.trans_isLittleO (hscale.isLittleO n)

/-- For every corrector sequence of the quartic double well with left minimum `mA`,
the mean-time coefficients equal `convolutionCoefficient` and dominate the nonnegative
coefficients `factorialCoefficient`. -/
theorem recurrence_coefficients_eq_convolution (V : EKPotential 2)
    (hU : V.U = quarticPotential) (hA : V.mA = !₂[-1, 0]) :
    ∃ (hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef)
      (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p), ∀ n : ℕ,
        timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
            (jet V.U V.isEKPotential.smooth V.mA))
          (capCoeff (saddleCorrectorData V hS) p hp) n = convolutionCoefficient n ∧
        factorialCoefficient n ≤
          timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
              (jet V.U V.isEKPotential.smooth V.mA))
            (capCoeff (saddleCorrectorData V hS) p hp) n ∧
        0 ≤ factorialCoefficient n := by
  obtain ⟨hCoeff, rQuartic, hrQuartic, hQuartic⟩ := mean_time_convolution V hU hA
  obtain ⟨_, _, _, _, _, _, _, _, rBall, hrBall, hBall, _, _, hTerminals⟩ :=
    small_terminals.2 V hU hA
  let ρ := min rBall rQuartic / 2
  have hmin : 0 < min rBall rQuartic := lt_min hrBall hrQuartic
  have hρ : ρ < min rBall rQuartic := half_lt_self hmin
  obtain ⟨Tm, hTA, hTB⟩ := hTerminals ρ
    ⟨half_pos hmin, hρ.trans_le (min_le_left _ _)⟩
  have hρQuartic : ρ < rQuartic := hρ.trans_le (min_le_right _ _)
  have hQuartic' := hQuartic Tm (hTA ▸ Metric.closedBall_subset_ball hρQuartic)
    (hTB ▸ Metric.closedBall_subset_ball hρQuartic)
  have hmA : V.mA ∈ wellA V := hBall (Metric.mem_closedBall_self hrBall.le)
  obtain ⟨rTime, hrTime, hTime⟩ :=
    Time.mean_time_small_balls V Tm isCompact_singleton (singleton_subset_iff.mpr hmA)
  let Ba : MassBall V := ⟨min rBall rTime, lt_min hrBall hrTime,
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hBall⟩
  obtain ⟨hS, hHa, hRecurrence⟩ := (hTime Ba (min_le_right _ _)).1.2.2
  refine ⟨hS, hHa, fun p hp n => ?_⟩
  let a := timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
      (jet V.U V.isEKPotential.smooth V.mA)) (capCoeff (saddleCorrectorData V hS) p hp)
  let T (ε : Ioc (0 : ℝ) 1) := (meanHittingTime_existsUnique V Tm ε).exists.choose
  have hT (ε : Ioc (0 : ℝ) 1) : IsMeanHittingTime Tm ε (T ε) :=
    (meanHittingTime_existsUnique V Tm ε).exists.choose_spec
  let f (ε : ℝ) :=
    if hε : ε ∈ Ioc (0 : ℝ) 1 then T ⟨ε, hε⟩ V.mA / ekTime V ⟨ε, hε⟩ else 0
  have hf (ε : Ioc (0 : ℝ) 1) : f ε = T ε V.mA / ekTime V ε := dite_eq_left ε.property
  have ha := hasAsymptoticExpansion_of_remainder (a := a) (f := f) fun N => by
    obtain ⟨C, δ, _, hδ, hN⟩ := hRecurrence N
    refine ⟨C, δ, hδ, fun ε hε hεδ => ?_⟩
    rw [hf ⟨ε, hε⟩]
    exact hN p hp ⟨ε, hε⟩ hεδ (T ⟨ε, hε⟩) (hT _) V.mA (mem_singleton _)
  have hc := hasAsymptoticExpansion_of_remainder (a := convolutionCoefficient) (f := f)
    fun N => by
      obtain ⟨C, δ, _, hδ, hN⟩ := hQuartic' N
      refine ⟨C, δ, hδ, fun ε hε hεδ => ?_⟩
      rw [hf ⟨ε, hε⟩, ekTime_eq_quartic V hU hA]
      exact hN ⟨ε, hε⟩ hεδ (T ⟨ε, hε⟩) (hT _)
  have hlimit : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hscale := isAsymptoticScale_pow hlimit
  have hab : a = convolutionCoefficient := ha.unique hscale (fun k => by
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact pow_ne_zero k hε.ne') hc
  have hn := congrFun hab n
  refine ⟨hn, ?_, (hCoeff n).1.le⟩
  change factorialCoefficient n ≤ a n
  rw [hn]
  exact (hCoeff n).2

end EyringKramer.Quartic

end
