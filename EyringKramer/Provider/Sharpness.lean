/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Capacity
public import EyringKramer.Frozen.Defs.WeightedDist
public import EyringKramer.Frozen.Defs.MinCut
public import EyringKramer.Frozen.Defs.IsMeanHittingTime
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Frozen.Defs.CapCoeff
import EyringKramer.Examples.Sharpness.Correctors
import EyringKramer.Examples.Sharpness.Geometry
import EyringKramer.Examples.Sharpness.MeanTime
import EyringKramer.Examples.Sharpness.Minima
import EyringKramer.Examples.Sharpness.SaddleJets
import EyringKramer.Examples.Sharpness.SecondCoefficient
import EyringKramer.Examples.Sharpness.Terminals

/-!
# Sharp first- and second-order corrections

A coupled double well gives nonzero linear corrections to geometric capacity and the
leading mean hitting time, together with explicit second-order coefficients.
-/

public section

open Set Matrix MvPolynomial

namespace EyringKramer.Provider

open Sharpness

/-- There exists a two-dimensional double well with exactly quadratic minima and saddle
Hessian `diag(-a, b)`. For sufficiently small terminals, capacity divided by the geometric
estimate has linear coefficient `-c / (a * b)` and the mean hitting time from the starting
minimum divided by the Eyring–Kramers term has linear coefficient `c / (a * b)`, with
`a`, `b` and `c` positive. The theorem also gives the quadratic mean-time coefficient,
the first two saddle correctors and the second capacity coefficient. -/
theorem sharpness :
    ∃ (V : EKPotential 2) (a b α c : ℝ),
      0 < a ∧ 0 < b ∧ 0 < α ∧ 0 < c ∧ V.U V.mA = 0 ∧ V.U V.mB = 0 ∧
      hessianMatrix V.U V.isEKPotential.smooth V.mA = diagonal ![α, b] ∧
      hessianMatrix V.U V.isEKPotential.smooth V.mB = diagonal ![α, b] ∧
      hessianMatrix V.U V.isEKPotential.smooth V.z = diagonal ![-a, b] ∧
      (∃ ρ > 0, (∀ x ∈ Metric.ball V.mA ρ,
          V.U x = (α * (x 0 - V.mA 0) ^ 2 + b * (x 1 - V.mA 1) ^ 2) / 2) ∧
        ∀ x ∈ Metric.ball V.mB ρ,
          V.U x = (α * (x 0 - V.mB 0) ^ 2 + b * (x 1 - V.mB 1) ^ 2) / 2) ∧
      (∃ r₀ > 0, ∀ Tm : Terminals V,
        Tm.A ⊆ Metric.ball V.mA r₀ → Tm.B ⊆ Metric.ball V.mB r₀ →
        (∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |(capacity Tm ε).toReal /
              (ε * Real.exp (V.U V.z / ε) * (minCut Tm ε).toReal / (weightedDist Tm ε).toReal) -
            (1 - c / (a * b) * ε)| ≤ C * (ε : ℝ) ^ 2) ∧
        ∀ T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) → ℝ,
          (∀ ε, IsMeanHittingTime Tm ε (T ε)) →
          (∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            |T ε V.mA / (2 * Real.pi / Real.sqrt (a * α) * Real.exp (V.U V.z / ε)) -
                (1 + c / (a * b) * ε)| ≤ C * (ε : ℝ) ^ 2) ∧
          ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            |T ε V.mA / (2 * Real.pi / Real.sqrt (a * α) * Real.exp (V.U V.z / ε)) -
                (1 + c / (a * b) * ε +
                  c ^ 2 * (5 * a - 3 * b) / (2 * a ^ 2 * b ^ 2 * (a + b)) * (ε : ℝ) ^ 2)| ≤
              C * (ε : ℝ) ^ 3) ∧
      ∃ hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef),
        ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
          p 1 = 0 ∧
          p 2 = -(C (c / (a + b)) * (∑ i, C (saddleAxis V i) * X i) * (X 1 ^ 2 + C (1 / a))) ∧
          capCoeff (saddleCorrectorData V hS) p hp 2 =
            c ^ 2 * (5 * b - 3 * a) / (2 * a ^ 2 * b ^ 2 * (a + b)) := by
  obtain ⟨M, _⟩ := exists_model_small_terminals
  obtain ⟨hquad, hzeroA, hzeroB, hessA, hessB, _⟩ := exact_quadratic_minima M
  refine ⟨M.V, M.profile.a, M.b, M.profile.α, M.c, M.profile.a_pos, M.b_pos,
    M.profile.α_pos, M.c_pos, hzeroA, hzeroB, hessA, hessB, hessianMatrix_saddle M,
    hquad, ?_, ?_⟩
  · obtain ⟨rc, hrc, hcapacity⟩ := capacity_geometric_first_order M
    obtain ⟨r₁, hr₁, htime₁⟩ := mean_time_first_order M
    obtain ⟨r₂, hr₂, htime₂⟩ := mean_time_second_order M
    refine ⟨min rc (min r₁ r₂), lt_min hrc (lt_min hr₁ hr₂), ?_⟩
    intro Tm hA hB
    have hc := min_le_left rc (min r₁ r₂)
    have h₁ := (min_le_right rc (min r₁ r₂)).trans (min_le_left r₁ r₂)
    have h₂ := (min_le_right rc (min r₁ r₂)).trans (min_le_right r₁ r₂)
    refine ⟨hcapacity Tm (hA.trans (Metric.ball_subset_ball hc))
      (hB.trans (Metric.ball_subset_ball hc)), ?_⟩
    intro T hT
    exact ⟨htime₁ Tm (hA.trans (Metric.ball_subset_ball h₁))
        (hB.trans (Metric.ball_subset_ball h₁)) T hT,
      htime₂ Tm (hA.trans (Metric.ball_subset_ball h₂))
        (hB.trans (Metric.ball_subset_ball h₂)) T hT⟩
  · obtain ⟨hS, _, haxis, _, _, _, _, _, _, hcorrectors⟩ := saddle_jets_and_correctors M
    obtain ⟨_, hcoeff⟩ := capCoeff_two_explicit M
    refine ⟨hS, ?_⟩
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := hcorrectors p hp
    refine ⟨hp₁, ?_, (hcoeff p hp).2⟩
    rw [hp₂, inverseQuarticSource, haxis]
    simp only [Fin.sum_univ_two, PiLp.single_apply, ite_true,
      ite_eq_right (Fin.zero_ne_one : (0 : Fin 2) ≠ 1).symm, map_one, map_zero,
      one_mul, zero_mul, add_zero]

end EyringKramer.Provider

end
