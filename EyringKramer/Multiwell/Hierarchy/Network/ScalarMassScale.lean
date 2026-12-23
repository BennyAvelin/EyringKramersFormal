/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Foundations.BallData
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ThermalScale
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels
import EyringKramer.Multiwell.Hierarchy.Mass.Expansion

/-! # Total minimum-ball mass at the global bottom -/

public section

namespace EyringKramer.Multiwell.Hierarchy

open Classical in
/-- The total original minimum-ball mass is comparable to the thermal scale at the
global minimum. The lower bound uses one attaining minimum. -/
theorem total_minimum_ball_mass_scale {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) :
    let b := sInf (Set.range U.U)
    ∃ l C δ : ℝ, 0 < l ∧ 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Spectral.Noise, (ε : ℝ) ≤ δ →
        l * thermalScale d b ε ≤ (∑ m : Minimum U, minimumBallMass A m ε) ∧
        (∑ m : Minimum U, minimumBallMass A m ε) ≤ C * thermalScale d b ε := by
  intro b
  obtain ⟨m₀, hmin⟩ := exists_global_minimum U
  have hb : b = U.U m₀.val :=
    (show IsLeast (Set.range U.U) (U.U m₀.val) from
      ⟨Set.mem_range_self _, fun _ ⟨x, hx⟩ => hx ▸ hmin x⟩).csInf_eq
  have hlocal (m : Minimum U) :
      ∃ l C η : ℝ, 0 < l ∧ 0 < C ∧ 0 < η ∧ η ≤ 1 ∧
        ∀ ε : Spectral.Noise, (ε : ℝ) ≤ η →
          l * thermalScale d (U.U m.val) ε ≤ minimumBallMass A m ε ∧
          minimumBallMass A m ε ≤ C * thermalScale d (U.U m.val) ε := by
    have hQ := (minimum_curvature_and_local_bound m).1
    let c := (2 * Real.pi) ^ ((d : ℝ) / 2) /
      Real.sqrt (hessianMatrix U.U U.smooth m.val).det
    have hc : 0 < c := div_pos (by positivity) (Real.sqrt_pos.mpr hQ.det_pos)
    obtain ⟨M, η, hM, hη, hη₁, hbound⟩ := original_minimum_ball_mass_expansion A m hQ 0
    refine ⟨c / 2, c + c / 2, min η ((c / 2) / M), half_pos hc,
      add_pos hc (half_pos hc), lt_min hη (div_pos (half_pos hc) hM),
      (min_le_left _ _).trans hη₁, fun ε hε => ?_⟩
    have herr : |minimumBallMass A m ε / thermalScale d (U.U m.val) ε - c| ≤
        M * (ε : ℝ) := by
      simpa only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, pow_one,
        (minimum_mass_coefficients_normal_moments m hQ).1, mul_one, c]
        using hbound ε (hε.trans (min_le_left _ _))
    have hsmall : M * (ε : ℝ) ≤ c / 2 := by
      rw [mul_comm]
      exact (le_div_iff₀ hM).mp (hε.trans (min_le_right _ _))
    obtain ⟨hl, hu⟩ := abs_le.mp (herr.trans hsmall)
    have hscale : 0 < thermalScale d (U.U m.val) ε :=
      mul_pos (Real.rpow_pos_of_pos ε.property.1 _) (Real.exp_pos _)
    exact ⟨(le_div_iff₀ hscale).mp (by linarith only [hl]),
      (div_le_iff₀ hscale).mp (by linarith only [hu])⟩
  choose l C η hl hC hη hη₁ hbound using hlocal
  have hs : (Finset.univ : Finset (Minimum U)).Nonempty := ⟨m₀, Finset.mem_univ _⟩
  refine ⟨l m₀, ∑ m, C m, Finset.univ.inf' hs η, hl m₀,
    Finset.sum_pos (fun m _ => hC m) hs,
    (Finset.lt_inf'_iff hs).mpr (fun m _ => hη m),
    (Finset.inf'_le η (Finset.mem_univ m₀)).trans (hη₁ m₀), fun ε hε => ?_⟩
  have hεm (m : Minimum U) : (ε : ℝ) ≤ η m :=
    hε.trans (Finset.inf'_le η (Finset.mem_univ m))
  constructor
  · have hlower := (hbound m₀ ε (hεm m₀)).1
    rw [← hb] at hlower
    refine hlower.trans (Finset.single_le_sum (f := fun m => minimumBallMass A m ε)
      (fun m _ => ?_) (Finset.mem_univ m₀))
    rw [minimumBallMass_eq_integral]
    exact MeasureTheory.integral_nonneg (fun _ => (Real.exp_pos _).le)
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ => ((hbound m ε (hεm m)).2).trans ?_
    apply mul_le_mul_of_nonneg_left _ (hC m).le
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg ε.property.1.le _)
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (neg_le_neg (hb ▸ hmin m.val)) ε.property.1.le

end EyringKramer.Multiwell.Hierarchy

end
