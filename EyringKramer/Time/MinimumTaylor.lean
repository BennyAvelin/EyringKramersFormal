/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.EKPotential
public import EyringKramer.Frozen.Defs.Jet
public import EyringKramer.Lib.Gaussian.Density
import EyringKramer.Lib.Calculus.SmoothTaylor
import EyringKramer.Setting.Assumptions
import EyringKramer.Setting.SaddleTaylor
import EyringKramer.Time.Precisions
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Taylor bounds at the starting minimum

Bound the Taylor remainder through degree `2 * M + 3` by a constant times
`‖x‖ ^ (2 * M + 4)` near the starting minimum. On the same ball, the nonquadratic
remainder is bounded by one quarter of the Hessian quadratic form.
-/

public section

open Matrix MvPolynomial

namespace EyringKramer.Time

/-- The finite Taylor expansion and the quarter-quadratic bound hold on a common
closed displacement ball at the starting minimum. -/
theorem minimum_taylor_remainder {d : ℕ} (V : EKPotential d) (M : ℕ) :
    ∃ r > 0, ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ r →
      |V.U (V.mA + x) - V.U V.mA -
        quadraticPhase (hessianMatrix V.U V.isEKPotential.smooth V.mA) x -
        ∑ j ∈ Finset.Icc 3 (2 * M + 3),
          eval (WithLp.ofLp x) (jet V.U V.isEKPotential.smooth V.mA j)| ≤
        C * ‖x‖ ^ (2 * M + 4) ∧
      |V.U (V.mA + x) - V.U V.mA -
        quadraticPhase (hessianMatrix V.U V.isEKPotential.smooth V.mA) x| ≤
        quadraticPhase (hessianMatrix V.U V.isEKPotential.smooth V.mA) x / 4 := by
  have hV := potential_assumptions V
  have hcrit : fderiv ℝ V.U V.mA = 0 :=
    (hV.fderiv_eq_zero_iff V.mA).2 (Or.inl rfl)
  let H := hessianMatrix V.U V.isEKPotential.smooth V.mA
  let D := fderiv ℝ (fderiv ℝ V.U) V.mA
  have hD (x : EuclideanSpace ℝ (Fin d)) : D x x = WithLp.ofLp x ⬝ᵥ H *ᵥ WithLp.ofLp x :=
    fderiv_fderiv_apply_eq_dotProduct_hessianMatrix V.U V.isEKPotential.smooth V.mA x x
  have hphase (x : EuclideanSpace ℝ (Fin d)) : quadraticPhase H x = D x x / 2 := by
    rw [hD, quadraticPhase_eq_dotProduct]
  have hTaylorTwo (x : EuclideanSpace ℝ (Fin d)) :
      taylorValue V.U V.mA 2 x = V.U V.mA + quadraticPhase H x := by
    simp only [taylorValue, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply, hcrit,
      zero_apply, hphase]
    norm_num [D, Nat.factorial]
  have hH : H.PosDef := (minimum_and_saddle_precisions V).2
  obtain ⟨c, hc, hcoercive⟩ :=
    (isCompact_singleton (x := V.mA)).exists_pos_forall_mul_norm_sq_le
      (b := fun _ => D) continuousOn_const (fun _ _ x hx => by
        rw [hD]
        simpa only [star_trivial] using
          hH.dotProduct_mulVec_pos (fun h => hx ((WithLp.ofLp_eq_zero 2).mp h)))
  let K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨hjetsTwo, A, hA, hboundTwo⟩ :=
    smooth_taylor_jet_integral_remainder V.U hV.smooth V.mA 2 K hK
  obtain ⟨hjets, C, hC, hbound⟩ :=
    smooth_taylor_jet_integral_remainder V.U hV.smooth V.mA (2 * M + 3) K hK
  refine ⟨min 1 (c / 8 / A), lt_min one_pos (by positivity), C, hC, fun x hx => ?_⟩
  have hxK : x ∈ K := by
    change x ∈ Metric.closedBall 0 1
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx.trans (min_le_left _ _)
  constructor
  · have hTaylor := hjets x
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : 3 ≤ 2 * M + 3 + 1),
      Finset.Ico_add_one_right_eq_Icc, ← hjetsTwo x, hTaylorTwo x] at hTaylor
    simpa only [hTaylor, sub_add_eq_sub_sub] using (hbound x hxK).2
  · have hsmall : A * ‖x‖ ≤ c / 8 :=
      (mul_comm A ‖x‖).trans_le ((le_div_iff₀ hA).mp (hx.trans (min_le_right _ _)))
    have hlow := hcoercive V.mA (Set.mem_singleton V.mA) x
    calc
      _ ≤ A * ‖x‖ ^ 3 := by
        simpa only [hTaylorTwo x, sub_add_eq_sub_sub] using (hboundTwo x hxK).2
      _ = (A * ‖x‖) * ‖x‖ ^ 2 := by ring
      _ ≤ (c / 8) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
      _ = (c * ‖x‖ ^ 2) / 8 := by ring
      _ ≤ D x x / 8 := div_le_div_of_nonneg_right hlow (by norm_num)
      _ = _ := by rw [hphase]; ring

end EyringKramer.Time

end
