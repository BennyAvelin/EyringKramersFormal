/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.Capacity
public import EyringKramer.Frozen.Defs.EkTime
public import EyringKramer.Frozen.Defs.IsMeanHittingTime
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.MinCut
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Frozen.Defs.TimeCoeff
public import EyringKramer.Frozen.Defs.WeightedDist
public import EyringKramer.Frozen.Defs.WellMass
import EyringKramer.Geometry.AxisGaussian
import EyringKramer.Time.CapacityQuotient
import EyringKramer.Time.ClassicalTime
import EyringKramer.Time.GeometricTime
import EyringKramer.Time.MassBallComparison

/-!
# Mean hitting time estimates for every admissible mass ball

Transfer the capacity quotient estimate, geometric approximation and classical expansion
from small mass balls to every fixed admissible mass ball, uniformly on compact
subsets of the starting well.
-/

public section

open Set

namespace EyringKramer.Time

/-- The exact and geometric mean hitting time estimates hold for any fixed admissible
mass ball. The classical expansion has the same coefficients for every choice of ball. -/
theorem mean_time_all_mass_balls {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKA : K ⊆ wellA V)
    (Ba : MassBall V) {T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hT : ∀ ε, IsMeanHittingTime Tm ε (T ε)) :
    (∃ C c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      ∀ x ∈ K, |T ε x * (capacity Tm ε).toReal / wellMass Ba ε - 1| ≤ C * Real.exp (-c / ε)) ∧
    (∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      ∀ x ∈ K, |T ε x / (wellMass Ba ε /
            (ε * Real.exp (V.U V.z / ε) * (minCut Tm ε).toReal / (weightedDist Tm ε).toReal)) -
          1| ≤ C * ε) ∧
    ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
      (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p) (M : ℕ),
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          ∀ x ∈ K, |T ε x / ekTime V ε -
              ∑ n ∈ Finset.range (M + 1),
                timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
                    (jet V.U V.isEKPotential.smooth V.mA))
                  (capCoeff (saddleCorrectorData V hS) p hp) n * (ε : ℝ) ^ n| ≤
            C * (ε : ℝ) ^ (M + 1) := by
  obtain ⟨rt, hrt, htime⟩ := mean_time_capacity_quotient V Tm hK hKA
  obtain ⟨rg, hrg, hgeom⟩ := mean_time_geometric_quotient V Tm hK hKA
  obtain ⟨rc, hrc, hclassical⟩ := mean_time_classical_expansion V Tm hK hKA
  let r := min rt (min rg rc)
  let Bs : MassBall V :=
    ⟨min Ba.r r, lt_min Ba.r_pos (lt_min hrt (lt_min hrg hrc)),
      fun x hx => Ba.closedBall_subset (Metric.closedBall_subset_closedBall
        (min_le_left _ _) hx)⟩
  have hrs : Bs.r ≤ r := min_le_right _ _
  obtain ⟨Ct, ct, δt, hCt, hct, hδt, htime⟩ := htime Bs (hrs.trans (min_le_left _ _))
  obtain ⟨Cg, δg, _, hδg, hgeom⟩ :=
    hgeom Bs (hrs.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨hS, hHa, hclassical⟩ :=
    hclassical Bs (hrs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Cm, hCm, cm, hcm, δm, hδm, hmass⟩ :=
    (well_mass_enlargement V Bs Ba (min_le_left _ _)).2
  let δ := min δm (cm / (2 * Cm))
  have hδ : 0 < δ := lt_min hδm (div_pos hcm (by positivity))
  -- The mass ratio is bounded away from zero at a common noise threshold.
  have htransfer (ε : Ioc (0 : ℝ) 1) (hε : (ε : ℝ) ≤ δ) (y : ℝ) :
      |y / wellMass Ba ε - 1| ≤
        2 * (|y / wellMass Bs ε - 1| + Cm * Real.exp (-cm / ε)) := by
    let q := wellMass Ba ε / wellMass Bs ε
    have hq : |q - 1| ≤ Cm * Real.exp (-cm / ε) :=
      hmass ε (hε.trans (min_le_left _ _))
    have hsmall : Cm * Real.exp (-cm / (ε : ℝ)) ≤ 1 / 2 := by
      calc
        _ ≤ Cm * ((ε : ℝ) / cm) :=
          mul_le_mul_of_nonneg_left (exp_neg_div_le_div hcm ε.property.1) hCm.le
        _ ≤ Cm * (cm / (2 * Cm) / cm) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (hε.trans (min_le_right _ _)) hcm.le) hCm.le
        _ = _ := by field_simp
    have hqLower : 1 / 2 ≤ q := by linarith only [(abs_le.mp hq).1, hsmall]
    have hqPos : 0 < q := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hqLower
    have hBs : wellMass Bs ε ≠ 0 := (div_ne_zero_iff.mp hqPos.ne').2
    rw [← div_div_div_cancel_right₀ hBs y (wellMass Ba ε)]
    change |y / wellMass Bs ε / q - 1| ≤ _
    rw [div_sub_one hqPos.ne', abs_div, abs_of_pos hqPos]
    calc
      _ ≤ |y / wellMass Bs ε - q| / (1 / 2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hqLower
      _ ≤ (|y / wellMass Bs ε - 1| + Cm * Real.exp (-cm / ε)) / (1 / 2) := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        rw [← sub_sub_sub_cancel_right (y / wellMass Bs ε) q 1]
        exact (abs_sub _ _).trans (add_le_add le_rfl hq)
      _ = _ := by ring
  refine ⟨?_, ?_, ⟨hS, hHa, fun p hp M => ?_⟩⟩
  · let c := min ct cm
    refine ⟨2 * (Ct + Cm), c, min δt δ, lt_min hct hcm, lt_min hδt hδ, ?_⟩
    intro ε hε x hx
    have hRate (a : ℝ) (ha : c ≤ a) :
        Real.exp (-a / (ε : ℝ)) ≤ Real.exp (-c / (ε : ℝ)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg ha) ε.property.1.le)
    have ht := htime ε (hε.trans (min_le_left _ _)) (T ε) (hT ε) x hx
    calc
      _ ≤ 2 * (|T ε x * (capacity Tm ε).toReal / wellMass Bs ε - 1| +
          Cm * Real.exp (-cm / ε)) :=
        htransfer ε (hε.trans (min_le_right _ _)) _
      _ ≤ 2 * (Ct * Real.exp (-c / ε) + Cm * Real.exp (-c / ε)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add
          (ht.trans (mul_le_mul_of_nonneg_left (hRate ct (min_le_left _ _)) hCt.le))
          (mul_le_mul_of_nonneg_left (hRate cm (min_le_right _ _)) hCm.le)
      _ = _ := by ring
  · refine ⟨2 * (Cg + Cm / cm), min δg δ, lt_min hδg hδ, ?_⟩
    intro ε hε x hx
    let G := ε * Real.exp (V.U V.z / ε) * (minCut Tm ε).toReal / (weightedDist Tm ε).toReal
    have hg : |T ε x / (wellMass Bs ε / G) - 1| ≤ Cg * (ε : ℝ) :=
      hgeom ε (hε.trans (min_le_left _ _)) (T ε) (hT ε) x hx
    change |T ε x / (wellMass Ba ε / G) - 1| ≤ _
    rw [div_div_eq_mul_div] at hg ⊢
    calc
      _ ≤ 2 * (|T ε x * G / wellMass Bs ε - 1| + Cm * Real.exp (-cm / ε)) :=
        htransfer ε (hε.trans (min_le_right _ _)) _
      _ ≤ 2 * (Cg * (ε : ℝ) + Cm * ((ε : ℝ) / cm)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hg (mul_le_mul_of_nonneg_left
            (exp_neg_div_le_div hcm ε.property.1) hCm.le)) (by norm_num)
      _ = _ := by ring
  · obtain ⟨C, ε₀, _, hε₀, h⟩ := hclassical M
    exact ⟨C, ε₀, hε₀, fun ε hε x hx => h p hp ε hε (T ε) (hT ε) x hx⟩

end EyringKramer.Time

end
