/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.MinCut
public import EyringKramer.Frozen.Defs.WeightedDist
public import EyringKramer.Localization.Objects
import EyringKramer.Geometry.AxisGaussian
import EyringKramer.Geometry.GeometricCapacity
import EyringKramer.Time.CapacityQuotient

/-!
# The geometric approximation to the mean hitting time

For sufficiently small mass balls, the quotient of well mass by the geometric capacity
approximation has relative error of order `ε`, uniformly on compact subsets of the
starting well.
-/

public section

open Set

namespace EyringKramer.Time

/-- On compact subsets of the starting well, the geometric capacity formula gives a
first-order relative approximation to the mean hitting time. -/
theorem mean_time_geometric_quotient {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKA : K ⊆ wellA V) :
    ∃ r₀ > 0, ∀ Ba : MassBall V, Ba.r ≤ r₀ →
      (∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        ∀ T : EuclideanSpace ℝ (Fin d) → ℝ, IsMeanHittingTime Tm ε T → ∀ x ∈ K,
          |T x / (wellMass Ba ε / (ε * Real.exp (V.U V.z / ε) * (minCut Tm ε).toReal /
            (weightedDist Tm ε).toReal)) - 1| ≤ C * ε) := by
  obtain ⟨r₀, hr₀, htime⟩ := mean_time_capacity_quotient V Tm hK hKA
  obtain ⟨Cg, εg, hεg, hgeom⟩ := capacity_geometric_relative_error V Tm
  refine ⟨r₀, hr₀, fun Ba hBa => ?_⟩
  obtain ⟨Ct, c, εt, hCt, hc, hεt, hqt⟩ := htime Ba hBa
  let D := max (Ct / c) Cg
  have hD : 0 < D := (div_pos hCt hc).trans_le (le_max_left _ _)
  refine ⟨4 * D, min εt (min εg ((1 / 2) / D)), mul_pos (by norm_num) hD,
    lt_min hεt (lt_min hεg (div_pos (by norm_num) hD)), fun ε hε T hT x hx => ?_⟩
  have hεpos := ε.property.1
  have hεgD := hε.trans (min_le_right _ _)
  have hsmall : D * (ε : ℝ) ≤ 1 / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp (hεgD.trans (min_le_right _ _))
  let G := ε * Real.exp (V.U V.z / ε) * (minCut Tm ε).toReal / (weightedDist Tm ε).toReal
  let a := T x * (capacity Tm ε).toReal / wellMass Ba ε
  let b := (capacity Tm ε).toReal / G
  have ha : |a - 1| ≤ D * ε := by
    calc
      _ ≤ Ct * Real.exp (-c / (ε : ℝ)) := hqt ε (hε.trans (min_le_left _ _)) T hT x hx
      _ ≤ Ct * ((ε : ℝ) / c) := mul_le_mul_of_nonneg_left (exp_neg_div_le_div hc hεpos) hCt.le
      _ = (Ct / c) * (ε : ℝ) := by rw [← mul_div_assoc, mul_div_right_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hεpos.le
  have hb : |b - 1| ≤ D * ε :=
    (hgeom ε (hεgD.trans (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hεpos.le)
  have hbsep : 1 / 2 ≤ b := by linarith only [(abs_le.mp hb).1, hsmall]
  have hbpos : 0 < b := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hbsep
  have hCap : (capacity Tm ε).toReal ≠ 0 := (div_ne_zero_iff.mp hbpos.ne').1
  have hratio : a / b = T x / (wellMass Ba ε / G) := by
    dsimp only [a, b]
    rw [div_div_div_eq, mul_right_comm (T x), mul_div_mul_right _ _ hCap, div_div_eq_mul_div]
  change |T x / (wellMass Ba ε / G) - 1| ≤ _
  rw [← hratio, div_sub_one hbpos.ne', abs_div, abs_of_pos hbpos]
  apply (div_le_iff₀ hbpos).mpr
  calc
    |a - b| = |(a - 1) - (b - 1)| := by rw [sub_sub_sub_cancel_right]
    _ ≤ |a - 1| + |b - 1| := abs_sub _ _
    _ ≤ D * ε + D * ε := add_le_add ha hb
    _ = (4 * D * ε) * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbsep (by positivity)

end EyringKramer.Time

end
