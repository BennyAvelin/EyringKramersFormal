/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Geometry.Integrals
public import EyringKramer.Frozen.Defs.Capacity
import EyringKramer.Capacity.Rate
import EyringKramer.Geometry.Asymptotics

/-!
# Geometric capacity with first-order relative error

Combines the first-order capacity estimate with the distance and area
asymptotics to bound the relative error in the geometric capacity formula.
-/

public section

open Set
open scoped ENNReal

namespace EyringKramer

/-- For sufficiently small positive `ε`, the capacity `capacity Tm ε` has relative error
of order `ε` with respect to
`ε * exp(V.U V.z / ε) * (minCut Tm ε).toReal / (weightedDist Tm ε).toReal`. -/
theorem capacity_geometric_relative_error {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |(capacity Tm ε).toReal /
        (ε * Real.exp (V.U V.z / ε) * (minCut Tm ε).toReal /
          (weightedDist Tm ε).toReal) - 1| ≤ C * ε := by
  obtain ⟨Cc, εc, hεc, hcap⟩ := capacity_relative_error Tm
  obtain ⟨Cg, εg, hεg, hgeom⟩ := geometry_relative_error V Tm
  let M := |Cc| + |Cg| + 1
  have hM : 0 < M := by dsimp only [M]; positivity
  have hCc : Cc ≤ M := by
    dsimp only [M]
    linarith only [le_abs_self Cc, abs_nonneg Cg]
  have hCg : Cg ≤ M := by
    dsimp only [M]
    linarith only [le_abs_self Cg, abs_nonneg Cc]
  refine ⟨8 * M, min (min εc εg) (1 / (2 * M)),
    lt_min (lt_min hεc hεg) (one_div_pos.mpr (mul_pos two_pos hM)), fun ε hεsmall => ?_⟩
  have hε := ε.property.1
  have hεcg := hεsmall.trans (min_le_left _ _)
  have hsmall : M * (ε : ℝ) ≤ 1 / 2 := by
    have h := (le_div_iff₀ (mul_pos two_pos hM)).mp
      (hεsmall.trans (min_le_right _ _))
    linarith only [h]
  let a := (capacity Tm ε).toReal / saddleK V ε
  let b := (weightedDist Tm ε).toReal / (Real.exp (V.U V.z / ε) * saddleI V ε)
  let c := (minCut Tm ε).toReal / (Real.exp (-V.U V.z / ε) * saddleZ V ε)
  have ha : |a - 1| ≤ M * ε :=
    (hcap ε (hεcg.trans (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right hCc hε.le)
  obtain ⟨hdist, hcut⟩ := hgeom ε (hεcg.trans (min_le_right _ _))
  have hb : |b - 1| ≤ M * ε :=
    hdist.trans (mul_le_mul_of_nonneg_right hCg hε.le)
  have hc : |c - 1| ≤ M * ε :=
    hcut.trans (mul_le_mul_of_nonneg_right hCg hε.le)
  have hbpos : 0 < b := by
    have h := (abs_le.mp hb).1
    linarith only [h, hsmall]
  have hcsep : 1 / 2 ≤ c := by
    have h := (abs_le.mp hc).1
    linarith only [h, hsmall]
  have hcpos : 0 < c := lt_of_lt_of_le (by norm_num) hcsep
  have hbabs : |b| ≤ 2 := by
    rw [abs_of_pos hbpos]
    have h := (abs_le.mp hb).2
    linarith only [h, hsmall]
  have hI : saddleI V ε ≠ 0 :=
    (mul_ne_zero_iff.mp (div_ne_zero_iff.mp hbpos.ne').2).2
  have hZ : saddleZ V ε ≠ 0 :=
    (mul_ne_zero_iff.mp (div_ne_zero_iff.mp hcpos.ne').2).2
  have hdistne : (weightedDist Tm ε).toReal ≠ 0 :=
    (div_ne_zero_iff.mp hbpos.ne').1
  have hcutne : (minCut Tm ε).toReal ≠ 0 :=
    (div_ne_zero_iff.mp hcpos.ne').1
  have hratio : (capacity Tm ε).toReal /
      (ε * Real.exp (V.U V.z / ε) * (minCut Tm ε).toReal /
        (weightedDist Tm ε).toReal) = a * b / c := by
    dsimp only [a, b, c, saddleK]
    simp only [neg_div, Real.exp_neg]
    field_simp [hI, hZ, hdistne, hcutne, hε.ne', Real.exp_ne_zero]
  rw [hratio]
  have hnum : |(a - 1) * b + (b - 1) - (c - 1)| ≤ 4 * M * ε := by
    calc
      _ ≤ |(a - 1) * b + (b - 1)| + |c - 1| := abs_sub _ _
      _ ≤ |(a - 1) * b| + |b - 1| + |c - 1| :=
        add_le_add (abs_add_le _ _) le_rfl
      _ ≤ (M * ε) * 2 + M * ε + M * ε := by
        rw [abs_mul]
        exact add_le_add (add_le_add (mul_le_mul ha hbabs (abs_nonneg _)
          (mul_nonneg hM.le hε.le)) hb) hc
      _ = _ := by ring
  rw [show a * b / c - 1 = ((a - 1) * b + (b - 1) - (c - 1)) / c by
    field_simp [hcpos.ne']; ring, abs_div, abs_of_pos hcpos]
  apply (div_le_iff₀ hcpos).mpr
  calc
    _ ≤ 4 * M * ε := hnum
    _ = (8 * M * ε) * (1 / 2) := by ring
    _ ≤ (8 * M * ε) * c :=
      mul_le_mul_of_nonneg_left hcsep (by positivity)

end EyringKramer

end
