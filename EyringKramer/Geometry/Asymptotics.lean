/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Geometry.Integrals
import EyringKramer.Geometry.AreaLower
import EyringKramer.Geometry.AreaUpper
import EyringKramer.Geometry.AxisGaussian
import EyringKramer.Geometry.CommonNeck
import EyringKramer.Geometry.DistanceLower
import EyringKramer.Geometry.DistanceUpper
import EyringKramer.Lib.Gaussian.Quadratic
import EyringKramer.Passage.Profile
import EyringKramer.Setting.ModelIntegrals
import EyringKramer.Setting.SaddleTaylor

/-!
# Relative error for weighted distance and separating area

Combines the upper and lower bounds for weighted distance and minimum cut
into uniform relative-error estimates.
-/

public section

open Set Matrix
open scoped ENNReal

namespace EyringKramer

private theorem relative_error_of_ennreal_bounds {x : ℝ≥0∞}
    {m lower upper error : ℝ} (hm : 0 < m) (he : 0 ≤ error)
    (hlower : lower ≤ error) (hupper : upper ≤ error)
    (hl : ENNReal.ofReal (m * (1 - lower)) ≤ x)
    (hu : x ≤ ENNReal.ofReal (m * (1 + upper))) :
    |x.toReal / m - 1| ≤ error := by
  have hfinite : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  have hlReal := (ENNReal.ofReal_le_iff_le_toReal hfinite).mp hl
  have huReal := ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg hm.le (add_nonneg zero_le_one he))
    (hu.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hupper) hm.le)))
  have hlo : 1 - lower ≤ x.toReal / m :=
    (le_div_iff₀ hm).mpr (by simpa only [mul_comm] using hlReal)
  have hup : x.toReal / m ≤ 1 + error :=
    (div_le_iff₀ hm).mpr (by simpa only [mul_comm] using huReal)
  exact abs_le.mpr ⟨by linarith only [hlo, hlower], by linarith only [hup]⟩

/-- The distance and minimum cut both have relative error of order `ε`
with respect to their saddle Gaussian leading terms. -/
theorem geometry_relative_error {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |(weightedDist Tm ε).toReal / (Real.exp (V.U V.z / ε) * saddleI V ε) - 1| ≤ C * ε ∧
      |(minCut Tm ε).toReal / (Real.exp (-V.U V.z / ε) * saddleZ V ε) - 1| ≤ C * ε := by
  obtain ⟨rd, hrd, hdUpper⟩ := tube_axis_weighted_length_upper Tm
  obtain ⟨ra, hra, haUpper⟩ := separator_half_level_area_upper Tm
  obtain ⟨_, _, rn, hrn, hneck⟩ := exists_common_geometry_neck Tm
  let ρ := min (min rd ra) rn
  have hρ : 0 < ρ := lt_min (lt_min hrd hra) hrn
  obtain ⟨hscale, _, _, _, _, ς, hς, ⟨T⟩, hsep⟩ :=
    hneck ρ ⟨hρ, min_le_right _ _⟩
  let r : {r : ℝ // IsNeckScale V r} := ⟨ρ, hscale⟩
  obtain ⟨⟨hLam, _, _⟩, O, hO, hQ, _⟩ := saddle_precision_posDef V
  have hj : 0 < neckj V r := Real.sqrt_pos.mpr (div_pos hρ (mul_pos (by norm_num) hLam))
  obtain ⟨p, hp⟩ := exists_isNeckProfile hj
  obtain ⟨Z⟩ := hsep p hp
  have hρupper : ρ ≤ min rd ra := min_le_left _ _
  obtain ⟨Kdu, _, εdu, _, hεdu, _, _, _, hdu⟩ :=
    hdUpper r (hρupper.trans (min_le_left _ _)) ς hς T
  obtain ⟨_, _, _, _, Kau, εau, hεau, hau⟩ :=
    haUpper r (hρupper.trans (min_le_right _ _)) ς hς p hp Z
  obtain ⟨Kdl, εdl, hεdl, hdl⟩ := weightedDist_lower Tm
  obtain ⟨Kal, εal, hεal, hal⟩ := minCut_lower Tm
  obtain ⟨_, _, hI⟩ := saddleI_linear_lower V
  let Q := frameTransverseHessian V O
  let Cd := max Kdl Kdu
  let Ca := max Kal Kau
  let C := max 0 (max Cd Ca)
  refine ⟨C, min (min εdu εdl) (min εau εal),
    lt_min (lt_min hεdu hεdl) (lt_min hεau hεal), fun ε hεsmall => ?_⟩
  have hε := ε.property.1
  have hεd := hεsmall.trans (min_le_left _ _)
  have hεa := hεsmall.trans (min_le_right _ _)
  obtain ⟨_, _, haxis, hdist⟩ := hdu ε (hεd.trans (min_le_left _ _))
  obtain ⟨hcut, harea, hareaBound⟩ := hau ε (hεa.trans (min_le_left _ _))
  have hgaussian := (quadratic_gaussian_integral_and_l2_bound Q hQ).1 ε hε
  have hZ : 0 < saddleZ V ε := by
    have hZeq : saddleZ V ε = quadraticNormalization Q ε :=
      saddleZ_eq_quadraticNormalization V O 1 hO ε
    exact hZeq ▸ hgaussian.2.1
  have hCd : Cd ≤ C := (le_max_left Cd Ca).trans (le_max_right 0 _)
  have hCa : Ca ≤ C := (le_max_right Cd Ca).trans (le_max_right 0 _)
  have herr : 0 ≤ C * (ε : ℝ) := mul_nonneg (le_max_left 0 _) hε.le
  refine ⟨relative_error_of_ennreal_bounds (mul_pos (Real.exp_pos _) (hI ε).1) herr
      (mul_le_mul_of_nonneg_right ((le_max_left Kdl Kdu).trans hCd) hε.le)
      (mul_le_mul_of_nonneg_right ((le_max_right Kdl Kdu).trans hCd) hε.le)
      (hdl ε (hεd.trans (min_le_right _ _))).2 (hdist.trans haxis),
    relative_error_of_ennreal_bounds (mul_pos (Real.exp_pos _) hZ) herr
      (mul_le_mul_of_nonneg_right ((le_max_left Kal Kau).trans hCa) hε.le)
      (mul_le_mul_of_nonneg_right ((le_max_right Kal Kau).trans hCa) hε.le)
      (hal ε (hεa.trans (min_le_right _ _))).2 (hcut.trans (harea.trans hareaBound))⟩

/-- The saddle asymptotics for weighted distance and minimum cut hold with a common
relative error bound of order `ε`. -/
theorem distance_and_area_asymptotics {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |(weightedDist Tm ε).toReal / (Real.exp (V.U V.z / ε) * saddleI V ε) - 1| ≤ C * ε ∧
      |(minCut Tm ε).toReal / (Real.exp (-V.U V.z / ε) * saddleZ V ε) - 1| ≤ C * ε :=
  geometry_relative_error V Tm

end EyringKramer

end
