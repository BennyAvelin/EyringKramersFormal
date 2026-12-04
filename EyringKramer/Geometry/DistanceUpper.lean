/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Geometry.Integrals
public import EyringKramer.Passage.NeckScale
import EyringKramer.Geometry.AxisGaussian
import EyringKramer.Geometry.TubeAxisCalculus

/-!
# The tube-axis upper bound for the weighted distance

The neck contribution uses signed cubic cancellation. The two access portions have a
fixed positive potential gap; their exponentially small cost is absorbed in the error.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace EyringKramer

/-- The access tube axis joins the terminals and has the Gaussian leading length. -/
theorem tube_axis_weighted_length_upper {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∀ ς : ℝ, IsWellAOrientation V ς → ∀ T : AccessTube V Tm r ς,
        ∃ K c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ IsPiecewiseC1 (tubeAxis T) ∧
          tubeAxis T 0 ∈ Tm.A ∧ tubeAxis T 1 ∈ Tm.B ∧
          ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            |(∫ s in neckI V r, Real.exp (V.U (V.z + s • saddleAxis V) / ε)) /
                (Real.exp (V.U V.z / ε) * saddleI V ε) - 1| ≤ K * ε ∧
            tubeAxisAccessLength T ε ≤ ENNReal.ofReal
              ((Real.exp (V.U V.z / ε) * saddleI V ε) * K * Real.exp (-c / ε)) ∧
            pathWeightedLength V ε (tubeAxis T) 0 1 ≤ ENNReal.ofReal
              ((Real.exp (V.U V.z / ε) * saddleI V ε) * (1 + K * ε)) ∧
            weightedDist Tm ε ≤ pathWeightedLength V ε (tubeAxis T) 0 1 := by
  obtain ⟨r₀, hr₀, hneck⟩ := saddle_axis_integral_ratio V
  obtain ⟨b, hb, hmass⟩ := saddleI_linear_lower V
  refine ⟨r₀, hr₀, fun r hr ς hς T => ?_⟩
  obtain ⟨Kg, hg⟩ := hneck r hr
  obtain ⟨A, hA, haccess⟩ := tube_axis_access_gap_bound r.property T
  obtain ⟨_, _, hreg, hleft, hright⟩ := tube_axis_regular r.property T
  let c := T.δa / 2
  have hc : 0 < c := half_pos T.δa_pos
  let Ka := A / (b * c)
  have hKa : 0 ≤ Ka := div_nonneg hA (mul_pos hb hc).le
  let K := max Ka (|Kg| + Ka / c)
  refine ⟨K, c, 1, hc, one_pos, hreg, hleft, hright, fun ε _ => ?_⟩
  let M := Real.exp (V.U V.z / ε) * saddleI V ε
  have hε := ε.property.1
  obtain ⟨hI, hIlower⟩ := hmass ε
  have hM : 0 < M := mul_pos (Real.exp_pos _) hI
  have hexp := exp_neg_div_le_div hc hε
  have hgap : A * Real.exp ((V.U V.z - T.δa) / ε) ≤
      M * Ka * Real.exp (-c / ε) := by
    have heq : Real.exp ((V.U V.z - T.δa) / ε) =
        Real.exp (V.U V.z / ε) * Real.exp (-c / ε) * Real.exp (-c / ε) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [c]
      ring
    rw [heq]
    calc
      _ = Real.exp (V.U V.z / ε) * Real.exp (-c / ε) * A * Real.exp (-c / ε) := by ring
      _ ≤ Real.exp (V.U V.z / ε) * Real.exp (-c / ε) * A * ((ε : ℝ) / c) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (Real.exp (V.U V.z / ε) * Ka * Real.exp (-c / ε)) * (b * (ε : ℝ)) := by
        dsimp only [Ka]
        field_simp
      _ ≤ (Real.exp (V.U V.z / ε) * Ka * Real.exp (-c / ε)) * saddleI V ε :=
        mul_le_mul_of_nonneg_left hIlower (by positivity)
      _ = _ := by dsimp only [M]; ring
  have hacc : tubeAxisAccessLength T ε ≤ ENNReal.ofReal (M * Ka * Real.exp (-c / ε)) :=
    (haccess ε).trans (ENNReal.ofReal_le_ofReal hgap)
  have haccLinear : tubeAxisAccessLength T ε ≤ ENNReal.ofReal (M * (Ka / c) * ε) :=
    hacc.trans (ENNReal.ofReal_le_ofReal (by
      calc
        _ ≤ M * Ka * ((ε : ℝ) / c) := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = _ := by ring))
  have hratio :
      |(∫ s in neckI V r, Real.exp (V.U (V.z + s • saddleAxis V) / ε)) / M - 1| ≤
        |Kg| * (ε : ℝ) :=
    (hg ε).trans (mul_le_mul_of_nonneg_right (le_abs_self Kg) hε.le)
  have hneckUpper :
      (∫ s in neckI V r, Real.exp (V.U (V.z + s • saddleAxis V) / ε)) ≤
        M * (1 + |Kg| * (ε : ℝ)) := by
    have h := (le_abs_self _).trans hratio
    have hdiv :
        (∫ s in neckI V r, Real.exp (V.U (V.z + s • saddleAxis V) / ε)) / M ≤
          1 + |Kg| * (ε : ℝ) := by linarith only [h]
    simpa only [mul_comm M] using (div_le_iff₀ hM).mp hdiv
  refine ⟨hratio.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_right (div_nonneg hKa hc.le)).trans (le_max_right _ _)) hε.le),
    hacc.trans (ENNReal.ofReal_le_ofReal ?_), ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hM.le) (Real.exp_pos _).le
  · calc
      _ = tubeAxisAccessLength T ε + ENNReal.ofReal
          (∫ s in neckI V r, Real.exp (V.U (V.z + s • saddleAxis V) / ε)) :=
        tube_axis_length_split r.property hς T ε
      _ ≤ ENNReal.ofReal (M * (Ka / c) * ε) +
          ENNReal.ofReal (M * (1 + |Kg| * (ε : ℝ))) :=
        add_le_add haccLinear (ENNReal.ofReal_le_ofReal hneckUpper)
      _ = ENNReal.ofReal (M * (1 + (|Kg| + Ka / c) * (ε : ℝ))) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)) hM.le)
  · rw [weightedDist_eq_iInf_pathWeightedLength]
    exact iInf_le_of_le (tubeAxis T) (iInf_le_of_le ⟨hreg, hleft, hright⟩ le_rfl)

end EyringKramer
