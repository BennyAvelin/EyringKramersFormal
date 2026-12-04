/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.CompetitorLeading
public import EyringKramer.Examples.Sharpness.CompetitorAccess
import EyringKramer.Examples.Sharpness.CompetitorErrors
import EyringKramer.Capacity.Normalization
import EyringKramer.GaussianIntegration.ExpBounds

/-! # The first-order resistance of the complete sharpness current

The neck expansion and exponential access bound give the linear coefficient
`c / (a * b)` for the full tube resistance multiplied by `saddleK`.
-/

public noncomputable section

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer.Sharpness.Competitor

/-- For a sufficiently small neck whose closed box lies in an exact rectangle, the
full current from an oriented access tube and transverse cutoff has finite resistance
at sufficiently small noise. Its resistance times `saddleK` is `1 + c ε / (a * b)`
up to a quadratic error. -/
theorem total_resistance_first_order (M : Model) (Tm : Terminals M.V) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale M.V r}, (r : ℝ) ≤ r₀ →
      ∀ l t : ℝ, IsExactRectangle M l t →
        closure (neckBox M.V r) ⊆ rectangle l t →
      ∀ ς : ℝ, IsWellAOrientation M.V ς → ∀ T : AccessTube M.V Tm r ς,
      ∀ χ : (ℝ ∙ saddleAxis M.V)ᗮ → ℝ, IsTransverseCutoff M.V r χ →
        ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          flowResistance M.V ε (tubeCurrent r T χ ε) univ ≠ ⊤ ∧
          |(flowResistance M.V ε (tubeCurrent r T χ ε) univ).toReal *
              saddleK M.V ε - (1 + M.c / (M.profile.a * M.b) * ε)| ≤
            C * (ε : ℝ) ^ 2 := by
  obtain ⟨rN, hrN, hneck⟩ := neck_first_order M Tm
  obtain ⟨rA, hrA, haccess⟩ := competitor_access_resistance M Tm
  refine ⟨min rN rA, lt_min hrN hrA, fun r hr l t hD hbox ς hς T χ hχ => ?_⟩
  obtain ⟨CN, hCN, εN, hεN, hN⟩ :=
    hneck r (hr.trans (min_le_left _ _)) l t hD hbox ς hς T χ hχ
  obtain ⟨CA, hCA, δ, hδ, εA, hεA, hA⟩ :=
    haccess r (hr.trans (min_le_right _ _)) ς hς T χ hχ
  let κ := saddleLam M.V /
    Real.sqrt |(hessianMatrix M.V.U M.V.isEKPotential.smooth M.V.z).det|
  have hκ : 0 < κ := div_pos (saddle_witness M).1
    (Real.sqrt_pos.mpr (abs_pos.mpr M.V.isEKPotential.det_z_ne_zero))
  have hscale (ε : Ioc (0 : ℝ) 1) : saddleK M.V ε =
      (ε : ℝ) * κ * Real.exp (-M.V.U M.V.z / ε) := by
    have hh := saddle_capacity_normalization Tm ε
    norm_num only [Nat.cast_ofNat, div_self (by norm_num : (2 : ℝ) ≠ 0),
      Real.rpow_one] at hh
    rw [hh]
    have hdiv : 2 * Real.pi * (ε : ℝ) / (2 * Real.pi) = (ε : ℝ) := by
      field_simp
    rw [hdiv]
  let C := CN + CA * κ * (2 / δ ^ 2)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, min εN εA, lt_min hεN hεA, fun ε hεsmall => ?_⟩
  let RN := flowResistance M.V ε (tubeCurrent r T χ ε) (neck M.V r)
  let RA := flowResistance M.V ε (tubeCurrent r T χ ε) (tubeImage T \ neck M.V r)
  let R := flowResistance M.V ε (tubeCurrent r T χ ε) univ
  have hK := saddleK_pos M ε
  have hε := ε.property.1
  obtain ⟨hRN, hNerr⟩ := hN ε (hεsmall.trans (min_le_left _ _))
  have hAbound := hA ε (hεsmall.trans (min_le_right _ _))
  have hRA : RA ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hAbound
  have hsplit : R = RN + RA := competitor_resistance_decomposition M Tm r ς hς T χ hχ ε
  have hR : R ≠ ⊤ := by rw [hsplit]; exact ENNReal.add_ne_top.mpr ⟨hRN, hRA⟩
  have hAr : RA.toReal ≤ CA * Real.exp ((M.V.U M.V.z - δ) / ε) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hAbound
  have hKup : saddleK M.V ε ≤ κ * Real.exp (-M.V.U M.V.z / ε) := by
    rw [hscale]
    rw [mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg hκ.le (Real.exp_pos _).le) ε.property.2
  have hArel : RA.toReal * saddleK M.V ε ≤
      (CA * κ * (2 / δ ^ 2)) * (ε : ℝ) ^ 2 := by
    calc
      _ ≤ (CA * Real.exp ((M.V.U M.V.z - δ) / ε)) *
          (κ * Real.exp (-M.V.U M.V.z / ε)) :=
        mul_le_mul hAr hKup hK.le (by positivity)
      _ = CA * κ * Real.exp (-δ / (ε : ℝ)) := by
        rw [mul_mul_mul_comm, ← Real.exp_add]
        congr 2
        ring
      _ ≤ CA * κ * ((2 / δ ^ 2) * (ε : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (exp_neg_div_le_mul_sq hδ hε) (mul_nonneg hCA.le hκ.le)
      _ = _ := by ring
  refine ⟨hR, ?_⟩
  change |R.toReal * saddleK M.V ε - _| ≤ _
  rw [hsplit, ENNReal.toReal_add hRN hRA, add_mul]
  calc
    _ = |(RN.toReal * saddleK M.V ε -
        (1 + M.c / (M.profile.a * M.b) * ε)) + RA.toReal * saddleK M.V ε| := by
      congr 1
      ring
    _ ≤ |RN.toReal * saddleK M.V ε -
        (1 + M.c / (M.profile.a * M.b) * ε)| + RA.toReal * saddleK M.V ε :=
      (abs_add_le _ _).trans_eq (by
        rw [abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg hK.le)])
    _ ≤ CN * (ε : ℝ) ^ 2 + (CA * κ * (2 / δ ^ 2)) * (ε : ℝ) ^ 2 :=
      add_le_add hNerr hArel
    _ = _ := by dsimp only [C]; ring

end EyringKramer.Sharpness.Competitor

end
