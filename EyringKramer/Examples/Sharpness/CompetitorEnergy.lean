/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.CompetitorLeading
import EyringKramer.GaussianIntegration.ExpBounds
import EyringKramer.Capacity.LongitudinalEnergy
import EyringKramer.Capacity.TrialEnergy
import EyringKramer.Capacity.TrialAdmissibility

/-! # The first-order coefficient of the complete patched trial gradient

The longitudinal energy expansion and the exponential patch bound give the linear
coefficient `-c / (a * b)` for the admissible trial energy divided by `saddleK`.
-/

public noncomputable section

open Set MeasureTheory Matrix
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer.Sharpness.Competitor

/-- For a sufficiently small neck whose closed box lies in an exact rectangle, the
patched trial potential from an oriented separator and transverse cutoff is admissible
and has finite energy at sufficiently small noise. Its energy divided by `saddleK`
is `1 - c ε / (a * b)` up to a quadratic error. -/
theorem trial_first_order (M : Model) (Tm : Terminals M.V) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale M.V r}, (r : ℝ) ≤ r₀ →
      ∀ l t : ℝ, IsExactRectangle M l t →
        closure (neckBox M.V r) ⊆ rectangle l t →
      ∀ ς : ℝ, IsWellAOrientation M.V ς →
      ∀ p : ℝ → ℝ, IsNeckProfile (neckj M.V r) p →
      ∀ Z : Separator M.V Tm r ς p, ∀ χ : (ℝ ∙ saddleAxis M.V)ᗮ → ℝ,
        IsTransverseCutoff M.V r χ →
        ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          IsCapacityAdmissible Tm ε (trialPotential r ς p Z χ ε)
            (trialGradient r ς p Z χ ε) ∧
          energy M.V ε (trialGradient r ς p Z χ ε) ≠ ⊤ ∧
          |(energy M.V ε (trialGradient r ς p Z χ ε)).toReal / saddleK M.V ε -
            (1 - M.c / (M.profile.a * M.b) * ε)| ≤ C * (ε : ℝ) ^ 2 := by
  obtain ⟨rL, hrL, hlong⟩ := longitudinal_first_order M Tm
  obtain ⟨rU, hrU, hupper⟩ := trial_energy_asymptotic_upper Tm
  obtain ⟨rD, hrD, hadmissible⟩ := trial_potential_admissible Tm
  refine ⟨min rL (min rU rD), lt_min hrL (lt_min hrU hrD),
    fun r hr l t hD hbox ς hς p hp Z χ hχ => ?_⟩
  obtain ⟨CL, hCL, εL, hεL, hLerr⟩ :=
    hlong r (hr.trans (min_le_left _ _)) l t hD hbox ς hς p hp Z χ hχ
  obtain ⟨CU, c, εU, hc, hεU, hU⟩ := hupper r
    (hr.trans ((min_le_right _ _).trans (min_le_left _ _))) ς hς p hp Z χ hχ
  have hrD' := hr.trans ((min_le_right _ _).trans (min_le_right _ _))
  let C := CL + 3 * |CU| * (2 / c ^ 2)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, min εL εU, lt_min hεL hεU, fun ε hεsmall => ?_⟩
  let L := longitudinalField M.V r ς χ ε
  let Y := patchField r ς p Z χ ε
  let G := trialGradient r ς p Z χ ε
  let μ := gibbs M.V ε
  let K := saddleK M.V ε
  have hsum : G = L + Y := rfl
  have hε := ε.property.1
  have hK : 0 < K := saddleK_pos M ε
  have hadm := (hadmissible r hrD' ς hς p hp Z χ hχ ε).2.2
  obtain ⟨hLf, hLe⟩ := hLerr ε (hεsmall.trans (min_le_left _ _))
  obtain ⟨_, hYbound, hcross, _⟩ := hU ε (hεsmall.trans (min_le_right _ _))
  have hL : MemLp L 2 μ := memLp_two_of_energy_lt_top
    (measurable_longitudinalField M.V r ς χ hχ.1.continuous ε).aestronglyMeasurable
    (lt_top_iff_ne_top.mpr hLf)
  have hG : MemLp G 2 μ := hadm.1.2.2
  have hY : MemLp Y 2 μ := by
    have hh := hG.sub hL
    rw [hsum, add_sub_cancel_left] at hh
    exact hh
  have hLL := energy_eq_ofReal_energyForm M.V ε hL
  have hGG := energy_eq_ofReal_energyForm M.V ε hG
  have hLLpos : 0 ≤ energyForm M.V ε L L := mul_nonneg hε.le
    (integral_nonneg fun x => real_inner_self_nonneg)
  have hYYpos : 0 ≤ energyForm M.V ε Y Y := mul_nonneg hε.le
    (integral_nonneg fun x => real_inner_self_nonneg)
  have hGGpos : 0 ≤ energyForm M.V ε G G := mul_nonneg hε.le
    (integral_nonneg fun x => real_inner_self_nonneg)
  have hexpand := energyForm_add_add_self M.V ε hL hY
  change |(energy M.V ε L).toReal / K - _| ≤ _ at hLe
  rw [hLL, ENNReal.toReal_ofReal hLLpos] at hLe
  have hY' : energyForm M.V ε Y Y / K ≤ |CU| * Real.exp (-c / ε) :=
    hYbound.trans (mul_le_mul_of_nonneg_right (le_abs_self CU) (Real.exp_pos _).le)
  have hcross' : |energyForm M.V ε L Y| / K ≤ |CU| * Real.exp (-c / ε) :=
    hcross.trans (mul_le_mul_of_nonneg_right (le_abs_self CU) (Real.exp_pos _).le)
  refine ⟨hadm, by rw [hGG]; exact ENNReal.ofReal_ne_top, ?_⟩
  change |(energy M.V ε G).toReal / K - _| ≤ _
  rw [hGG, ENNReal.toReal_ofReal hGGpos, hsum, hexpand]
  calc
    _ = |(energyForm M.V ε L L / K - (1 - M.c / (M.profile.a * M.b) * ε)) +
        2 * (energyForm M.V ε L Y / K) + energyForm M.V ε Y Y / K| := by
      congr 1
      ring
    _ ≤ |energyForm M.V ε L L / K - (1 - M.c / (M.profile.a * M.b) * ε)| +
        2 * |energyForm M.V ε L Y / K| + |energyForm M.V ε Y Y / K| :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans_eq (by
          simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])) le_rfl)
    _ = |energyForm M.V ε L L / K - (1 - M.c / (M.profile.a * M.b) * ε)| +
        2 * (|energyForm M.V ε L Y| / K) + energyForm M.V ε Y Y / K := by
      rw [abs_div, abs_of_pos hK, abs_of_nonneg (div_nonneg hYYpos hK.le)]
    _ ≤ CL * (ε : ℝ) ^ 2 + 2 * (|CU| * Real.exp (-c / ε)) +
        |CU| * Real.exp (-c / ε) :=
      add_le_add (add_le_add hLe (mul_le_mul_of_nonneg_left hcross' (by norm_num))) hY'
    _ = CL * (ε : ℝ) ^ 2 + (3 * |CU|) * Real.exp (-c / ε) := by ring
    _ ≤ CL * (ε : ℝ) ^ 2 + (3 * |CU|) * ((2 / c ^ 2) * (ε : ℝ) ^ 2) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (exp_neg_div_le_mul_sq hc hε) (by positivity))
    _ = _ := by dsimp only [C]; ring

end EyringKramer.Sharpness.Competitor

end
