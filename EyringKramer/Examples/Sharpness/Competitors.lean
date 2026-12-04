/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.CompetitorChoice
import EyringKramer.Examples.Sharpness.CompetitorEnergy
import EyringKramer.Examples.Sharpness.CompetitorResistance

/-! # Variational competitors witnessing first-order sharpness

For sufficiently small terminals, the admissible trial energy and the tube current
resistance have opposite first-order coefficients after normalization by `saddleK`.
Patch and access contributions have fixed positive potential gaps and contribute only
exponentially small relative errors.
-/

public noncomputable section

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer.Sharpness

/-- The two concrete variational competitors have opposite first-order coefficients
and exponentially small patch and access errors. -/
theorem exists_competitors_first_order (M : Model) :
    ∃ r₀ > 0, ∀ Tm : Terminals M.V,
      Tm.A ⊆ Metric.ball M.V.mA r₀ → Tm.B ⊆ Metric.ball M.V.mB r₀ →
      ∃ r : {r : ℝ // IsNeckScale M.V r}, ∃ ς : ℝ, IsWellAOrientation M.V ς ∧
        ∃ p : ℝ → ℝ, IsNeckProfile (neckj M.V r) p ∧
          ∃ Z : Separator M.V Tm r ς p, ∃ T : AccessTube M.V Tm r ς,
            ∃ χ : (ℝ ∙ saddleAxis M.V)ᗮ → ℝ, IsTransverseCutoff M.V r χ ∧
              ∃ C > 0, ∃ δ > 0, ∃ ε₀ > 0,
                ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
                IsCapacityAdmissible Tm ε (trialPotential r ς p Z χ ε)
                  (trialGradient r ς p Z χ ε) ∧
                energy M.V ε (trialGradient r ς p Z χ ε) ≠ ⊤ ∧
                flowResistance M.V ε (tubeCurrent r T χ ε) univ ≠ ⊤ ∧
                |(energy M.V ε (trialGradient r ς p Z χ ε)).toReal / saddleK M.V ε -
                    (1 - M.c / (M.profile.a * M.b) * ε)| ≤ C * (ε : ℝ) ^ 2 ∧
                |(flowResistance M.V ε (tubeCurrent r T χ ε) univ).toReal * saddleK M.V ε -
                    (1 + M.c / (M.profile.a * M.b) * ε)| ≤ C * (ε : ℝ) ^ 2 ∧
                energy M.V ε (patchField r ς p Z χ ε) ≤
                  ENNReal.ofReal (C * (ε : ℝ) * Real.exp (-(M.V.U M.V.z + δ) / ε)) ∧
                flowResistance M.V ε (tubeCurrent r T χ ε) (tubeImage T \ neck M.V r) ≤
                  ENNReal.ofReal (C * Real.exp ((M.V.U M.V.z - δ) / ε)) := by
  obtain ⟨r₀, hr₀, hchoice⟩ := exists_exact_neck_admissible_below M
  refine ⟨r₀, hr₀, fun Tm hTA hTB => ?_⟩
  obtain ⟨rE, hrE, henergy⟩ := Competitor.trial_first_order M Tm
  obtain ⟨rR, hrR, hresistance⟩ := Competitor.total_resistance_first_order M Tm
  obtain ⟨rA, hrA, haccess⟩ := competitor_access_resistance M Tm
  let R := min rE (min rR rA)
  have hR : 0 < R := lt_min hrE (lt_min hrR hrA)
  obtain ⟨l, t, hD, r, hr, hbox, ς, hς, p, hp, Z, T, χ, hχ,
    CP, hCP, δP, hδP, hpatch⟩ := hchoice Tm hTA hTB R hR
  obtain ⟨CE, hCE, εE, hεE, hE⟩ := henergy r (hr.trans (min_le_left _ _))
    l t hD hbox ς hς p hp Z χ hχ
  obtain ⟨CR, hCR, εR, hεR, hRR⟩ := hresistance r
    (hr.trans ((min_le_right _ _).trans (min_le_left _ _))) l t hD hbox ς hς T χ hχ
  obtain ⟨CA, hCA, δA, hδA, εA, hεA, hAA⟩ := haccess r
    (hr.trans ((min_le_right _ _).trans (min_le_right _ _))) ς hς T χ hχ
  let C := CE + CR + CP + CA
  let δ := min δP δA
  have hC : 0 < C := by dsimp only [C]; positivity
  have hδ : 0 < δ := lt_min hδP hδA
  have hCE' : CE ≤ C := by dsimp only [C]; linarith only [hCR, hCP, hCA]
  have hCR' : CR ≤ C := by dsimp only [C]; linarith only [hCE, hCP, hCA]
  have hCP' : CP ≤ C := by dsimp only [C]; linarith only [hCE, hCR, hCA]
  have hCA' : CA ≤ C := by dsimp only [C]; linarith only [hCE, hCR, hCP]
  refine ⟨r, ς, hς, p, hp, Z, T, χ, hχ, C, hC, δ, hδ,
    min εE (min εR εA), lt_min hεE (lt_min hεR hεA), fun ε hεsmall => ?_⟩
  obtain ⟨hadm, hEf, hEe⟩ := hE ε (hεsmall.trans (min_le_left _ _))
  obtain ⟨hRf, hRe⟩ := hRR ε
    (hεsmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hAbound := hAA ε (hεsmall.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hPbound := (hpatch ε).2.2
  refine ⟨hadm, hEf, hRf,
    hEe.trans (mul_le_mul_of_nonneg_right hCE' (sq_nonneg _)),
    hRe.trans (mul_le_mul_of_nonneg_right hCR' (sq_nonneg _)), ?_, ?_⟩
  · apply hPbound.trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : Real.exp (-(M.V.U M.V.z + δP) / (ε : ℝ)) ≤
        Real.exp (-(M.V.U M.V.z + δ) / ε) := Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right
        (neg_le_neg (add_le_add le_rfl (min_le_left _ _))) ε.property.1.le)
    exact mul_le_mul (mul_le_mul_of_nonneg_right hCP' ε.property.1.le)
      hexp (Real.exp_pos _).le (mul_nonneg hC.le ε.property.1.le)
  · apply hAbound.trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : Real.exp ((M.V.U M.V.z - δA) / (ε : ℝ)) ≤
        Real.exp ((M.V.U M.V.z - δ) / ε) := Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (sub_le_sub_left (min_le_right _ _) _) ε.property.1.le)
    exact mul_le_mul hCA' hexp (Real.exp_pos _).le hC.le

end EyringKramer.Sharpness

end
