/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.ExactTrialEnergy
public import EyringKramer.Examples.Quartic.ExactTotalResistance
import EyringKramer.Capacity.Thomson
import EyringKramer.Capacity.TransverseCutoff
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.Passage.Profile
import EyringKramer.Passage.SaddlePassage
import EyringKramer.Geometry.AxisGaussian

/-!
# Exact quartic capacity competitors

The exact longitudinal phase removes the local Taylor error from the capacity estimates.
Only fixed-gap truncation and patch contributions remain.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer.Quartic

/-- The exact-profile trial and unit current give exponential relative capacity error. -/
theorem exact_profile_competitors (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) :
    ∃ r₀ > 0, ∀ Tm : Terminals V, Tm.A ⊆ Metric.ball V.mA r₀ →
      Tm.B ⊆ Metric.ball V.mB r₀ →
      ∃ (r : {r : ℝ // IsNeckScale V r}) (ℓ : Ioo (0 : ℝ) (1 / 2))
        (ς : ℝ) (p : ℝ → ℝ),
        (ℓ : ℝ) = neckj V r ∧ IsWellAOrientation V ς ∧
        IsNeckProfile (neckj V r) p ∧
        ∃ (T : AccessTube V Tm r ς) (Z : Separator V Tm r ς p)
          (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ), IsTransverseCutoff V r χ ∧
          ∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧
          ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            IsCapacityAdmissible Tm ε (Quartic.trialPotential r ς p Z χ ℓ ε)
              (Quartic.trialGradient r ς p Z χ ℓ ε) ∧
            (∀ (u : EuclideanSpace ℝ (Fin 2) → ℝ)
              (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
              IsCapacityAdmissible Tm ε u g →
              Integrable (fun x => ⟪tubeCurrent r T χ ε x, g x⟫) ∧
                (∫ x, ⟪tubeCurrent r T χ ε x, g x⟫) = -1) ∧
            energy V ε (Quartic.trialGradient r ς p Z χ ℓ ε) ≠ ⊤ ∧
            |(energy V ε (Quartic.trialGradient r ς p Z χ ℓ ε)).toReal /
                capacityLeading ℓ ε - 1| ≤ C * Real.exp (-c / ε) ∧
            energy V ε (Quartic.patchField r ς p Z χ ℓ ε) ≤
              ENNReal.ofReal (capacityLeading ℓ ε * (C * Real.exp (-c / ε))) ∧
            flowResistance V ε (tubeCurrent r T χ ε) univ ≠ ⊤ ∧
            |(flowResistance V ε (tubeCurrent r T χ ε) univ).toReal *
                capacityLeading ℓ ε - 1| ≤ C * Real.exp (-c / ε) ∧
            flowResistance V ε (tubeCurrent r T χ ε) (T.Ψ '' accessParameterSet T) *
                ENNReal.ofReal (capacityLeading ℓ ε) ≤
              ENNReal.ofReal (C * Real.exp (-c / ε)) ∧
            capacity Tm ε ≠ ⊤ ∧
            |(capacity Tm ε).toReal / capacityLeading ℓ ε - 1| ≤
              C * Real.exp (-c / ε) := by
  refine ⟨1, zero_lt_one, fun Tm _hTA _hTB => ?_⟩
  obtain ⟨rP, hrP, hpassage⟩ := exists_saddle_passage Tm
  obtain ⟨rD, hrD, hadm⟩ := exact_trial_potential_admissible Tm
  obtain ⟨rE, hrE, henergy⟩ := exact_trial_energy_relative V hU hA Tm
  obtain ⟨rR, hrR, hresistance⟩ := exact_total_resistance_relative V hU hA Tm
  obtain ⟨rA, hrA, haccess⟩ := exact_access_resistance_relative V hU hA Tm
  have hLam := (saddleAxis_spec V).1
  let ρ := min rP (min rD (min rE (min rR (min rA (saddleLam V)))))
  have hρ : 0 < ρ := lt_min hrP (lt_min hrD (lt_min hrE (lt_min hrR (lt_min hrA hLam))))
  have hρP : ρ ≤ rP := min_le_left _ _
  have hρD : ρ ≤ rD := (min_le_right _ _).trans (min_le_left _ _)
  have hρE : ρ ≤ rE := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hρR : ρ ≤ rR := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hρA : ρ ≤ rA := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hρLam : ρ ≤ saddleLam V := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨hr, _, ⟨ς, hς, ⟨T⟩, hseparator⟩, _⟩ := hpassage ρ ⟨hρ, hρP⟩
  let r : {r : ℝ // IsNeckScale V r} := ⟨ρ, hr⟩
  have hj : 0 < neckj V r := Real.sqrt_pos.mpr
    (div_pos hρ (mul_pos (by norm_num) hLam))
  have hjlt : neckj V r < 1 / 2 := by
    apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 2)).mpr
    apply (div_lt_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 8) hLam)).mpr
    change ρ < (1 / 2 : ℝ) ^ 2 * (8 * saddleLam V)
    nlinarith only [hρLam, hLam]
  let ℓ : Ioo (0 : ℝ) (1 / 2) := ⟨neckj V r, hj, hjlt⟩
  obtain ⟨p, hp⟩ := exists_isNeckProfile hj
  obtain ⟨Z⟩ := hseparator p hp
  obtain ⟨χ, hχ⟩ := (exists_transverse_cutoff V r).1
  obtain ⟨CE, cE, hCE, hcE, hE⟩ := henergy r hρE ς hς p hp Z χ hχ ℓ rfl
  obtain ⟨CP, cP, hCP, hcP, hP⟩ :=
    exact_patch_energy_relative V hU hA Tm r ς hς p hp Z χ hχ ℓ rfl
  obtain ⟨CR, cR, εR, hCR, hcR, hεR, hR⟩ := hresistance r hρR ς hς T χ hχ ℓ rfl
  obtain ⟨CA, cA, εA, hCA, hcA, hεA, hAccess⟩ := haccess r hρA ς hς T χ hχ ℓ
  let C := CE + CP + CR + CA + 1
  let c := min (min cE cP) (min cR cA)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hc : 0 < c := lt_min (lt_min hcE hcP) (lt_min hcR hcA)
  have hCE' : CE ≤ C := by dsimp only [C]; linarith only [hCP, hCR, hCA]
  have hCP' : CP ≤ C := by dsimp only [C]; linarith only [hCE, hCR, hCA]
  have hCR' : CR ≤ C := by dsimp only [C]; linarith only [hCE, hCP, hCA]
  have hCA' : CA ≤ C := by dsimp only [C]; linarith only [hCE, hCP, hCR]
  have hcE' : c ≤ cE := (min_le_left _ _).trans (min_le_left _ _)
  have hcP' : c ≤ cP := (min_le_left _ _).trans (min_le_right _ _)
  have hcR' : c ≤ cR := (min_le_right _ _).trans (min_le_left _ _)
  have hcA' : c ≤ cA := (min_le_right _ _).trans (min_le_right _ _)
  let ε₀ := min (min εR εA) (c / (C + 1))
  have hε₀ : 0 < ε₀ := lt_min (lt_min hεR hεA) (by positivity)
  refine ⟨r, ℓ, ς, p, rfl, hς, hp, T, Z, χ, hχ, C, c, ε₀, hC, hc, hε₀,
    fun ε hεsmall => ?_⟩
  let K := capacityLeading ℓ ε
  let q := Real.exp (-c / ε)
  let R := flowResistance V ε (tubeCurrent r T χ ε) univ
  have hK : 0 < K := capacityLeading_pos ℓ ε
  have hq : 0 < q := Real.exp_pos _
  have hwiden {A a : ℝ} (hAC : A ≤ C) (hca : c ≤ a) :
      A * Real.exp (-a / ε) ≤ C * q :=
    mul_le_mul hAC (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hca) ε.property.1.le)) (Real.exp_pos _).le hC.le
  have hAdm := (hadm r hρD ς hς p hp Z χ hχ ℓ rfl ε).2.2
  obtain ⟨hEf, hEe⟩ := hE ε
  obtain ⟨hRf, hRe⟩ := hR ε
    (hεsmall.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hEbound := hEe.trans (hwiden hCE' hcE')
  have hRbound := hRe.trans (hwiden hCR' hcR')
  have hPbound : energy V ε (patchField r ς p Z χ ℓ ε) ≤
      ENNReal.ofReal (K * (C * q)) := (hP ε).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hwiden hCP' hcP') hK.le))
  have hAbound : flowResistance V ε (tubeCurrent r T χ ε) (T.Ψ '' accessParameterSet T) *
      ENNReal.ofReal K ≤ ENNReal.ofReal (C * q) :=
    (hAccess ε (hεsmall.trans ((min_le_left _ _).trans (min_le_right _ _)))).trans
      (ENNReal.ofReal_le_ofReal (hwiden hCA' hcA'))
  have hEU : (energy V ε (trialGradient r ς p Z χ ℓ ε)).toReal ≤ K * (1 + C * q) := by
    have hh := (abs_le.mp hEbound).2
    rw [mul_comm K]
    apply (div_le_iff₀ hK).mp
    linarith only [hh]
  have hcapU : capacity Tm ε ≤ ENNReal.ofReal (K * (1 + C * q)) := by
    apply (capacity_le_energy hAdm).trans
    rw [← ENNReal.ofReal_toReal hEf]
    exact ENNReal.ofReal_le_ofReal hEU
  have hcapfinite : capacity Tm ε ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hcapU
  have hqε : q ≤ (ε : ℝ) / c := exp_neg_div_le_div hc ε.property.1
  have hCq : C * q ≤ 1 := by
    have hεc := (le_div_iff₀ (by positivity : 0 < C + 1)).mp
      (hεsmall.trans (min_le_right _ _))
    calc
      _ ≤ C * ((ε : ℝ) / c) := mul_le_mul_of_nonneg_left hqε hC.le
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hc).mpr
        nlinarith only [hεc, ε.property.1]
  have hfactor : 0 ≤ 1 - C * q := sub_nonneg.mpr hCq
  have hRnorm : R * ENNReal.ofReal K ≤ ENNReal.ofReal (1 + C * q) := by
    dsimp only [R]
    rw [← ENNReal.ofReal_toReal hRf, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by
      have hh := (abs_le.mp hRbound).2
      linarith only [hh])
  have hcapL : ENNReal.ofReal (K * (1 - C * q)) ≤ capacity Tm ε := by
    refine le_trans ?_ (capacity_thomson_lower Tm r ς hς T χ hχ ε)
    apply ENNReal.le_inv_iff_mul_le.mpr
    calc
      _ = (R * ENNReal.ofReal K) * ENNReal.ofReal (1 - C * q) := by
        dsimp only [R]
        rw [ENNReal.ofReal_mul' hfactor]
        ac_rfl
      _ ≤ ENNReal.ofReal (1 + C * q) * ENNReal.ofReal (1 - C * q) :=
        mul_le_mul_left hRnorm _
      _ ≤ 1 := by
        rw [← ENNReal.ofReal_mul' hfactor, ← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        nlinarith only [sq_nonneg (C * q)]
  have hupperReal : (capacity Tm ε).toReal ≤ K * (1 + C * q) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hcapU
  have hlowerReal : K * (1 - C * q) ≤ (capacity Tm ε).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hcapfinite).mp hcapL
  have hupperRatio : (capacity Tm ε).toReal / K ≤ 1 + C * q :=
    (div_le_iff₀ hK).mpr (by simpa only [mul_comm] using hupperReal)
  have hlowerRatio : 1 - C * q ≤ (capacity Tm ε).toReal / K :=
    (le_div_iff₀ hK).mpr (by simpa only [mul_comm] using hlowerReal)
  refine ⟨hAdm, ?_, hEf, hEbound, hPbound, hRf, hRbound, hAbound, hcapfinite,
    abs_le.mpr ⟨by linarith only [hlowerRatio], by linarith only [hupperRatio]⟩⟩
  intro u g hu
  obtain ⟨hi, _, _, heq, hunit⟩ := tube_current_unit_pairing Tm r ς hς T χ hχ ε u g hu
  exact ⟨by simpa only [real_inner_comm] using hi,
    by simpa only [real_inner_comm] using heq.trans hunit⟩

end EyringKramer.Quartic

end
