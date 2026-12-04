/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.ExactAdmissibility
public import EyringKramer.Examples.Quartic.ExactLongitudinalEnergy
public import EyringKramer.Examples.Quartic.ExactPatchEnergy
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz

/-!
# Exponential relative error of the exact-profile trial energy

The longitudinal energy estimate and the patch gap give the trial energy with
exponentially small relative error from `capacityLeading`.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer.Quartic

/-- For sufficiently small neck scales, the trial energy is finite and its ratio
to `capacityLeading` differs from one by an exponentially small error. -/
theorem exact_trial_energy_relative (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) (Tm : Terminals V) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∀ ς : ℝ, IsWellAOrientation V ς →
      ∀ p : ℝ → ℝ, IsNeckProfile (neckj V r) p →
      ∀ Z : Separator V Tm r ς p, ∀ χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ,
      IsTransverseCutoff V r χ → ∀ ℓ : Ioo (0 : ℝ) (1 / 2),
      (ℓ : ℝ) = neckj V r → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ ε : Ioc (0 : ℝ) 1, energy V ε (trialGradient r ς p Z χ ℓ ε) ≠ ⊤ ∧
        |(energy V ε (trialGradient r ς p Z χ ℓ ε)).toReal /
          capacityLeading ℓ ε - 1| ≤ C * Real.exp (-c / ε) := by
  obtain ⟨r₀, hr₀, hadm⟩ := exact_trial_potential_admissible Tm
  refine ⟨r₀, hr₀, fun r hr ς hς p hp Z χ hχ ℓ hℓ => ?_⟩
  obtain ⟨A, a, hApos, ha, hlong⟩ :=
    exact_longitudinal_energy_relative V hU hA Tm r ς hς.1 χ hχ ℓ hℓ
  obtain ⟨B, b, hB, hb, hpatch⟩ :=
    exact_patch_energy_relative V hU hA Tm r ς hς p hp Z χ hχ ℓ hℓ
  let c := min a (b / 2)
  let M := 1 + A + B
  have hc : 0 < c := lt_min ha (half_pos hb)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨A + 3 * M, c, by dsimp only [M]; positivity, hc, fun ε => ?_⟩
  let L := longitudinalField r ς χ ℓ ε
  let Y := patchField r ς p Z χ ℓ ε
  let μ := gibbs V ε
  let K := capacityLeading ℓ ε
  let q := Real.exp (-c / ε)
  have hsum : trialGradient r ς p Z χ ℓ ε = L + Y := rfl
  have hε := ε.property.1
  have hK : 0 < K := capacityLeading_pos ℓ ε
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) hε.le)
  have hlongexp : Real.exp (-a / (ε : ℝ)) ≤ q :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (neg_le_neg (min_le_left _ _)) hε.le)
  have hpatchexp : Real.exp (-b / (ε : ℝ)) ≤ q ^ 2 := by
    rw [sq, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hcb : 2 * c ≤ b := by
      have hh : c ≤ b / 2 := min_le_right _ _
      linarith only [hh]
    calc
      _ ≤ -(2 * c) / (ε : ℝ) :=
        div_le_div_of_nonneg_right (neg_le_neg hcb) hε.le
      _ = _ := by ring
  have hL : MemLp L 2 μ := exact_longitudinal_memLp V hU hA r ς hς.1 χ hχ ℓ hℓ ε
  have hG := (hadm r hr ς hς p hp Z χ hχ ℓ hℓ ε).2.2.1.2.2
  have hY : MemLp Y 2 μ := by
    have heq : trialGradient r ς p Z χ ℓ ε - L = Y := by rw [hsum]; abel
    exact heq ▸ hG.sub hL
  have hLL := energy_eq_ofReal_energyForm V ε hL
  have hYY := energy_eq_ofReal_energyForm V ε hY
  have hLLnonneg : 0 ≤ energyForm V ε L L := by
    unfold energyForm
    exact mul_nonneg hε.le (integral_nonneg fun x => real_inner_self_nonneg)
  have hYYnonneg : 0 ≤ energyForm V ε Y Y := by
    unfold energyForm
    exact mul_nonneg hε.le (integral_nonneg fun x => real_inner_self_nonneg)
  have hlongRatio : |energyForm V ε L L / K - 1| ≤ A * q := by
    have hh := (hlong ε).2
    rw [hLL, ENNReal.toReal_ofReal hLLnonneg] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hlongexp hApos.le)
  have hLuniform : energyForm V ε L L ≤ K * M := by
    have hh := (abs_le.mp hlongRatio).2
    have hAq := mul_le_mul_of_nonneg_left hq₁ hApos.le
    have hratio : energyForm V ε L L / K ≤ M := by
      dsimp only [M]
      linarith only [hh, hAq, hB]
    exact (div_le_iff₀ hK).mp hratio |>.trans_eq (mul_comm M K)
  have hYuniform : energyForm V ε Y Y ≤ (K * M) * q ^ 2 := by
    have hh := hpatch ε
    rw [hYY] at hh
    have hraw : energyForm V ε Y Y ≤ K * (B * Real.exp (-b / ε)) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hh
    have hBM : B ≤ M := by dsimp only [M]; linarith only [hApos]
    calc
      _ ≤ K * (B * Real.exp (-b / ε)) := hraw
      _ ≤ K * (M * q ^ 2) := mul_le_mul_of_nonneg_left
        (mul_le_mul hBM hpatchexp (Real.exp_pos _).le hM) hK.le
      _ = _ := by ring
  let cs := integral_and_form_cauchy_schwarz.{0, 0, 0}.1 (E := EuclideanSpace ℝ (Fin 2)) μ
  have hcs := (cs L Y hL hY).2
  have hcross : |energyForm V ε L Y| ≤
      Real.sqrt (energyForm V ε L L) * Real.sqrt (energyForm V ε Y Y) := by
    simp only [energyForm, abs_mul, abs_of_pos hε, real_inner_self_eq_norm_sq,
      Real.sqrt_mul hε.le]
    calc
      _ ≤ (ε : ℝ) * ∫ x, |⟪L x, Y x⟫| ∂μ := by
        apply mul_le_mul_of_nonneg_left _ hε.le
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := μ) (fun x => ⟪L x, Y x⟫)
      _ ≤ (ε : ℝ) * (Real.sqrt (∫ x, ‖L x‖ ^ 2 ∂μ) *
          Real.sqrt (∫ x, ‖Y x‖ ^ 2 ∂μ)) := mul_le_mul_of_nonneg_left hcs hε.le
      _ = _ := by
        nth_rw 1 [← Real.mul_self_sqrt hε.le]
        ring
  have hcrossUniform : |energyForm V ε L Y| ≤ K * M * q := by
    calc
      _ ≤ Real.sqrt (K * M) * Real.sqrt ((K * M) * q ^ 2) :=
        hcross.trans (mul_le_mul (Real.sqrt_le_sqrt hLuniform) (Real.sqrt_le_sqrt hYuniform)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = _ := by
        rw [Real.sqrt_mul (mul_nonneg hK.le hM), Real.sqrt_sq hq, ← mul_assoc,
          Real.mul_self_sqrt (mul_nonneg hK.le hM)]
  have hqSq : q ^ 2 ≤ q := by
    rw [sq]
    exact mul_le_of_le_one_right hq hq₁
  have hpatchUniform : energyForm V ε Y Y ≤ K * M * q :=
    hYuniform.trans (mul_le_mul_of_nonneg_left hqSq (mul_nonneg hK.le hM))
  have hexpand := energyForm_add_add_self V ε hL hY
  have hcrossRatio : |energyForm V ε L Y / K| ≤ M * q := by
    rw [abs_div, abs_of_pos hK]
    apply (div_le_iff₀ hK).mpr
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hcrossUniform
  have hpatchRatio : |energyForm V ε Y Y / K| ≤ M * q := by
    rw [abs_of_nonneg (div_nonneg hYYnonneg hK.le)]
    apply (div_le_iff₀ hK).mpr
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hpatchUniform
  have hGG := energy_eq_ofReal_energyForm V ε (hL.add hY)
  have hGGnonneg : 0 ≤ energyForm V ε (L + Y) (L + Y) := by
    unfold energyForm
    exact mul_nonneg hε.le (integral_nonneg fun x => real_inner_self_nonneg)
  refine ⟨by rw [hsum, hGG]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [hsum, hGG, ENNReal.toReal_ofReal hGGnonneg, hexpand]
  calc
    _ = |(energyForm V ε L L / K - 1) +
        2 * (energyForm V ε L Y / K) + energyForm V ε Y Y / K| := by congr 1; ring
    _ ≤ |energyForm V ε L L / K - 1| +
        2 * |energyForm V ε L Y / K| + |energyForm V ε Y Y / K| := by
      exact (abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans_eq (by
          simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])) le_rfl)
    _ ≤ A * q + 2 * (M * q) + M * q := by gcongr
    _ = _ := by ring

end EyringKramer.Quartic

end
