/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Capacity.Trial
import EyringKramer.Capacity.LongitudinalEnergy
import EyringKramer.Capacity.Normalization
import EyringKramer.Capacity.PatchEnergy
import EyringKramer.Capacity.PatchField
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.Geometry.AxisGaussian
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-! # The energy of the patched capacity competitor

The longitudinal energy, patch energy, and cross-term estimates bound the trial energy above by
the saddle prefactor with a relative correction of order `ε`.
-/

public section

open MeasureTheory Set Matrix
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer

/--
After division by the saddle prefactor, a fixed potential gap absorbs the power of the noise,
leaving an exponential with half the gap.
-/
private theorem patch_bound_div_saddleK {d : ℕ} {V : EKPotential d} (Tm : Terminals V)
    {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : Ioc (0 : ℝ) 1, 0 < saddleK V ε ∧
      A * (ε : ℝ) * Real.exp (-(V.U V.z + δ) / ε) / saddleK V ε ≤
        B * Real.exp (-(δ / 2) / ε) := by
  let σ : ℝ := (d : ℝ) / 2
  let K₀ := (2 * Real.pi) ^ σ / (2 * Real.pi) *
    (saddleLam V / Real.sqrt |(hessianMatrix V.U V.isEKPotential.smooth V.z).det|)
  have hK₀ : 0 < K₀ := by
    have hLam := (saddleAxis_spec V).1
    have hdet := abs_pos.mpr V.isEKPotential.det_z_ne_zero
    dsimp only [K₀]
    positivity
  obtain ⟨M, hM, hpoly⟩ := TauCeti.exists_rpow_mul_exp_neg_mul_le
    (show 0 ≤ σ by dsimp only [σ]; positivity) (half_pos hδ)
  refine ⟨A / K₀ * M, by positivity, fun ε => ?_⟩
  have hε := ε.property.1
  have hK : saddleK V ε = K₀ * (ε : ℝ) ^ σ * Real.exp (-V.U V.z / ε) := by
    rw [saddle_capacity_normalization Tm ε,
      Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi) hε.le]
    dsimp only [K₀, σ]
    ring
  refine ⟨by rw [hK]; positivity, ?_⟩
  have hpolyε : (ε : ℝ) ^ (-σ) * Real.exp (-(δ / 2) / ε) ≤ M := by
    simpa only [Real.rpow_neg_eq_inv_rpow, div_eq_mul_inv, neg_mul] using
      hpoly ((ε : ℝ)⁻¹) (inv_nonneg.mpr hε.le)
  have hphase : Real.exp (-(V.U V.z + δ) / ε) =
      Real.exp (-V.U V.z / ε) * Real.exp (-(δ / 2) / ε) * Real.exp (-(δ / 2) / ε) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = (ε : ℝ) * (A / K₀) * ((ε : ℝ) ^ (-σ) * Real.exp (-(δ / 2) / ε)) *
          Real.exp (-(δ / 2) / ε) := by
      rw [hK, hphase, Real.rpow_neg hε.le]
      field_simp [hK₀.ne', (Real.rpow_pos_of_pos hε σ).ne', Real.exp_ne_zero]
    _ ≤ 1 * (A / K₀) * M * Real.exp (-(δ / 2) / ε) := by
      gcongr
      exact ε.property.2
    _ = _ := by rw [one_mul]

/--
For every fixed sufficiently small neck scale and admissible trial data, Cauchy–Schwarz bounds
the cross term. The patch energy and cross term are exponentially small relative to
`saddleK V ε`, and the total trial energy is at most
`ENNReal.ofReal (saddleK V ε * (1 + C * ε))` for small noise.
-/
theorem trial_energy_asymptotic_upper {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∀ ς : ℝ, IsWellAOrientation V ς →
      ∀ p : ℝ → ℝ, IsNeckProfile (neckj V r) p →
      ∀ Z : Separator V Tm r ς p, ∀ χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ,
        IsTransverseCutoff V r χ →
      ∃ C c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |energyForm V ε (longitudinalField V r ς χ ε) (patchField r ς p Z χ ε)| ≤
          Real.sqrt (energyForm V ε (longitudinalField V r ς χ ε)
            (longitudinalField V r ς χ ε)) *
          Real.sqrt (energyForm V ε (patchField r ς p Z χ ε) (patchField r ς p Z χ ε)) ∧
        energyForm V ε (patchField r ς p Z χ ε) (patchField r ς p Z χ ε) / saddleK V ε ≤
          C * Real.exp (-c / ε) ∧
        |energyForm V ε (longitudinalField V r ς χ ε) (patchField r ς p Z χ ε)| /
          saddleK V ε ≤ C * Real.exp (-c / ε) ∧
        energy V ε (trialGradient r ς p Z χ ε) ≤ ENNReal.ofReal (saddleK V ε * (1 + C * ε)) := by
  obtain ⟨r₀, hr₀, hlong⟩ := longitudinal_energy_asymptotic Tm
  refine ⟨r₀, hr₀, fun r hr ς hς p hp Z χ hχ => ?_⟩
  obtain ⟨hlongEnergy, A, _, ε₀, _, hε₀, hlongRatio⟩ := hlong r hr ς hς p hp Z χ hχ
  obtain ⟨P, δ, hδ, hpatchEnergy⟩ := patch_energy_exponentially_small Tm r ς hς p hp Z χ hχ
  have hweak := (trial_gradient_patch_spec Tm r ς hς p hp Z χ hχ).1
  obtain ⟨B, hB, hpatchRatio⟩ := patch_bound_div_saddleK Tm (abs_nonneg P) hδ
  let c := δ / 4
  let M := 1 + |A| + B
  let C := max M (|A| + 3 * M / c)
  have hc : 0 < c := by dsimp only [c]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨C, c, ε₀, hc, hε₀, fun ε hεsmall => ?_⟩
  let L := longitudinalField V r ς χ ε
  let Y := patchField r ς p Z χ ε
  let μ := gibbs V ε
  let K := saddleK V ε
  let q := Real.exp (-c / ε)
  have hsum : trialGradient r ς p Z χ ε = L + Y := rfl
  have hε := ε.property.1
  have hK : 0 < K := (hpatchRatio ε).1
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
    hε.le)
  have hq₂ : Real.exp (-(δ / 2) / (ε : ℝ)) = q ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    dsimp only [c]
    ring
  have hmL : AEStronglyMeasurable L μ :=
    (measurable_longitudinalField V r ς χ hχ.1.continuous ε).aestronglyMeasurable
  have hmY : AEStronglyMeasurable Y μ := by
    have hm := (hweak ε).2.1.aestronglyMeasurable.mono_ac (gibbs_absolutelyContinuous V ε)
    rw [hsum] at hm
    simpa only [add_sub_cancel_left] using hm.sub hmL
  have hL : MemLp L 2 μ := memLp_two_of_energy_lt_top hmL
    ((hlongEnergy ε).trans_lt ENNReal.ofReal_lt_top)
  have hY : MemLp Y 2 μ := memLp_two_of_energy_lt_top hmY
    ((hpatchEnergy ε).trans_lt ENNReal.ofReal_lt_top)
  have hLbound : energyForm V ε L L ≤ K * (1 + |A| * (ε : ℝ)) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [← energy_eq_ofReal_energyForm V ε hL, hlongEnergy ε]
    apply ENNReal.ofReal_le_ofReal
    have hratio := (abs_le.mp (hlongRatio ε hεsmall).1).2
    rw [mul_comm K]
    apply (div_le_iff₀ hK).mp
    have hA := mul_le_mul_of_nonneg_right (le_abs_self A) hε.le
    linarith only [hratio, hA]
  have hLuniform : energyForm V ε L L ≤ K * M := by
    refine hLbound.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
    dsimp only [M]
    have hA := mul_le_mul_of_nonneg_left ε.property.2 (abs_nonneg A)
    rw [mul_one] at hA
    linarith only [hA, hB]
  have hYraw : energyForm V ε Y Y ≤ |P| * (ε : ℝ) * Real.exp (-(V.U V.z + δ) / ε) := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [← energy_eq_ofReal_energyForm V ε hY]
    exact (hpatchEnergy ε).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_abs_self P))
  have hYbound : energyForm V ε Y Y / K ≤ B * q ^ 2 := by
    rw [← hq₂]
    exact (div_le_div_of_nonneg_right hYraw hK.le).trans (hpatchRatio ε).2
  have hYuniform : energyForm V ε Y Y ≤ (K * M) * q ^ 2 := by
    have hBM : B ≤ M := by dsimp only [M]; linarith only [abs_nonneg A]
    calc
      _ ≤ B * q ^ 2 * K := (div_le_iff₀ hK).mp hYbound
      _ ≤ M * q ^ 2 * K := by gcongr
      _ = _ := by ring
  let cs := integral_and_form_cauchy_schwarz.{0, 0, 0}.1 (E := EuclideanSpace ℝ (Fin d)) μ
  obtain ⟨_, hcs⟩ := cs L Y hL hY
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
  have hC : M ≤ C := le_max_left _ _
  have hrelative : ∀ t : ℝ, t ≤ K * M * q → t / K ≤ C * q := by
    intro t ht
    apply (div_le_iff₀ hK).2
    calc
      t ≤ K * M * q := ht
      _ = M * q * K := by ring
      _ ≤ C * q * K := by gcongr
  refine ⟨hcross, hrelative _ hpatchUniform, hrelative _ hcrossUniform, ?_⟩
  rw [hsum, energy_eq_ofReal_energyForm V ε (hL.add hY)]
  apply ENNReal.ofReal_le_ofReal
  have hexpand : energyForm V ε (L + Y) (L + Y) =
      energyForm V ε L L + 2 * energyForm V ε L Y + energyForm V ε Y Y :=
    energyForm_add_add_self V ε hL hY
  have htail : M * q ≤ (M / c) * (ε : ℝ) := by
    calc
      _ ≤ M * ((ε : ℝ) / c) := mul_le_mul_of_nonneg_left (exp_neg_div_le_div hc hε) hM
      _ = _ := by ring
  rw [hexpand]
  calc
    _ ≤ K * (1 + |A| * (ε : ℝ)) + 2 * (K * M * q) + K * M * q :=
      add_le_add (add_le_add hLbound
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcrossUniform) zero_le_two))
        hpatchUniform
    _ = K * (1 + |A| * (ε : ℝ) + 3 * (M * q)) := by ring
    _ ≤ K * (1 + C * (ε : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      calc
        _ ≤ 1 + |A| * (ε : ℝ) + 3 * ((M / c) * (ε : ℝ)) := by gcongr
        _ = 1 + (|A| + 3 * M / c) * (ε : ℝ) := by ring
        _ ≤ _ := by
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le)

end EyringKramer

end
