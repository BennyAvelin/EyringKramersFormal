/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Capacity.UnitPairing
import EyringKramer.Capacity.TubeCurrentMeasurable
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz

/-! # Thomson's lower bound for capacity

The unit-current pairing and Cauchy–Schwarz with reciprocal Gibbs weights bound capacity below
by the inverse resistance. All energies remain in `ℝ≥0∞`.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer

/--
For an admissible orientation and transverse cutoff, the inverse total resistance of the tube
current bounds `capacity Tm ε` from below in `ℝ≥0∞`.
-/
theorem capacity_thomson_lower {d : ℕ} {V : EKPotential d} (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (hς : IsWellAOrientation V ς)
    (T : AccessTube V Tm r ς) (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsTransverseCutoff V r χ) (ε : Ioc (0 : ℝ) 1) :
    (flowResistance V ε (tubeCurrent r T χ ε) univ)⁻¹ ≤ capacity Tm ε := by
  by_cases hres : flowResistance V ε (tubeCurrent r T χ ε) univ = ∞
  · rw [hres, ENNReal.inv_top]
    exact bot_le
  rw [capacity_eq_iInf_energy]
  refine le_iInf fun u => le_iInf fun g => le_iInf fun hu => ?_
  let j := tubeCurrent r T χ ε
  have hj : Measurable j := measurable_tubeCurrent r T χ hχ ε
  have hg := hu.1.2.2.aestronglyMeasurable.mono_ac
    (volume_absolutelyContinuous_gibbs V ε)
  obtain ⟨_, v, _, hpair, hv⟩ := tube_current_unit_pairing Tm r ς hς T χ hχ ε u g hu
  have hunit : (∫ x, ⟪g x, j x⟫) = -1 := hpair.trans hv
  let w := fun x => ENNReal.ofReal (gibbsDensity V ε x)
  let w' := fun x => ENNReal.ofReal (Real.exp (V.U x / ε))
  have hw : Measurable w := (continuous_gibbsDensity V ε).measurable.ennreal_ofReal
  let f := fun x => Real.exp ((-V.U x / ε) / 2) • g x
  let k := fun x => Real.exp ((V.U x / ε) / 2) • j x
  have hexpsq (t : ℝ) :
      ENNReal.ofReal (Real.exp (t / 2)) ^ 2 = ENNReal.ofReal (Real.exp t) := by
    rw [pow_two, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_halves]
  have hfnorm (x : EuclideanSpace ℝ (Fin d)) :
      ‖f x‖ₑ ^ 2 = w x * ‖g x‖ₑ ^ 2 := by
    rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (Real.exp_pos _).le, hexpsq]
    rfl
  have hknorm (x : EuclideanSpace ℝ (Fin d)) :
      ‖k x‖ₑ ^ 2 = w' x * ‖j x‖ₑ ^ 2 := by
    rw [eNorm_smul, mul_pow, Real.eNorm_eq_ofReal (Real.exp_pos _).le, hexpsq]
  have hfmeas : AEStronglyMeasurable f volume :=
    (Continuous.aestronglyMeasurable
      ((V.isEKPotential.smooth.continuous.neg.div_const _).div_const _).rexp).smul hg
  have hkmeas : AEStronglyMeasurable k volume :=
    (Continuous.aestronglyMeasurable
      ((V.isEKPotential.smooth.continuous.div_const _).div_const _).rexp).smul
        hj.aestronglyMeasurable
  have hflint : (∫⁻ x, ‖f x‖ₑ ^ 2) = ∫⁻ x, ‖g x‖ₑ ^ 2 ∂gibbs V ε := by
    rw [gibbs_eq_withDensity,
      lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable (hg.eNorm.pow_const 2)]
    exact lintegral_congr hfnorm
  have hklint : (∫⁻ x, ‖k x‖ₑ ^ 2) = ∫⁻ x, w' x * ‖j x‖ₑ ^ 2 :=
    lintegral_congr hknorm
  have hfinite : (∫⁻ x, w' x * ‖j x‖ₑ ^ 2) < ∞ := by
    apply ENNReal.lt_top_of_mul_ne_top_right (a := (ENNReal.ofReal (ε : ℝ))⁻¹)
    · simpa only [flowResistance, Measure.restrict_univ] using hres
    · exact ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hf : MemLp f 2 volume := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero
      ENNReal.ofNat_ne_top hfmeas]
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, hflint] using
      lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top two_ne_zero
        ENNReal.ofNat_ne_top hu.1.2.2
  have hk : MemLp k 2 volume := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top two_ne_zero
      ENNReal.ofNat_ne_top hkmeas]
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, hklint] using hfinite
  have hinner (x : EuclideanSpace ℝ (Fin d)) : ⟪f x, k x⟫ = ⟪g x, j x⟫ := by
    change ⟪Real.exp ((-V.U x / ε) / 2) • g x,
      Real.exp ((V.U x / ε) / 2) • j x⟫ = _
    rw [inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    rw [← mul_assoc, ← Real.exp_add]
    have he : (-V.U x / ε) / 2 + (V.U x / ε) / 2 = 0 := by ring
    rw [he, Real.exp_zero, one_mul]
  obtain ⟨hint, hcsreal⟩ := integral_and_form_cauchy_schwarz.{0, 0, 0}.1 volume f k hf hk
  have hfi := (memLp_two_iff_integrable_sq_norm hfmeas).1 hf
  have hki := (memLp_two_iff_integrable_sq_norm hkmeas).1 hk
  have hA : ENNReal.ofReal (∫ x, ‖f x‖ ^ 2) = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal hfi
      (Filter.Eventually.of_forall fun x => sq_nonneg ‖f x‖)]
    exact lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hB : ENNReal.ofReal (∫ x, ‖k x‖ ^ 2) = ∫⁻ x, ‖k x‖ₑ ^ 2 := by
    rw [ofReal_integral_eq_lintegral_ofReal hki
      (Filter.Eventually.of_forall fun x => sq_nonneg ‖k x‖)]
    exact lintegral_congr fun x => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hsq : (∫ x, |⟪f x, k x⟫|) ^ 2 ≤
      (∫ x, ‖f x‖ ^ 2) * (∫ x, ‖k x‖ ^ 2) := by
    have hi : 0 ≤ ∫ x, |⟪f x, k x⟫| := integral_nonneg fun x => abs_nonneg _
    have h := pow_le_pow_left₀ hi hcsreal 2
    simpa only [mul_pow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg ‖f x‖),
      Real.sq_sqrt (integral_nonneg fun x => sq_nonneg ‖k x‖)] using h
  have habs : ENNReal.ofReal (∫ x, |⟪f x, k x⟫|) = ∫⁻ x, ‖⟪g x, j x⟫‖ₑ := by
    simpa only [Real.norm_eq_abs, hinner] using ofReal_integral_norm_eq_lintegral_eNorm hint
  have hcs : (∫⁻ x, ‖⟪g x, j x⟫‖ₑ) ^ 2 ≤
      (∫⁻ x, ‖g x‖ₑ ^ 2 ∂gibbs V ε) * (∫⁻ x, w' x * ‖j x‖ₑ ^ 2) := by
    have h := ENNReal.ofReal_le_ofReal hsq
    rwa [ENNReal.ofReal_pow (integral_nonneg fun x => abs_nonneg _),
      ENNReal.ofReal_mul (integral_nonneg fun x => sq_nonneg ‖f x‖),
      habs, hA, hB, hflint, hklint] at h
  have hnorm : (1 : ℝ≥0∞) ≤ ∫⁻ x, ‖⟪g x, j x⟫‖ₑ := by
    simpa only [hunit, eNorm_neg, eNorm_one] using
      eNorm_integral_le_lintegral_eNorm (μ := volume) (fun x => ⟪g x, j x⟫)
  have hone : (1 : ℝ≥0∞) ≤
      (∫⁻ x, ‖g x‖ₑ ^ 2 ∂gibbs V ε) * (∫⁻ x, w' x * ‖j x‖ₑ ^ 2) := by
    calc
      1 = (1 : ℝ≥0∞) ^ 2 := (one_pow 2).symm
      _ ≤ (∫⁻ x, ‖⟪g x, j x⟫‖ₑ) ^ 2 := pow_le_pow_left' hnorm 2
      _ ≤ _ := hcs
  have hε : ENNReal.ofReal (ε : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (noise_pos ε)).ne'
  have hprod : (1 : ℝ≥0∞) ≤ energy V ε g * flowResistance V ε j univ := by
    convert hone using 1
    dsimp only [energy, flowResistance]
    rw [Measure.restrict_univ]
    calc
      _ = (ENNReal.ofReal (ε : ℝ) * (ENNReal.ofReal (ε : ℝ))⁻¹) *
          ((∫⁻ x, ‖g x‖ₑ ^ 2 ∂gibbs V ε) * (∫⁻ x, w' x * ‖j x‖ₑ ^ 2)) := by
            ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel hε ENNReal.ofReal_ne_top, one_mul]
  simpa only [one_div] using ENNReal.div_le_of_le_mul hprod

end EyringKramer

end
