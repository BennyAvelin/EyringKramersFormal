/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.Integrals
public import EyringKramer.Frozen.Defs.WellMass
import EyringKramer.Lib.Gaussian.Moments
import EyringKramer.Lib.Gaussian.Normalization
import EyringKramer.Lib.Gaussian.Quadratic
import EyringKramer.Lib.Gaussian.Tails
import EyringKramer.Localization.WellMass
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Exponential factorization of the quartic minimum mass

The ball and the longitudinal strip contain a common neighborhood of the minimum.
Their difference is controlled by a quadratic Gaussian tail. Fubini gives the exact
product on the strip, and the local mass lower bound controls the denominator.
-/

public noncomputable section

open MeasureTheory Set Topology Matrix

namespace EyringKramer.Quartic

private theorem minimum_phase_lower (t : ℝ) (ht : |t| ≤ 1 / 2) :
    t ^ 2 / 2 ≤ well (-1 + t) := by
  have ht' : t ≤ 1 / 2 := (le_abs_self t).trans ht
  have hfactor : (1 / 2 : ℝ) ≤ (1 - t / 2) ^ 2 := by
    nlinarith only [ht', sq_nonneg (t / 2)]
  calc
    t ^ 2 / 2 ≤ t ^ 2 * (1 - t / 2) ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left hfactor (sq_nonneg t)]
    _ = well (-1 + t) := by unfold well; ring

private theorem shifted_well_mass (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) (Ba : MassBall V) (ε : Ioc (0 : ℝ) 1) :
    wellMass Ba ε = ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) Ba.r,
      Real.exp (-(well (-1 + x 0) + x 1 ^ 2 / 2) / ε) := by
  have hshift := (measurePreserving_add_right volume V.mA).setIntegral_preimage_emb
    (Homeomorph.addRight V.mA).measurableEmbedding
    (fun x => Real.exp (-V.U x / ε)) (Metric.ball V.mA Ba.r)
  have hpre : (fun x => x + V.mA) ⁻¹' Metric.ball V.mA Ba.r =
      Metric.ball 0 Ba.r := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]
  rw [hpre] at hshift
  rw [wellMass, ← hshift]
  apply setIntegral_congr_fun measurableSet_ball
  intro x _
  simp only [hU, quarticPotential, hA, PiLp.add_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, well]
  congr 2
  ring

private theorem strip_mass (ℓ : Ioo (0 : ℝ) (1 / 2)) (ε : Ioc (0 : ℝ) 1) :
    (∫ x in {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo (-(ℓ : ℝ)) ℓ},
      Real.exp (-(well (-1 + x 0) + x 1 ^ 2 / 2) / ε)) =
      Real.sqrt (2 * Real.pi * ε) * minimumIntegral ℓ ε := by
  let e := TauCeti.euclideanPlaneEquivProd
  let s := Ioo (-(ℓ : ℝ)) (ℓ : ℝ)
  let f := fun p : ℝ × ℝ =>
    Real.exp (-well (-1 + p.1) / ε) * Real.exp (-p.2 ^ 2 / (2 * ε))
  have hpre : e ⁻¹' (s ×ˢ (univ : Set ℝ)) = {x | x 0 ∈ s} := by
    ext x
    simp only [mem_preimage, mem_prod, mem_univ, and_true, e,
      TauCeti.euclideanPlaneEquivProd_apply, mem_ofPred_eq]
  have hweight (x : EuclideanSpace ℝ (Fin 2)) :
      Real.exp (-(well (-1 + x 0) + x 1 ^ 2 / 2) / ε) = f (e x) := by
    simp only [f, e, TauCeti.euclideanPlaneEquivProd_apply]
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  have hgauss : (∫ y : ℝ, Real.exp (-y ^ 2 / (2 * ε))) =
      Real.sqrt (2 * Real.pi * ε) := by
    convert integral_gaussian (1 / (2 * (ε : ℝ))) using 1
    · congr 1
      funext y
      congr 1
      ring
    · congr 1
      field_simp
  calc
    _ = ∫ x in e ⁻¹' (s ×ˢ (univ : Set ℝ)), f (e x) := by
      rw [hpre]
      exact setIntegral_congr_fun (measurableSet_Ioo.preimage (by fun_prop))
        fun x _ => hweight x
    _ = ∫ p in s ×ˢ (univ : Set ℝ), f p :=
      TauCeti.measurePreserving_euclideanPlaneEquivProd.setIntegral_preimage_emb
        e.measurableEmbedding f _
    _ = minimumIntegral ℓ ε * (∫ y : ℝ, Real.exp (-y ^ 2 / (2 * ε))) := by
      simpa only [Measure.volume_eq_prod ℝ ℝ, setIntegral_univ, minimumIntegral, f, s] using
        setIntegral_prod_mul (μ := volume) (ν := volume)
          (fun t : ℝ => Real.exp (-well (-1 + t) / ε))
          (fun y : ℝ => Real.exp (-y ^ 2 / (2 * ε))) s univ
    _ = _ := by rw [hgauss, mul_comm]

/-- The mass at the left quartic minimum factors into its longitudinal integral and
its transverse Gaussian, up to a relative exponentially small error. -/
theorem well_mass_factorization (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) :
    ∃ rₘ > 0, ∀ Ba : MassBall V, Ba.r ≤ rₘ → ∀ ℓ : Ioo (0 : ℝ) (1 / 2),
      ∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1,
        (ε : ℝ) ≤ ε₀ → 0 < minimumIntegral ℓ ε ∧
          |wellMass Ba ε / (Real.sqrt (2 * Real.pi * ε) * minimumIntegral ℓ ε) - 1| ≤
            C * Real.exp (-c / ε) := by
  refine ⟨1 / 2, by norm_num, fun Ba hBa ℓ => ?_⟩
  let r := min Ba.r (ℓ : ℝ)
  have hr : 0 < r := lt_min Ba.r_pos ℓ.property.1
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) Ba.r
  let T := {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Ioo (-(ℓ : ℝ)) ℓ}
  let D := Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r
  have hB : MeasurableSet B := measurableSet_ball
  have hT : MeasurableSet T := measurableSet_Ioo.preimage (by fun_prop)
  have hD : MeasurableSet D := measurableSet_ball
  have hDB : D ⊆ B := Metric.ball_subset_ball (min_le_left _ _)
  have hDT : D ⊆ T := by
    intro x hx
    have hxnorm : ‖x‖ < r := by simpa only [Metric.mem_ball, dist_zero_right, D] using hx
    have hx0 : |x 0| < (ℓ : ℝ) :=
      (PiLp.norm_apply_le x 0).trans_lt (hxnorm.trans_le (min_le_right _ _))
    exact abs_lt.mp hx0
  let Bb : MassBall V :=
    ⟨r, hr, fun x hx => Ba.closedBall_subset
      (Metric.closedBall_subset_closedBall (min_le_left _ _) hx)⟩
  obtain ⟨A, hApos, ε₀, hε₀, hlower⟩ := Localization.well_mass_lower_bound V Bb
  obtain ⟨C, hC, c, hc, htail⟩ := quadratic_gaussian_polynomial_tails
    (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.PosDef.one D hD
    (Metric.ball_mem_nhds _ hr) 0 0 (by norm_num)
  refine ⟨C * (2 * Real.pi) / A, c, ε₀, by positivity, hc, hε₀, fun ε hε => ?_⟩
  have he := ε.property.1
  let f := fun x : EuclideanSpace ℝ (Fin 2) =>
    Real.exp (-(well (-1 + x 0) + x 1 ^ 2 / 2) / ε)
  let g := quadraticDensity (1 : Matrix (Fin 2) (Fin 2) ℝ) ε
  let Z := quadraticNormalization (1 : Matrix (Fin 2) (Fin 2) ℝ) ε
  have hZ : Z = 2 * Real.pi * ε := by
    norm_num [Z, quadraticNormalization]
  obtain ⟨_, hZpos, _⟩ :=
    (quadratic_gaussian_integral_and_l2_bound
      (1 : Matrix (Fin 2) (Fin 2) ℝ) Matrix.PosDef.one).1 ε he
  -- Transfer the constant polynomial moment through the precision density at noise ε.
  have hg : Integrable g := by
    let S := (ε : ℝ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hS : S.PosDef := Matrix.PosDef.one.smul (inv_pos.mpr he)
    have hscaled : quadraticDensity S 1 = g := by
      funext x
      have hsum : (∑ i, ∑ j, x i * S i j * x j) =
          (ε : ℝ)⁻¹ * (∑ i, ∑ j, x i * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * x j) := by
        simp only [Finset.mul_sum, S, Matrix.smul_apply, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      have hphaseS : quadraticPhase S x =
          quadraticPhase (1 : Matrix (Fin 2) (Fin 2) ℝ) x / ε := by
        simp only [quadraticPhase, hsum]
        ring
      simp only [g, quadraticDensity, hphaseS, div_one, neg_div]
    obtain ⟨_, hZSpos, _, hmeasure, _⟩ := gaussian_precision_density S hS
    have hone : Integrable (fun _ => (1 : ℝ)) (gaussianOfPrecision S hS) := by
      simpa only [MvPolynomial.eval_C] using
        (gaussian_polynomial_moments S hS).1 (MvPolynomial.C 1)
    rw [hmeasure] at hone
    have hmeas : AEMeasurable
        (fun x => quadraticDensity S 1 x / quadraticNormalization S 1) volume := by
      unfold quadraticDensity quadraticPhase
      fun_prop
    have hnonneg : 0 ≤ᵐ[volume]
        fun x => quadraticDensity S 1 x / quadraticNormalization S 1 :=
      ae_of_all _ fun _ => div_nonneg (Real.exp_pos _).le hZSpos.le
    have hnormalized : Integrable
        (fun x => quadraticDensity S 1 x / quadraticNormalization S 1) := by
      simpa only [smul_eq_mul, mul_one] using
        (TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hmeas hnonneg).mp hone
    simpa only [mul_div_cancel₀ _ hZSpos.ne', hscaled] using
      hnormalized.const_mul (quadraticNormalization S 1)
  have hfcont : Continuous f := by unfold f well; fun_prop
  have hfnon (x) : 0 ≤ f x := (Real.exp_pos _).le
  have hgnon (x) : 0 ≤ g x := (Real.exp_pos _).le
  have hdom (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ B ∪ T) : f x ≤ g x := by
    have hx0 : |x 0| ≤ 1 / 2 := by
      rcases hx with hx | hx
      · have hxnorm : ‖x‖ < Ba.r := by
          simpa only [B, Metric.mem_ball, dist_zero_right] using hx
        exact ((PiLp.norm_apply_le x 0).trans hxnorm.le).trans hBa
      · exact (abs_lt.mpr hx).le.trans ℓ.property.2.le
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ he.le
    apply neg_le_neg
    have hq : quadraticPhase (1 : Matrix (Fin 2) (Fin 2) ℝ) x =
        (x 0 ^ 2 + x 1 ^ 2) / 2 := by
      simp [quadraticPhase, Fin.sum_univ_two, Matrix.one_apply]
      ring
    change quadraticPhase (1 : Matrix (Fin 2) (Fin 2) ℝ) x ≤ _
    rw [hq]
    linarith only [minimum_phase_lower (x 0) hx0]
  have hfB : IntegrableOn f B := hg.integrableOn.mono'
    hfcont.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem hB] with x hx
      rw [Real.norm_of_nonneg (hfnon x)]
      exact hdom x (Or.inl hx))
  have hfT : IntegrableOn f T := hg.integrableOn.mono'
    hfcont.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem hT] with x hx
      rw [Real.norm_of_nonneg (hfnon x)]
      exact hdom x (Or.inr hx))
  have hmass : wellMass Ba ε = ∫ x in B, f x := shifted_well_mass V hU hA Ba ε
  have hproduct : (∫ x in T, f x) =
      Real.sqrt (2 * Real.pi * ε) * minimumIntegral ℓ ε := strip_mass ℓ ε
  have hminval : V.U V.mA = 0 := by
    rw [hU, hA]
    norm_num [quarticPotential]
  have hlower' : A * (ε : ℝ) ≤ ∫ x in T, f x := by
    have hl := hlower ε hε
    norm_num [hminval] at hl
    rw [shifted_well_mass V hU hA Bb ε] at hl
    exact hl.trans (setIntegral_mono_set hfT (ae_of_all _ hfnon)
      (Filter.Eventually.of_forall hDT))
  have hPpos : 0 < ∫ x in T, f x := (mul_pos hApos he).trans_le hlower'
  have hMpos : 0 < minimumIntegral ℓ ε := by
    rw [hproduct] at hPpos
    exact (mul_pos_iff_of_pos_left (Real.sqrt_pos.mpr (by positivity))).mp hPpos
  refine ⟨hMpos, ?_⟩
  have herror : |(∫ x in B, f x) - ∫ x in T, f x| ≤ ∫ x in Dᶜ, g x := by
    rw [← integral_indicator hB, ← integral_indicator hT,
      ← integral_sub (hfB.integrable_indicator hB) (hfT.integrable_indicator hT)]
    rw [← integral_indicator hD.compl]
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hg.indicator hD.compl)
    apply ae_of_all
    intro x
    change ‖B.indicator f x - T.indicator f x‖ ≤ Dᶜ.indicator g x
    by_cases hxD : x ∈ D
    · simp only [indicator_of_mem (hDB hxD), indicator_of_mem (hDT hxD),
        sub_self, norm_zero, indicator_of_notMem ((show x ∉ Dᶜ from fun h => h hxD)), le_rfl]
    · rw [indicator_of_mem ((show x ∈ Dᶜ from hxD))]
      by_cases hxB : x ∈ B <;> by_cases hxT : x ∈ T
      · simp only [indicator_of_mem hxB, indicator_of_mem hxT, sub_self,
          norm_zero]
        exact hgnon x
      · simpa only [indicator_of_mem hxB, indicator_of_notMem hxT,
          sub_zero, Real.norm_of_nonneg (hfnon x)] using hdom x (Or.inl hxB)
      · simpa only [indicator_of_notMem hxB, indicator_of_mem hxT,
          zero_sub, norm_neg, Real.norm_of_nonneg (hfnon x)] using hdom x (Or.inr hxT)
      · simp only [indicator_of_notMem hxB, indicator_of_notMem hxT,
          sub_self, norm_zero]
        exact hgnon x
  have htail' : (∫ x in Dᶜ, g x) / Z ≤ C * Real.exp (-c / (ε : ℝ)) := by
    simpa only [pow_zero, one_mul, integral_div] using (htail ε).1.2
  have hnum : |(∫ x in B, f x) - ∫ x in T, f x| ≤
      Z * (C * Real.exp (-c / (ε : ℝ))) :=
    herror.trans ((div_le_iff₀ hZpos).mp htail' |>.trans_eq (mul_comm _ _))
  rw [← hproduct, hmass]
  calc
    _ = |((∫ x in B, f x) - ∫ x in T, f x) / (∫ x in T, f x)| := by
      rw [sub_div, div_self hPpos.ne']
    _ = |(∫ x in B, f x) - ∫ x in T, f x| / (∫ x in T, f x) := by
      rw [abs_div, abs_of_pos hPpos]
    _ ≤ (Z * (C * Real.exp (-c / (ε : ℝ)))) / (A * (ε : ℝ)) :=
      div_le_div₀ (by positivity) hnum (mul_pos hApos he) hlower'
    _ = _ := by
      rw [hZ]
      field_simp

end EyringKramer.Quartic

end
