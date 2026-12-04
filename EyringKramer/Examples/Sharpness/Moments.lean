/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.Construction
import EyringKramer.Examples.Sharpness.Correctors
import EyringKramer.GaussianIntegration.ExpBounds
import EyringKramer.Lib.Calculus.ScalarTaylor
import EyringKramer.Lib.Gaussian.IntegrationByParts
import EyringKramer.Lib.Gaussian.Moments
import EyringKramer.Lib.Gaussian.Normalization
import EyringKramer.Lib.Gaussian.Tails

/-! # Quartic exponential moments on the fixed neck

The two signed quartic exponentials on the fixed rectangle have Gaussian expansions
with a quadratic remainder, with or without a smooth even weight equal to one near
the saddle. Full-space Gaussian moments also evaluate the quartic weight and
corrector contributions to the second capacity coefficient.
-/

public noncomputable section

open MeasureTheory Set Matrix Filter
open scoped ENNReal Topology

namespace EyringKramer.Sharpness

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private def precision (M : Model) (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![M.profile.a / r, M.b / r]

private theorem precision_posDef (M : Model) {r : ℝ} (hr : 0 < r) :
    (precision M r).PosDef := by
  apply posDef_diagonal_iff.mpr
  intro i
  fin_cases i
  · exact div_pos M.profile.a_pos hr
  · exact div_pos M.b_pos hr

private theorem precision_inv (M : Model) (ε : Ioc (0 : ℝ) 1) :
    (precision M ε)⁻¹ = diagonal ![(ε : ℝ) / M.profile.a, (ε : ℝ) / M.b] := by
  apply Matrix.inv_eq_right_inv
  rw [precision, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  have hε := ε.property.1
  fin_cases i
  · change M.profile.a / (ε : ℝ) * ((ε : ℝ) / M.profile.a) = 1
    field_simp [hε.ne', M.profile.a_pos.ne']
  · change M.b / (ε : ℝ) * ((ε : ℝ) / M.b) = 1
    field_simp [hε.ne', M.b_pos.ne']

private theorem productGaussian_eq_precision (M : Model) (ε : Ioc (0 : ℝ) 1) :
    productGaussian M ε = gaussianOfPrecision (precision M ε)
      (precision_posDef M ε.property.1) := by
  rw [productGaussian, gaussianOfPrecision, precision_inv]

private theorem precision_phase (M : Model) (r : ℝ) (x : Plane) :
    quadraticPhase (precision M r) x =
      (M.profile.a * (x 0) ^ 2 / 2 + M.b * (x 1) ^ 2 / 2) / r := by
  simp [quadraticPhase, precision, Fin.sum_univ_two, diagonal_apply]
  ring

private def neckDensity (M : Model) (ε : Ioc (0 : ℝ) 1) (x : Plane) : ℝ :=
  quadraticDensity (precision M 1) ε x / quadraticNormalization (precision M 1) ε

private theorem productGaussian_eq_withDensity (M : Model) (ε : Ioc (0 : ℝ) 1) :
    productGaussian M ε = volume.withDensity (fun x => ENNReal.ofReal (neckDensity M ε x)) := by
  have hε := ε.property.1
  obtain ⟨_, _, _, hμ, _⟩ :=
    gaussian_precision_density (precision M ε) (precision_posDef M hε)
  have hZ : quadraticNormalization (precision M ε) 1 =
      quadraticNormalization (precision M 1) ε := by
    norm_num [quadraticNormalization, precision, Matrix.det_diagonal, Fin.prod_univ_two]
    have hdet : M.profile.a / (ε : ℝ) * (M.b / (ε : ℝ)) =
        M.profile.a * M.b / (ε : ℝ) ^ 2 := by ring
    rw [hdet, Real.sqrt_div (mul_nonneg M.profile.a_pos.le M.b_pos.le),
      Real.sqrt_sq hε.le, div_div_eq_mul_div]
  rw [productGaussian_eq_precision, hμ]
  congr 1
  funext x
  simp only [neckDensity, quadraticDensity, precision_phase, div_one, hZ, neg_div]

private theorem neckDensity_nonneg (M : Model) (ε : Ioc (0 : ℝ) 1) (x : Plane) :
    0 ≤ neckDensity M ε x := by
  have hε := ε.property.1
  unfold neckDensity quadraticDensity quadraticNormalization
  exact div_nonneg (Real.exp_nonneg _) (div_nonneg (by positivity) (Real.sqrt_nonneg _))

private theorem neckDensity_measurable (M : Model) (ε : Ioc (0 : ℝ) 1) :
    Measurable (neckDensity M ε) := by
  unfold neckDensity quadraticDensity
  simp only [precision_phase]
  fun_prop

private theorem density_transport (M : Model) (ε : Ioc (0 : ℝ) 1) {s : Set Plane}
    (hs : MeasurableSet s) (f : Plane → ℝ) :
    (IntegrableOn f s (productGaussian M ε) ↔
      IntegrableOn (fun x => neckDensity M ε x * f x) s) ∧
    (∫ x in s, f x ∂productGaussian M ε) = ∫ x in s, neckDensity M ε x * f x := by
  have hm := (neckDensity_measurable M ε).ennreal_ofReal
  have hfinite {μ : Measure Plane} :
      ∀ᵐ x ∂μ, ENNReal.ofReal (neckDensity M ε x) < ∞ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [productGaussian_eq_withDensity]
  constructor
  · simp only [IntegrableOn, restrict_withDensity hs]
    simpa only [smul_eq_mul, ENNReal.toReal_ofReal (neckDensity_nonneg M ε _)] using
      (integrable_withDensity_iff_integrable_smul' hm hfinite (μ := volume.restrict s)
        (g := f))
  · simpa only [smul_eq_mul, ENNReal.toReal_ofReal (neckDensity_nonneg M ε _)] using
      (setIntegral_withDensity_eq_setIntegral_toReal_smul hm hfinite f hs (μ := volume))

private theorem quartic_moment (M : Model) (ε : Ioc (0 : ℝ) 1) :
    Integrable (fun x : Plane => (x 0) ^ 2 * (x 1) ^ 2) (productGaussian M ε) ∧
    (∫ x : Plane, (x 0) ^ 2 * (x 1) ^ 2 ∂productGaussian M ε) =
      ((ε : ℝ) / M.profile.a) * ((ε : ℝ) / M.b) := by
  rw [productGaussian_eq_precision]
  obtain ⟨hi, _, hm, hf, _⟩ :=
    gaussian_polynomial_moments (precision M ε) (precision_posDef M ε.property.1)
  constructor
  · have heval :
        (fun x : Plane => MvPolynomial.eval (WithLp.ofLp x)
          (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2)) =
          (fun x : Plane => (x 0) ^ 2 * (x 1) ^ 2) := by
      funext x
      simp only [map_mul, map_pow, MvPolynomial.eval_X]
    rw [← heval]
    exact hi _
  · have h := hf _ rfl (fun _ => 2)
    simp only [Fin.prod_univ_two] at h
    rw [h]
    norm_num [hm 0 1, hm 1 1, precision_inv]

private theorem weighted_quartic_moments (M : Model) (l t : ℝ) (hD : IsExactRectangle M l t)
    (χ : Plane → ℝ) (hχ : Continuous χ) (hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hχone : ∀ᶠ x in 𝓝 0, χ x = 1) :
    ∃ C > 0, ∀ sign : ℝ, (sign = 1 ∨ sign = -1) → ∀ ε : Ioc (0 : ℝ) 1,
      IntegrableOn (fun x => χ x * Real.exp (sign * M.c * (x 0) ^ 2 * (x 1) ^ 2 / ε))
        (rectangle l t) (productGaussian M ε) ∧
      |(∫ x in rectangle l t, χ x * Real.exp (sign * M.c * (x 0) ^ 2 * (x 1) ^ 2 / ε)
        ∂productGaussian M ε) - (1 + sign * M.c / (M.profile.a * M.b) * ε)| ≤
        C * (ε : ℝ) ^ 2 := by
  let D := rectangle l t
  let E := D ∩ {x | χ x = 1}
  have hDopen : IsOpen D :=
    (isOpen_lt
      (by fun_prop : Continuous (fun x : Plane => |x 0|)) continuous_const).inter
      (isOpen_lt (by fun_prop : Continuous (fun x : Plane => |x 1|)) continuous_const)
  have hDm := hDopen.measurableSet
  have hD₀ : D ∈ 𝓝 (0 : Plane) :=
    hDopen.mem_nhds ⟨by simpa using hD.1, by simpa using hD.2.1⟩
  have hE : MeasurableSet E := hDm.inter (measurableSet_eq_fun hχ.measurable measurable_const)
  have hE₀ : E ∈ 𝓝 (0 : Plane) := inter_mem hD₀ hχone
  let R : Plane → ℝ := fun x => M.c * (x 0) ^ 2 * (x 1) ^ 2
  have hRm : Continuous R := by dsimp [R]; fun_prop
  have hR (x : Plane) (hx : x ∈ D) :
      |R x| ≤ (1 / 8 : ℝ) * quadraticPhase (precision M 1) x := by
    have h := (hD.2.2 x (subset_closure hx)).2.1
    rw [precision_phase, div_one]
    dsimp [R] at h ⊢
    linarith only [h]
  have hS := precision_posDef M zero_lt_one
  -- The tilted bound is on the rectangle. The weight differs from one only off E.
  obtain ⟨C₁, hC₁, _, _, hneck⟩ :=
    quadratic_gaussian_polynomial_tails _ hS D hDm hD₀ 8 (1 / 8) (by norm_num)
  obtain ⟨C₂, hC₂, δ, hδ, htail⟩ :=
    quadratic_gaussian_polynomial_tails _ hS E hE hE₀ 8 (1 / 8) (by norm_num)
  refine ⟨M.c ^ 2 / 2 * C₁ + (1 + M.c) * C₂ * (2 / δ ^ 2), ?_, ?_⟩
  · have := M.c_pos
    positivity
  intro sign hsign ε
  have hε := ε.property.1
  have hε₁ := ε.property.2
  have hc := M.c_pos
  have hs : |sign| = 1 := by rcases hsign with rfl | rfl <;> norm_num
  let μ := productGaussian M ε
  let z : Plane → ℝ := fun x => sign * R x / ε
  let P : Plane → ℝ := fun x => 1 + z x
  let F : Plane → ℝ := fun x => χ x * Real.exp (z x)
  let B : Plane → ℝ := fun x => (1 + ‖x‖ / Real.sqrt (ε : ℝ)) ^ 8
  let G : Plane → ℝ := fun x => B x * Real.exp (|R x| / (ε : ℝ))
  have hzabs (x : Plane) : |z x| = |R x| / (ε : ℝ) := by
    simp only [z, abs_div, abs_mul, hs, one_mul, abs_of_pos hε]
  obtain ⟨hGi, hGbound⟩ := (hneck ε).2 R hRm.measurable hR
  obtain ⟨hBi, hBbound⟩ := (htail ε).1
  have hG := density_transport M ε hDm G
  have hB := density_transport M ε hE.compl B
  have hGdensity :
      (fun x => neckDensity M ε x * G x) = fun x =>
        B x * quadraticDensity (precision M 1) ε x * Real.exp (|R x| / (ε : ℝ)) /
          quadraticNormalization (precision M 1) ε := by
    funext x
    dsimp only [neckDensity, G]
    ring
  have hBdensity :
      (fun x => neckDensity M ε x * B x) = fun x =>
        B x * quadraticDensity (precision M 1) ε x / quadraticNormalization (precision M 1) ε :=
    by
    funext x
    dsimp only [neckDensity]
    ring
  rw [hGdensity] at hG
  rw [hBdensity] at hB
  have hGint : IntegrableOn G D μ := hG.1.mpr hGi
  have hGle : (∫ x in D, G x ∂μ) ≤ C₁ := hG.2.le.trans hGbound
  have hBint : IntegrableOn B Eᶜ μ := hB.1.mpr hBi
  have hBle : (∫ x in Eᶜ, B x ∂μ) ≤ C₂ * Real.exp (-δ / (ε : ℝ)) :=
    hB.2.le.trans hBbound
  have hzscaled (x : Plane) :
      |z x| ≤ M.c * (ε : ℝ) * (1 + ‖x‖ / Real.sqrt (ε : ℝ)) ^ 4 := by
    have hcoord (i : Fin 2) : (x i) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← sq_abs (x i)]
      apply pow_le_pow_left₀ (abs_nonneg _)
      exact PiLp.norm_apply_le x i
    have hquart : (x 0) ^ 2 * (x 1) ^ 2 ≤ ‖x‖ ^ 4 := by
      calc
        _ ≤ ‖x‖ ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul (hcoord 0) (hcoord 1) (sq_nonneg _) (sq_nonneg _)
        _ = _ := by ring
    have hscale : ‖x‖ ^ 4 / (ε : ℝ) =
        (ε : ℝ) * (‖x‖ / Real.sqrt (ε : ℝ)) ^ 4 := by
      have hroot : Real.sqrt (ε : ℝ) ^ 4 = (ε : ℝ) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt hε.le]
      rw [div_pow, hroot]
      field_simp
    rw [hzabs, show |R x| = R x from abs_of_nonneg (by dsimp [R]; positivity)]
    calc
      R x / (ε : ℝ) ≤ M.c * ‖x‖ ^ 4 / (ε : ℝ) := by
        simpa only [R, mul_assoc] using
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hquart hc.le) hε.le
      _ = M.c * (ε : ℝ) * (‖x‖ / Real.sqrt (ε : ℝ)) ^ 4 := by
        rw [mul_div_assoc, hscale, ← mul_assoc]
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left zero_le_one
  have hB₁ (x : Plane) : 1 ≤ 1 + ‖x‖ / Real.sqrt (ε : ℝ) :=
    le_add_of_nonneg_right (by positivity)
  have hPle (x : Plane) : |P x| ≤ (1 + M.c) * B x := by
    have hzle : |z x| ≤ M.c * B x := by
      refine (hzscaled x).trans ?_
      calc
        _ ≤ M.c * (1 + ‖x‖ / Real.sqrt (ε : ℝ)) ^ 4 := by
          gcongr
          exact (mul_le_mul_of_nonneg_left hε₁ hc.le).trans_eq (mul_one _)
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hB₁ x) (by decide)) hc.le
    have hBpos : 1 ≤ B x := one_le_pow₀ (hB₁ x)
    calc
      |P x| ≤ 1 + |z x| := by simpa only [P, abs_one] using abs_add_le (1 : ℝ) (z x)
      _ ≤ B x + M.c * B x := add_le_add hBpos hzle
      _ = _ := by ring
  have hχabs (x : Plane) : |χ x| ≤ 1 :=
    (abs_of_nonneg (hχ01 x).1).le.trans (hχ01 x).2
  have hχmul (x : Plane) (y : ℝ) : |χ x * y| ≤ |y| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hχabs x)
  have hFc : Continuous F := by dsimp [F, z]; fun_prop
  have hPc : Continuous P := by dsimp [P, z]; fun_prop
  have hFle (x : Plane) : ‖F x‖ ≤ G x := by
    rw [Real.norm_eq_abs]
    refine (hχmul x _).trans ?_
    rw [abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (z x) ≤ Real.exp (|R x| / (ε : ℝ)) :=
        Real.exp_le_exp.mpr ((le_abs_self _).trans_eq (hzabs x))
      _ ≤ G x := le_mul_of_one_le_left (Real.exp_nonneg _) (one_le_pow₀ (hB₁ x))
  have hFi : IntegrableOn F D μ :=
    hGint.mono' hFc.aestronglyMeasurable (ae_of_all _ hFle)
  obtain ⟨hquartic, hmoment⟩ := quartic_moment M ε
  have hzeq : z = fun x => (sign * M.c / (ε : ℝ)) * ((x 0) ^ 2 * (x 1) ^ 2) := by
    funext x
    dsimp only [z, R]
    ring
  have hzint : Integrable z μ := by
    rw [hzeq]
    exact hquartic.const_mul _
  have : IsProbabilityMeasure μ := by
    rw [show μ = productGaussian M ε from rfl, productGaussian_eq_precision]
    infer_instance
  have hPi : Integrable P μ := (integrable_const (1 : ℝ)).add hzint
  have hPmoment : (∫ x, P x ∂μ) = 1 + sign * M.c / (M.profile.a * M.b) * ε := by
    change (∫ x, (1 : ℝ) + z x ∂μ) = _
    rw [integral_add (integrable_const _) hzint, integral_const, probReal_univ, smul_eq_mul,
      one_mul, hzeq, integral_const_mul, hmoment]
    field_simp
  have hχPi : IntegrableOn (fun x => χ x * P x) D μ :=
    (show Integrable P (μ.restrict D) from hPi.integrableOn).mono
      (hχ.mul hPc).aestronglyMeasurable
      (ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using hχmul x (P x)))
  have hRle (x : Plane) :
      ‖F x - χ x * P x‖ ≤ (M.c ^ 2 / 2 * (ε : ℝ) ^ 2) * G x := by
    rw [Real.norm_eq_abs, show F x = χ x * Real.exp (z x) from rfl, ← mul_sub]
    refine (hχmul x _).trans ?_
    rw [show Real.exp (z x) - P x = Real.exp (z x) - 1 - z x by dsimp [P]; ring]
    refine (finite_scalar_taylor_and_exp_remainder.2 (z x)).trans ?_
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hzscaled x) 2
    rw [sq_abs] at hsq
    calc
      _ ≤ (M.c * (ε : ℝ) * (1 + ‖x‖ / Real.sqrt (ε : ℝ)) ^ 4) ^ 2 *
          Real.exp |z x| / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _))
          (by norm_num)
      _ = _ := by rw [hzabs]; dsimp only [G, B]; ring
  have hTaylor :
      |(∫ x in D, F x ∂μ) - (∫ x in D, χ x * P x ∂μ)| ≤
        (M.c ^ 2 / 2 * C₁) * (ε : ℝ) ^ 2 := by
    rw [← integral_sub hFi hχPi, ← Real.norm_eq_abs]
    calc
      _ ≤ ∫ x in D, (M.c ^ 2 / 2 * (ε : ℝ) ^ 2) * G x ∂μ :=
        norm_integral_le_of_norm_le (hGint.const_mul _) (ae_of_all _ hRle)
      _ = (M.c ^ 2 / 2 * (ε : ℝ) ^ 2) * (∫ x in D, G x ∂μ) := integral_const_mul _ _
      _ ≤ (M.c ^ 2 / 2 * (ε : ℝ) ^ 2) * C₁ :=
        mul_le_mul_of_nonneg_left hGle (by positivity)
      _ = _ := by ring
  let W := D.indicator (fun x => χ x * P x)
  have hW : Integrable W μ := (integrable_indicator_iff hDm).mpr hχPi
  have hdiff (x : Plane) :
      ‖W x - P x‖ ≤ Eᶜ.indicator (fun x => (1 + M.c) * B x) x := by
    by_cases hx : x ∈ E
    · have hxD : x ∈ D := hx.1
      have hxχ : χ x = 1 := hx.2
      have hxE : x ∉ Eᶜ := fun h => h hx
      simp only [W, indicator_of_mem hxD, hxχ, one_mul, sub_self, norm_zero,
        indicator_of_notMem hxE, le_refl]
    · rw [indicator_of_mem (mem_compl hx), Real.norm_eq_abs]
      by_cases hxD : x ∈ D
      · rw [show W x = χ x * P x from indicator_of_mem hxD _,
          show χ x * P x - P x = (χ x - 1) * P x by ring, abs_mul]
        have habs : |χ x - 1| ≤ 1 := by
          rw [abs_of_nonpos (sub_nonpos.mpr (hχ01 x).2)]
          linarith only [(hχ01 x).1]
        exact (mul_le_of_le_one_left (abs_nonneg _) habs).trans (hPle x)
      · rw [show W x = 0 from indicator_of_notMem hxD _, zero_sub, abs_neg]
        exact hPle x
  have hExp := exp_neg_div_le_mul_sq hδ hε
  have hTrunc :
      |(∫ x in D, χ x * P x ∂μ) - (∫ x, P x ∂μ)| ≤
        ((1 + M.c) * C₂ * (2 / δ ^ 2)) * (ε : ℝ) ^ 2 := by
    rw [← integral_indicator hDm, ← integral_sub hW hPi, ← Real.norm_eq_abs]
    have hmajor : Integrable (Eᶜ.indicator (fun x => (1 + M.c) * B x)) μ :=
      (integrable_indicator_iff hE.compl).mpr (hBint.const_mul _)
    calc
      _ ≤ ∫ x, Eᶜ.indicator (fun x => (1 + M.c) * B x) x ∂μ :=
        norm_integral_le_of_norm_le hmajor (ae_of_all _ hdiff)
      _ = (1 + M.c) * (∫ x in Eᶜ, B x ∂μ) := by
        rw [integral_indicator hE.compl, integral_const_mul]
      _ ≤ (1 + M.c) * (C₂ * Real.exp (-δ / (ε : ℝ))) :=
        mul_le_mul_of_nonneg_left hBle (by positivity)
      _ ≤ (1 + M.c) * (C₂ * ((2 / δ ^ 2) * (ε : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hExp hC₂.le) (by positivity)
      _ = _ := by ring
  have heq : F = fun x => χ x * Real.exp (sign * M.c * (x 0) ^ 2 * (x 1) ^ 2 / ε) := by
    funext x
    dsimp only [F, z, R]
    congr 2
    ring
  rw [← heq, ← hPmoment]
  refine ⟨hFi, (abs_sub_le _ (∫ x in D, χ x * P x ∂μ) _).trans ?_⟩
  exact (add_le_add hTaylor hTrunc).trans_eq (by ring)

/-- On a fixed exact neck, the weighted quartic exponential has the same first-order
Gaussian moment as the unweighted exponential, with a quadratic error. -/
theorem quartic_exponential_moments (M : Model) (l t : ℝ) (hD : IsExactRectangle M l t) :
    (∃ C > 0, ∃ ε₀ > 0, ∀ sign : ℝ, (sign = 1 ∨ sign = -1) →
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      IntegrableOn (fun x => Real.exp (sign * M.c * (x 0) ^ 2 * (x 1) ^ 2 / ε))
        (rectangle l t) (productGaussian M ε) ∧
      |(∫ x in rectangle l t, Real.exp (sign * M.c * (x 0) ^ 2 * (x 1) ^ 2 / ε)
        ∂productGaussian M ε) - (1 + sign * M.c / (M.profile.a * M.b) * ε)| ≤
        C * (ε : ℝ) ^ 2) ∧
    (∀ χ : EuclideanSpace ℝ (Fin 2) → ℝ, IsEvenWeight χ →
      ∃ C > 0, ∃ ε₀ > 0, ∀ sign : ℝ, (sign = 1 ∨ sign = -1) →
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      IntegrableOn (fun x => χ x * Real.exp (sign * M.c * (x 0) ^ 2 * (x 1) ^ 2 / ε))
        (rectangle l t) (productGaussian M ε) ∧
      |(∫ x in rectangle l t, χ x * Real.exp (sign * M.c * (x 0) ^ 2 * (x 1) ^ 2 / ε)
        ∂productGaussian M ε) - (1 + sign * M.c / (M.profile.a * M.b) * ε)| ≤
        C * (ε : ℝ) ^ 2) := by
  constructor
  · obtain ⟨C, hC, h⟩ := weighted_quartic_moments M l t hD (fun _ => 1)
      continuous_const (fun _ => ⟨zero_le_one, le_rfl⟩)
      (Filter.Eventually.of_forall fun _ => rfl)
    refine ⟨C, hC, 1, zero_lt_one, fun sign hs ε _ => ?_⟩
    simpa only [one_mul] using h sign hs ε
  · intro χ hχ
    obtain ⟨C, hC, h⟩ := weighted_quartic_moments M l t hD χ
      hχ.1.continuous hχ.2.1 hχ.2.2.2
    exact ⟨C, hC, 1, zero_lt_one, fun sign hs ε _ => h sign hs ε⟩

/-- For the Gaussian with the model's absolute saddle Hessian as precision, the mean
of half the squared saddle quartic is `9c² / (2a²b²)`. The mean of its longitudinal
derivative times `inverseQuarticSource a b c` is `2c²(3a+b) / (a²b²(a+b))`. -/
theorem quartic_gaussian_moments (M : Model) :
    ∃ hS : 0 < saddleLam M.V ∧ ‖saddleAxis M.V‖ = 1 ∧ (saddleAbsHessian M.V).PosDef,
      gaussMean (saddleAbsHessian M.V) hS.2.2 (MvPolynomial.C (1 / 2) * quarticPoly M.c ^ 2) =
          9 * M.c ^ 2 / (2 * M.profile.a ^ 2 * M.b ^ 2) ∧
        gaussMean (saddleAbsHessian M.V) hS.2.2
            (MvPolynomial.pderiv 0 (quarticPoly M.c) *
              inverseQuarticSource M.profile.a M.b M.c) =
          2 * M.c ^ 2 * (3 * M.profile.a + M.b) /
            (M.profile.a ^ 2 * M.b ^ 2 * (M.profile.a + M.b)) := by
  classical
  obtain ⟨hS, _, _, hdiag, _⟩ := saddle_jets_and_correctors M
  obtain ⟨_, _, hm, hf, _⟩ := gaussian_polynomial_moments (saddleAbsHessian M.V) hS.2.2
  have hprec : saddleAbsHessian M.V = precision M 1 := by
    simpa only [precision, div_one] using hdiag
  have hinv : (saddleAbsHessian M.V)⁻¹ =
      diagonal ![1 / M.profile.a, 1 / M.b] := by
    rw [hprec]
    exact precision_inv M ⟨1, zero_lt_one, le_rfl⟩
  have h44 := hf _ hdiag (![4, 4] : Fin 2 → ℕ)
  have h24 := hf _ hdiag (![2, 4] : Fin 2 → ℕ)
  have h22 := hf _ hdiag (![2, 2] : Fin 2 → ℕ)
  simp only [Fin.prod_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one] at h44 h24 h22
  norm_num [hm 0 1, hm 1 1, hm 0 2, hm 1 2, hinv] at h44 h24 h22
  have ha := M.profile.a_pos.ne'
  have hb := M.b_pos.ne'
  have hab := (add_pos M.profile.a_pos M.b_pos).ne'
  refine ⟨hS, ?_, ?_⟩
  · calc
      _ = gaussMean (saddleAbsHessian M.V) hS.2.2
          (MvPolynomial.C (M.c ^ 2 / 2) *
            (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4)) := by
        congr 1
        apply MvPolynomial.funext
        intro x
        simp only [quarticPoly, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
        ring
      _ = _ := by
        rw [gaussMean_eq_integral]
        simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
        rw [integral_const_mul, h44]
        field_simp
        ring
  · calc
      _ = gaussMean (saddleAbsHessian M.V) hS.2.2
          (MvPolynomial.C (2 * M.c ^ 2 / (M.profile.a + M.b)) *
              (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4) +
            MvPolynomial.C (2 * M.c ^ 2 / (M.profile.a * (M.profile.a + M.b))) *
              (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2)) := by
        congr 1
        apply MvPolynomial.funext
        intro x
        simp [inverseQuarticSource, quarticPoly, MvPolynomial.pderiv_X,
          Derivation.leibniz, Derivation.leibniz_pow]
        field_simp
      _ = _ := by
        rw [← gaussMeanLinear_apply, map_add]
        simp only [gaussMeanLinear_apply, gaussMean_eq_integral, map_mul, map_pow,
          MvPolynomial.eval_C, MvPolynomial.eval_X]
        rw [integral_const_mul, integral_const_mul, h24, h22]
        field_simp
        ring

end EyringKramer.Sharpness

end
