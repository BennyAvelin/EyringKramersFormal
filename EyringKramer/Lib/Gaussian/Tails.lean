/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Gaussian.Density
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-! # Polynomial Gaussian tails and domination

Positive quadratic phases control the squared Euclidean norm. Polynomial weights can
therefore be absorbed into a fraction of the Gaussian exponent, uniformly under rescaling.
-/

public noncomputable section

open MeasureTheory Filter Topology Set Matrix

namespace EyringKramer

private lemma polynomial_exp_bound (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ B > 0, ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ k * Real.exp (-a * t ^ 2) ≤ B := by
  refine ⟨2 ^ k * ((k.factorial : ℝ) * Real.exp a / a ^ k), by positivity, ?_⟩
  intro t ht
  have ht' : 1 + t ≤ 2 * (1 + t ^ 2) := by nlinarith [sq_nonneg (t - 1)]
  calc
    _ ≤ (2 * (1 + t ^ 2)) ^ k * Real.exp (-a * t ^ 2) := by
      gcongr
    _ = 2 ^ k * ((1 + t ^ 2) ^ k * Real.exp (-a * t ^ 2)) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (TauCeti.one_add_pow_mul_exp_neg_mul_le ha (by nlinarith [sq_nonneg t]) k)
      (by positivity)

private lemma isotropic_normalized_integral {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    (∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-(b / ε) * ‖x‖ ^ 2) /
      quadraticNormalization S ε) =
      (1 / (2 * b)) ^ ((d : ℝ) / 2) * Real.sqrt S.det := by
  rw [integral_div, GaussianFourier.integral_rexp_neg_mul_sq_norm (div_pos hb hε)]
  simp only [finrank_euclideanSpace, Fintype.card_fin, quadraticNormalization]
  rw [div_div_eq_mul_div, mul_div_right_comm, ← Real.div_rpow
    (by positivity : 0 ≤ Real.pi / (b / ε)) (by positivity : 0 ≤ 2 * Real.pi * ε)]
  congr 2
  field_simp

private lemma tilted_moment_bound {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∃ M > 0, ∀ ε : ℝ, 0 < ε →
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        (1 + ‖x‖ / Real.sqrt ε) ^ k * Real.exp (-b * quadraticPhase S x / ε) /
          quadraticNormalization S ε) ∧
      (∫ x : EuclideanSpace ℝ (Fin d),
        (1 + ‖x‖ / Real.sqrt ε) ^ k * Real.exp (-b * quadraticPhase S x / ε) /
          quadraticNormalization S ε) ≤ M := by
  obtain ⟨a, ha, hq⟩ := exists_pos_mul_norm_sq_le_quadraticPhase S hS
  let v := a * b / 2
  have hv : 0 < v := by dsimp [v]; positivity
  obtain ⟨B, hB, hpoly⟩ := polynomial_exp_bound k hv
  refine ⟨B * ((1 / (2 * v)) ^ ((d : ℝ) / 2) * Real.sqrt S.det),
    mul_pos hB (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.sqrt_pos.mpr hS.det_pos)), fun ε hε ↦ ?_⟩
  have hZ := quadraticNormalization_pos S hS hε
  have hpoint (x : EuclideanSpace ℝ (Fin d)) :
      (1 + ‖x‖ / Real.sqrt ε) ^ k * Real.exp (-b * quadraticPhase S x / ε) /
        quadraticNormalization S ε ≤
      B * (Real.exp (-(v / ε) * ‖x‖ ^ 2) / quadraticNormalization S ε) := by
    have hs : (‖x‖ / Real.sqrt ε) ^ 2 = ‖x‖ ^ 2 / ε := by
      rw [div_pow, Real.sq_sqrt hε.le]
    have hex : -b * quadraticPhase S x / ε ≤
        -v * (‖x‖ / Real.sqrt ε) ^ 2 + -(v / ε) * ‖x‖ ^ 2 := by
      rw [hs]
      dsimp [v]
      have h := mul_le_mul_of_nonneg_left (hq x) (div_pos hb hε).le
      simp only [div_eq_mul_inv] at h ⊢
      nlinarith only [h]
    have h := calc
      (1 + ‖x‖ / Real.sqrt ε) ^ k * Real.exp (-b * quadraticPhase S x / ε)
          ≤ (1 + ‖x‖ / Real.sqrt ε) ^ k *
              Real.exp (-v * (‖x‖ / Real.sqrt ε) ^ 2) *
              Real.exp (-(v / ε) * ‖x‖ ^ 2) := by
            rw [mul_assoc, ← Real.exp_add]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (by positivity)
      _ ≤ B * Real.exp (-(v / ε) * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (hpoly _ (by positivity)) (Real.exp_pos _).le
    simpa only [mul_div_assoc] using div_le_div_of_nonneg_right h hZ.le
  have hg := ((integrable_isotropic_gaussian (d := d) (div_pos hv hε)).div_const
    (quadraticNormalization S ε)).const_mul B
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖x‖ / Real.sqrt ε) ^ k * Real.exp (-b * quadraticPhase S x / ε) /
        quadraticNormalization S ε) := by
    have := continuous_quadraticPhase S
    fun_prop
  have hf := hg.mono_nonneg hcont.aestronglyMeasurable
    (ae_of_all _ (fun x ↦ by positivity)) (ae_of_all _ hpoint)
  refine ⟨hf, (integral_mono hf hg hpoint).trans_eq ?_⟩
  rw [integral_const_mul, isotropic_normalized_integral S hv hε]

/-- For positive definite precision and `0 < ε ≤ 1`, the normalized Gaussian with weight
`(1 + ‖x‖ / √ε) ^ k` is integrable outside a measurable neighborhood `D` of zero, with
integral at most `C * exp (-c / ε)`. On `D` the same integrand times `exp (|R x| / ε)`
is integrable with integral at most `C` for every measurable `R` whose absolute value
is bounded there by a fixed fraction less than one of the quadratic phase. -/
theorem quadratic_gaussian_polynomial_tails {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) (D : Set (EuclideanSpace ℝ (Fin d))) (hD : MeasurableSet D)
    (hD0 : D ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin d))) (k : ℕ) (θ : ℝ) (hθ1 : θ < 1) :
    ∃ C > 0, ∃ c > 0, ∀ ε : Ioc (0 : ℝ) 1,
      (IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) =>
        (1 + ‖x‖ / Real.sqrt (ε : ℝ)) ^ k * quadraticDensity S ε x /
          quadraticNormalization S ε) Dᶜ ∧
        (∫ x in Dᶜ, (1 + ‖x‖ / Real.sqrt (ε : ℝ)) ^ k * quadraticDensity S ε x /
          quadraticNormalization S ε) ≤ C * Real.exp (-c / (ε : ℝ))) ∧
      ∀ R : EuclideanSpace ℝ (Fin d) → ℝ, Measurable R →
        (∀ x ∈ D, |R x| ≤ θ * quadraticPhase S x) →
        IntegrableOn (fun x => (1 + ‖x‖ / Real.sqrt (ε : ℝ)) ^ k *
          quadraticDensity S ε x * Real.exp (|R x| / (ε : ℝ)) /
            quadraticNormalization S ε) D ∧
        (∫ x in D, (1 + ‖x‖ / Real.sqrt (ε : ℝ)) ^ k * quadraticDensity S ε x *
          Real.exp (|R x| / (ε : ℝ)) / quadraticNormalization S ε) ≤ C := by
  obtain ⟨a, ha, hq⟩ := exists_pos_mul_norm_sq_le_quadraticPhase S hS
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hD0
  obtain ⟨M₁, hM₁, hm₁⟩ := tilted_moment_bound S hS k (b := 1 / 2) (by norm_num)
  obtain ⟨M₂, hM₂, hm₂⟩ := tilted_moment_bound S hS k (sub_pos.mpr hθ1)
  let c := a * r ^ 2 / 2
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨max M₁ M₂, lt_of_lt_of_le hM₁ (le_max_left _ _), c, hc, fun ε ↦ ?_⟩
  have hε : 0 < (ε : ℝ) := ε.property.1
  have hZ := quadraticNormalization_pos S hS hε
  have hqc := continuous_quadraticPhase S
  obtain ⟨hg₁, hint₁⟩ := hm₁ ε hε
  obtain ⟨hg₂, hint₂⟩ := hm₂ ε hε
  let g₁ := fun x : EuclideanSpace ℝ (Fin d) ↦
    (1 + ‖x‖ / Real.sqrt (ε : ℝ)) ^ k *
      Real.exp (-(1 / 2 : ℝ) * quadraticPhase S x / ε) / quadraticNormalization S ε
  let g₂ := fun x : EuclideanSpace ℝ (Fin d) ↦
    (1 + ‖x‖ / Real.sqrt (ε : ℝ)) ^ k *
      Real.exp (-(1 - θ) * quadraticPhase S x / ε) / quadraticNormalization S ε
  have hg₁' : Integrable g₁ := hg₁
  have hg₂' : Integrable g₂ := hg₂
  have hnon₁ (x) : 0 ≤ g₁ x := by dsimp [g₁]; positivity
  have hnon₂ (x) : 0 ≤ g₂ x := by dsimp [g₂]; positivity
  constructor
  · let f := fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖x‖ / Real.sqrt (ε : ℝ)) ^ k * quadraticDensity S ε x /
        quadraticNormalization S ε
    have hfcont : Continuous f := by dsimp [f, quadraticDensity]; fun_prop
    have hfnon (x) : 0 ≤ f x := by dsimp [f, quadraticDensity]; positivity
    have htail (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ Dᶜ) :
        f x ≤ Real.exp (-c / (ε : ℝ)) * g₁ x := by
      have hrx : r ≤ ‖x‖ := by
        by_contra h
        exact hx (hball (by simpa only [Metric.mem_ball, dist_zero_right] using lt_of_not_ge h))
      have hcx : c ≤ (1 / 2 : ℝ) * quadraticPhase S x := by
        have hsq := pow_le_pow_left₀ hr.le hrx 2
        have h := (mul_le_mul_of_nonneg_left hsq ha.le).trans (hq x)
        dsimp [c]
        linarith only [h]
      have hex : -quadraticPhase S x / (ε : ℝ) ≤
          -c / (ε : ℝ) + -(1 / 2 : ℝ) * quadraticPhase S x / ε := by
        rw [← add_div, div_le_div_iff_of_pos_right hε]
        linarith only [hcx]
      dsimp [f, g₁, quadraticDensity]
      calc
        _ ≤ (1 + ‖x‖ / Real.sqrt (ε : ℝ)) ^ k *
            (Real.exp (-c / (ε : ℝ)) *
              Real.exp (-(1 / 2 : ℝ) * quadraticPhase S x / ε)) /
              quadraticNormalization S ε := by
          apply div_le_div_of_nonneg_right _ hZ.le
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr hex
        _ = _ := by ring
    have hg := hg₁'.const_mul (Real.exp (-c / (ε : ℝ)))
    have hle : f ≤ᵐ[volume.restrict Dᶜ] fun x ↦ Real.exp (-c / (ε : ℝ)) * g₁ x :=
      (ae_restrict_mem hD.compl).mono (fun x hx ↦ htail x hx)
    have hf : IntegrableOn f Dᶜ := hg.integrableOn.mono_nonneg
      hfcont.aestronglyMeasurable (ae_of_all _ hfnon) hle
    refine ⟨hf, ?_⟩
    calc
      (∫ x in Dᶜ, f x) ≤ ∫ x in Dᶜ, Real.exp (-c / (ε : ℝ)) * g₁ x :=
        integral_mono_ae hf hg.integrableOn hle
      _ ≤ ∫ x, Real.exp (-c / (ε : ℝ)) * g₁ x :=
        setIntegral_le_integral hg (ae_of_all _ (fun x ↦ mul_nonneg
          (Real.exp_pos _).le (hnon₁ x)))
      _ = Real.exp (-c / (ε : ℝ)) * ∫ x, g₁ x := integral_const_mul _ _
      _ ≤ Real.exp (-c / (ε : ℝ)) * max M₁ M₂ :=
        mul_le_mul_of_nonneg_left (hint₁.trans (le_max_left _ _)) (Real.exp_pos _).le
      _ = _ := mul_comm _ _
  · intro R hRm hR
    let f := fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖x‖ / Real.sqrt (ε : ℝ)) ^ k * quadraticDensity S ε x *
        Real.exp (|R x| / (ε : ℝ)) / quadraticNormalization S ε
    have hfm : Measurable f := by dsimp [f, quadraticDensity]; fun_prop
    have hfnon (x) : 0 ≤ f x := by dsimp [f, quadraticDensity]; positivity
    have hdom (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ D) : f x ≤ g₂ x := by
      have hex : -quadraticPhase S x / (ε : ℝ) + |R x| / ε ≤
          -(1 - θ) * quadraticPhase S x / ε := by
        rw [← add_div, div_le_div_iff_of_pos_right hε]
        nlinarith only [hR x hx]
      dsimp [f, g₂, quadraticDensity]
      rw [mul_assoc ((1 + ‖x‖ / Real.sqrt (ε : ℝ)) ^ k), ← Real.exp_add]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (by positivity)) hZ.le
    have hle : f ≤ᵐ[volume.restrict D] g₂ :=
      (ae_restrict_mem hD).mono (fun x hx ↦ hdom x hx)
    have hf : IntegrableOn f D := hg₂'.integrableOn.mono_nonneg
      hfm.aestronglyMeasurable (ae_of_all _ hfnon) hle
    refine ⟨hf, ?_⟩
    exact (integral_mono_ae hf hg₂'.integrableOn hle).trans
      ((setIntegral_le_integral hg₂' (ae_of_all _ hnon₂)).trans
        (hint₂.trans (le_max_right _ _)))

end EyringKramer

end
