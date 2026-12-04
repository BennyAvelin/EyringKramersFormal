/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Gaussian.Density

/-! # Polynomial Gaussian tails

Beyond a fixed radius in physical coordinates, a polynomial Gaussian moment is exponentially small
in `1/ε` after rescaling. This controls the error caused by a cutoff that equals one near the
origin.
-/

public noncomputable section

open MeasureTheory Matrix MvPolynomial Set
open scoped RealInnerProductSpace

namespace EyringKramer.CorrectorAnalysis

private lemma norm_le_exp_sq {k : ℝ} (hk : 0 < k) (t : ℝ) :
    t ≤ (1 + 1 / k) * Real.exp (k * t ^ 2) := by
  have he : 1 ≤ Real.exp (k * t ^ 2) := Real.one_le_exp (by positivity)
  have hs : k * t ^ 2 ≤ Real.exp (k * t ^ 2) := le_trans (by linarith) (Real.add_one_le_exp _)
  have ht' : t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  have hs' : t ^ 2 ≤ (1 / k) * Real.exp (k * t ^ 2) := by
    apply (mul_le_mul_iff_right₀ hk).mp
    calc k * t ^ 2 ≤ Real.exp (k * t ^ 2) := hs
      _ = k * ((1 / k) * Real.exp (k * t ^ 2)) := by field_simp
  nlinarith only [ht', he, hs']

private lemma polynomial_exp_bound {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    ∀ k : ℝ, 0 < k → ∃ K : ℝ, 0 ≤ K ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        |eval (WithLp.ofLp x) P| ≤ K * Real.exp (k * ‖x‖ ^ 2) := by
  induction P using MvPolynomial.induction_on with
  | C r =>
      intro k hk
      refine ⟨|r|, abs_nonneg _, fun x => ?_⟩
      simp only [eval_C]
      exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
  | add P Q hP hQ =>
      intro k hk
      obtain ⟨A, hA, hP⟩ := hP k hk
      obtain ⟨B, hB, hQ⟩ := hQ k hk
      refine ⟨A + B, add_nonneg hA hB, fun x => ?_⟩
      simp only [eval_add]
      calc |eval (WithLp.ofLp x) P + eval (WithLp.ofLp x) Q|
          ≤ |eval (WithLp.ofLp x) P| + |eval (WithLp.ofLp x) Q| := abs_add_le _ _
        _ ≤ A * Real.exp (k * ‖x‖ ^ 2) + B * Real.exp (k * ‖x‖ ^ 2) :=
          add_le_add (hP x) (hQ x)
        _ = _ := by ring
  | mul_X P i hP =>
      intro k hk
      obtain ⟨A, hA, hP⟩ := hP (k / 2) (half_pos hk)
      refine ⟨A * (1 + 1 / (k / 2)), by positivity, fun x => ?_⟩
      have hx : |x i| ≤ ‖x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
      simp only [eval_mul, eval_X, abs_mul]
      calc |eval (WithLp.ofLp x) P| * |x i|
          ≤ (A * Real.exp (k / 2 * ‖x‖ ^ 2)) *
              ((1 + 1 / (k / 2)) * Real.exp (k / 2 * ‖x‖ ^ 2)) :=
            mul_le_mul (hP x) (hx.trans (norm_le_exp_sq (half_pos hk) _))
              (abs_nonneg _) (by positivity)
        _ = _ := by
          rw [mul_mul_mul_comm, ← Real.exp_add]
          congr 2
          ring

private lemma eval_continuous {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) => eval (WithLp.ofLp x) P) :=
  P.continuous_eval.comp (by fun_prop)

private lemma integrable_polynomial_radial {d : ℕ} (P : MvPolynomial (Fin d) ℝ)
    {k : ℝ} (hk : 0 < k) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      |eval (WithLp.ofLp x) P| * Real.exp (-k * ‖x‖ ^ 2)) := by
  obtain ⟨K, hK, hbound⟩ := polynomial_exp_bound P (k / 2) (half_pos hk)
  apply ((integrable_isotropic_gaussian (d := d) (half_pos hk)).const_mul K).mono'
    ((eval_continuous P).abs.mul (by fun_prop)).aestronglyMeasurable
  filter_upwards [] with x
  simp only [Pi.mul_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))]
  calc |eval (WithLp.ofLp x) P| * Real.exp (-k * ‖x‖ ^ 2)
      ≤ (K * Real.exp (k / 2 * ‖x‖ ^ 2)) * Real.exp (-k * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (hbound x) (Real.exp_nonneg _)
    _ = K * Real.exp (-(k / 2) * ‖x‖ ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

private lemma integrable_polynomial_phase {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) (P : MvPolynomial (Fin d) ℝ) {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      |eval (WithLp.ofLp x) P| * Real.exp (-a * quadraticPhase S x)) := by
  obtain ⟨m, hm, hcoerc⟩ := exists_pos_mul_norm_sq_le_quadraticPhase S hS
  apply (integrable_polynomial_radial P (mul_pos ha hm)).mono'
    ((eval_continuous P).abs.mul
      ((continuous_quadraticPhase S).const_mul (-a)).rexp).aestronglyMeasurable
  filter_upwards [] with x
  simp only [Pi.mul_apply, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply Real.exp_le_exp.mpr
  calc -a * quadraticPhase S x ≤ -a * (m * ‖x‖ ^ 2) :=
      mul_le_mul_of_nonpos_left (hcoerc x) (neg_nonpos.mpr ha.le)
    _ = _ := by ring

private lemma tail_estimate {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (P : MvPolynomial (Fin d) ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ C c : ℝ, 0 < c ∧ ∀ ε : Ioc (0 : ℝ) 1,
      (∫ x in {x : EuclideanSpace ℝ (Fin d) | b / Real.sqrt (ε : ℝ) ≤ ‖x‖},
        |eval (WithLp.ofLp x) P| * Real.exp (-a * quadraticPhase S x)) ≤
          C * Real.exp (-c / (ε : ℝ)) := by
  obtain ⟨m, hm, hcoerc⟩ := exists_pos_mul_norm_sq_le_quadraticPhase S hS
  let w := fun x : EuclideanSpace ℝ (Fin d) =>
    |eval (WithLp.ofLp x) P| * Real.exp (-(a / 2) * quadraticPhase S x)
  have hw : Integrable w := integrable_polynomial_phase S hS P (half_pos ha)
  refine ⟨∫ x, w x, a / 2 * m * b ^ 2, by positivity, fun ε => ?_⟩
  have he : 0 < (ε : ℝ) := ε.property.1
  let s := {x : EuclideanSpace ℝ (Fin d) | b / Real.sqrt (ε : ℝ) ≤ ‖x‖}
  have hpoint : ∀ x ∈ s,
      |eval (WithLp.ofLp x) P| * Real.exp (-a * quadraticPhase S x) ≤
        Real.exp (-(a / 2 * m * b ^ 2) / (ε : ℝ)) * w x := by
    intro x hx
    have hrad : b ^ 2 / (ε : ℝ) ≤ ‖x‖ ^ 2 := by
      have h := mul_self_le_mul_self (by positivity : 0 ≤ b / Real.sqrt (ε : ℝ)) hx
      simpa only [← sq, div_pow, Real.sq_sqrt he.le] using h
    have hphase : m * (b ^ 2 / (ε : ℝ)) ≤ quadraticPhase S x :=
      (mul_le_mul_of_nonneg_left hrad hm.le).trans (hcoerc x)
    calc |eval (WithLp.ofLp x) P| * Real.exp (-a * quadraticPhase S x)
        ≤ |eval (WithLp.ofLp x) P| *
          Real.exp (-(a / 2 * m * b ^ 2) / (ε : ℝ) - a / 2 * quadraticPhase S x) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            apply Real.exp_le_exp.mpr
            have := mul_le_mul_of_nonneg_left hphase (half_pos ha).le
            simp only [div_eq_mul_inv] at this ⊢
            nlinarith only [this]
      _ = _ := by
        dsimp [w]
        rw [show -(a / 2 * m * b ^ 2) / (ε : ℝ) - a / 2 * quadraticPhase S x =
          -(a / 2 * m * b ^ 2) / (ε : ℝ) + -(a / 2) * quadraticPhase S x by ring,
          Real.exp_add]
        ring
  calc (∫ x in s, |eval (WithLp.ofLp x) P| * Real.exp (-a * quadraticPhase S x))
      ≤ ∫ x in s, Real.exp (-(a / 2 * m * b ^ 2) / (ε : ℝ)) * w x := by
        apply integral_mono_ae (integrable_polynomial_phase S hS P ha).integrableOn
          (hw.const_mul _).integrableOn
        exact ae_restrict_of_forall_mem (by measurability) hpoint
    _ ≤ ∫ x, Real.exp (-(a / 2 * m * b ^ 2) / (ε : ℝ)) * w x :=
      setIntegral_le_integral (hw.const_mul _) (ae_of_all _ (fun x => by
        dsimp [w]
        positivity))
    _ = _ := by rw [integral_const_mul, mul_comm]

private lemma cutoff_error_le_tail {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) (P : MvPolynomial (Fin d) ℝ) (a b : ℝ) (ha : 0 < a)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : Measurable χ)
    (hχrange : ∀ x, χ x ∈ Icc (0 : ℝ) 1) (hχone : ∀ x, ‖x‖ < b → χ x = 1)
    (ε : Ioc (0 : ℝ) 1) :
    |(∫ x : EuclideanSpace ℝ (Fin d),
        χ (Real.sqrt (ε : ℝ) • x) ^ 2 * eval (WithLp.ofLp x) P *
          Real.exp (-a * quadraticPhase S x)) -
      (∫ x : EuclideanSpace ℝ (Fin d),
        eval (WithLp.ofLp x) P * Real.exp (-a * quadraticPhase S x))| ≤
      ∫ x in {x : EuclideanSpace ℝ (Fin d) | b / Real.sqrt (ε : ℝ) ≤ ‖x‖},
        |eval (WithLp.ofLp x) P| * Real.exp (-a * quadraticPhase S x) := by
  let f := fun x : EuclideanSpace ℝ (Fin d) =>
    eval (WithLp.ofLp x) P * Real.exp (-a * quadraticPhase S x)
  let w := fun x : EuclideanSpace ℝ (Fin d) =>
    |eval (WithLp.ofLp x) P| * Real.exp (-a * quadraticPhase S x)
  let q := fun x : EuclideanSpace ℝ (Fin d) => χ (Real.sqrt (ε : ℝ) • x) ^ 2
  let s := {x : EuclideanSpace ℝ (Fin d) | b / Real.sqrt (ε : ℝ) ≤ ‖x‖}
  have hs : MeasurableSet s := by dsimp [s]; measurability
  have hw : Integrable w := integrable_polynomial_phase S hS P ha
  have hfcont : Continuous f :=
    (eval_continuous P).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_quadraticPhase S)))
  have hfnorm (x) : ‖f x‖ = w x := by
    simp only [f, w, norm_mul, Real.norm_eq_abs, Real.abs_exp]
  have hf : Integrable f := hw.mono' hfcont.aestronglyMeasurable
    (ae_of_all _ (fun x => (hfnorm x).le))
  have hq : Measurable q := (hχ.comp (by fun_prop)).pow_const 2
  have hqrange (x) : q x ∈ Icc (0 : ℝ) 1 := by
    have h := hχrange (Real.sqrt (ε : ℝ) • x)
    exact ⟨sq_nonneg _, (sq_le_one_iff_abs_le_one _).mpr (abs_le.mpr ⟨by linarith [h.1], h.2⟩)⟩
  have hqf : Integrable (fun x => q x * f x) :=
    hf.bdd_mul hq.aestronglyMeasurable (ae_of_all _ (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hqrange x).1]
      exact (hqrange x).2))
  have hbound : ∀ x, ‖q x * f x - f x‖ ≤ s.indicator w x := by
    intro x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, ← sub_one_mul, norm_mul, hfnorm, Real.norm_eq_abs]
      have habs : |q x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [(hqrange x).1], by
        linarith [(hqrange x).2]⟩
      exact mul_le_of_le_one_left (by dsimp [w]; positivity) habs
    · have hlt : ‖x‖ < b / Real.sqrt (ε : ℝ) := lt_of_not_ge hx
      have he : 0 < Real.sqrt (ε : ℝ) := Real.sqrt_pos.mpr ε.property.1
      have hscale : ‖Real.sqrt (ε : ℝ) • x‖ < b := by
        rw [norm_smul, Real.norm_of_nonneg he.le, mul_comm]
        exact (lt_div_iff₀ he).mp hlt
      have hqx : q x = 1 := by dsimp [q]; rw [hχone _ hscale, one_pow]
      rw [hqx, one_mul, sub_self, norm_zero, indicator_of_notMem hx]
  have h := norm_integral_le_of_norm_le (hw.indicator hs) (ae_of_all _ hbound)
  rw [integral_indicator hs, integral_sub hqf hf, Real.norm_eq_abs] at h
  simpa only [f, q, mul_assoc] using h

/-- For positive definite precision and `a, b > 0`, the absolute polynomial Gaussian moment on
`‖ξ‖ ≥ b / √ε` is bounded by `C * exp(-c/ε)` with `c > 0`. A measurable `[0, 1]`-valued cutoff
equal to one on `‖x‖ < b` changes the full moment by an error of the same form when its square is
evaluated at `√ε • ξ`. -/
theorem polynomial_gaussian_tail {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) (P : MvPolynomial (Fin d) ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∃ C c : ℝ, 0 < c ∧ ∀ ε : Ioc (0 : ℝ) 1,
      (∫ ξ in {ξ : EuclideanSpace ℝ (Fin d) | b / Real.sqrt (ε : ℝ) ≤ ‖ξ‖},
        |eval (WithLp.ofLp ξ) P| * Real.exp (-a * quadraticPhase S ξ)) ≤
          C * Real.exp (-c / (ε : ℝ))) ∧
    ∀ χ : EuclideanSpace ℝ (Fin d) → ℝ, Measurable χ →
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) → (∀ x, ‖x‖ < b → χ x = 1) →
      ∃ C c : ℝ, 0 < c ∧ ∀ ε : Ioc (0 : ℝ) 1,
        |(∫ ξ : EuclideanSpace ℝ (Fin d),
            χ (Real.sqrt (ε : ℝ) • ξ) ^ 2 * eval (WithLp.ofLp ξ) P *
              Real.exp (-a * quadraticPhase S ξ)) -
          (∫ ξ : EuclideanSpace ℝ (Fin d),
            eval (WithLp.ofLp ξ) P * Real.exp (-a * quadraticPhase S ξ))| ≤
          C * Real.exp (-c / (ε : ℝ)) := by
  obtain ⟨C, c, hc, htail⟩ := tail_estimate S hS P a b ha hb
  refine ⟨⟨C, c, hc, htail⟩, fun χ hχ hχrange hχone => ⟨C, c, hc, fun ε => ?_⟩⟩
  exact (cutoff_error_le_tail S hS P a b ha χ hχ hχrange hχone ε).trans (htail ε)

end EyringKramer.CorrectorAnalysis

end
