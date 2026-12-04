/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Gaussian.Density
public import EyringKramer.Foundations.Gaussian
import EyringKramer.Lib.Gaussian.Normalization
import EyringKramer.Lib.Gaussian.Moments

/-!
# Gaussian moments and rescaled polynomial tails

For every positive definite precision matrix, establish Gaussian normalization,
polynomial integrability, vanishing odd means, and exponential bounds on polynomial
tails outside balls of radius `r / √ε`.
-/

public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial ProbabilityTheory
open scoped RealInnerProductSpace MatrixOrder ENNReal NNReal

namespace EyringKramer.Time

variable {d : ℕ}

private theorem integrable_norm_moment (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (k : ℕ) : Integrable (fun x : EuclideanSpace ℝ (Fin d) => (1 + ‖x‖) ^ k)
      (gaussianOfPrecision S hS) := by
  have : IsGaussian (gaussianOfPrecision S hS) := by
    unfold gaussianOfPrecision
    infer_instance
  have h := (memLp_const (μ := gaussianOfPrecision S hS) (p := (k : ℝ≥0∞)) (1 : ℝ)).add
    (IsGaussian.memLp_id (gaussianOfPrecision S hS) (k : ℝ≥0∞) (by simp)).norm
  have hn (x : EuclideanSpace ℝ (Fin d)) : ‖1 + ‖x‖‖ = 1 + ‖x‖ :=
    Real.norm_of_nonneg (by positivity)
  simpa only [Pi.add_apply, id_eq, hn] using h.integrable_norm_pow'

private theorem weighted_polynomial_integrable
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) {a : ℝ}
    (ha : Integrable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (a * ‖x‖ ^ 2))
      (gaussianOfPrecision S hS)) (p : MvPolynomial (Fin d) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      |eval (WithLp.ofLp x) p| * Real.exp ((a / 2) * ‖x‖ ^ 2))
      (gaussianOfPrecision S hS) := by
  have hp : MemLp (fun x : EuclideanSpace ℝ (Fin d) => |eval (WithLp.ofLp x) p|) 2
      (gaussianOfPrecision S hS) := by
    apply (memLp_two_iff_integrable_sq
      (p.continuous_eval.comp (PiLp.continuous_ofLp 2 _)).abs.aestronglyMeasurable).2
    apply ((gaussian_polynomial_moments S hS).1 (p * p)).congr
    filter_upwards with x
    change eval (WithLp.ofLp x) (p * p) = |eval (WithLp.ofLp x) p| ^ 2
    rw [MvPolynomial.eval_mul, sq_abs, pow_two]
  have he : MemLp (fun x : EuclideanSpace ℝ (Fin d) =>
      Real.exp ((a / 2) * ‖x‖ ^ 2)) 2 (gaussianOfPrecision S hS) := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).2
    convert ha using 1
    funext x
    rw [← Real.exp_natCast_mul]
    congr 1
    norm_num
    ring
  exact hp.integrable_mul he

private theorem rescaled_tails (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) :
    ∃ c > 0, ∀ (p : MvPolynomial (Fin d) ℝ) (r : ℝ), 0 < r →
      ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        IntegrableOn (fun x : EuclideanSpace ℝ (Fin d) => |eval (WithLp.ofLp x) p|)
          (Metric.ball 0 (r / Real.sqrt (ε : ℝ)))ᶜ (gaussianOfPrecision S hS) ∧
        (∫ x in (Metric.ball 0 (r / Real.sqrt (ε : ℝ)))ᶜ,
          |eval (WithLp.ofLp x) p| ∂gaussianOfPrecision S hS) ≤
            C * Real.exp (-c * r ^ 2 / (ε : ℝ)) := by
  have : IsGaussian (gaussianOfPrecision S hS) := by
    unfold gaussianOfPrecision
    infer_instance
  obtain ⟨a, ha, hai⟩ := IsGaussian.exists_integrable_exp_sq (gaussianOfPrecision S hS)
  refine ⟨a / 2, by positivity, ?_⟩
  intro p r hr
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x =>
    |eval (WithLp.ofLp x) p| * Real.exp ((a / 2) * ‖x‖ ^ 2)
  have hwi : Integrable w (gaussianOfPrecision S hS) :=
    weighted_polynomial_integrable S hS hai p
  have hwn (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ w x :=
    mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
  let C := (∫ x, w x ∂gaussianOfPrecision S hS) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (integral_nonneg hwn) zero_lt_one
  refine ⟨C, hC, 1, zero_lt_one, ?_⟩
  intro ε _
  have hε : 0 < (ε : ℝ) := ε.property.1
  let R := r / Real.sqrt (ε : ℝ)
  have hR : 0 ≤ R := (div_pos hr (Real.sqrt_pos.2 hε)).le
  have hpi := ((gaussian_polynomial_moments S hS).1 p).abs
  refine ⟨hpi.integrableOn, ?_⟩
  have hpoint (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ (Metric.ball 0 R)ᶜ) :
      |eval (WithLp.ofLp x) p| ≤ Real.exp (-(a / 2) * R ^ 2) * w x := by
    have hxR : R ≤ ‖x‖ := by
      simpa only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] using hx
    have hsq : R ^ 2 ≤ ‖x‖ ^ 2 := pow_le_pow_left₀ hR hxR 2
    calc
      |eval (WithLp.ofLp x) p| ≤
          |eval (WithLp.ofLp x) p| * Real.exp ((a / 2) * (‖x‖ ^ 2 - R ^ 2)) :=
        le_mul_of_one_le_right (abs_nonneg _)
          (Real.one_le_exp_iff.2 (mul_nonneg (by positivity) (sub_nonneg.2 hsq)))
      _ = |eval (WithLp.ofLp x) p| *
          (Real.exp (-(a / 2) * R ^ 2) * Real.exp ((a / 2) * ‖x‖ ^ 2)) := by
        rw [← Real.exp_add]
        congr 2
        ring
      _ = Real.exp (-(a / 2) * R ^ 2) * w x := by dsimp [w]; ring
  have htail : (∫ x in (Metric.ball 0 R)ᶜ, w x ∂gaussianOfPrecision S hS) ≤
      ∫ x, w x ∂gaussianOfPrecision S hS :=
    setIntegral_le_integral hwi (ae_of_all _ hwn)
  have hexp : -(a / 2) * R ^ 2 = -(a / 2) * r ^ 2 / (ε : ℝ) := by
    dsimp [R]
    rw [div_pow, Real.sq_sqrt hε.le]
    ring
  calc
    (∫ x in (Metric.ball 0 R)ᶜ, |eval (WithLp.ofLp x) p|
        ∂gaussianOfPrecision S hS) ≤
        ∫ x in (Metric.ball 0 R)ᶜ, Real.exp (-(a / 2) * R ^ 2) * w x
          ∂gaussianOfPrecision S hS :=
      setIntegral_mono_on hpi.integrableOn (hwi.const_mul _).integrableOn
        measurableSet_ball.compl hpoint
    _ = Real.exp (-(a / 2) * R ^ 2) *
        ∫ x in (Metric.ball 0 R)ᶜ, w x ∂gaussianOfPrecision S hS := integral_const_mul _ _
    _ ≤ Real.exp (-(a / 2) * R ^ 2) * (∫ x, w x ∂gaussianOfPrecision S hS) :=
      mul_le_mul_of_nonneg_left htail (Real.exp_nonneg _)
    _ ≤ C * Real.exp (-(a / 2) * r ^ 2 / (ε : ℝ)) := by
      rw [hexp, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.exp_nonneg _)

/-- Precision normalization, all polynomial moments, oddness, and Gaussian rescaled tails.
The decay rate is chosen from Fernique's theorem before the polynomial and radius. -/
theorem gaussian_moments_and_rescaled_tails
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) :
    0 < quadraticNormalization S 1 ∧
    Integrable (quadraticDensity S 1) ∧
    (∫ ξ, quadraticDensity S 1 ξ) = quadraticNormalization S 1 ∧
    (∀ p : MvPolynomial (Fin d) ℝ,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => eval (WithLp.ofLp ξ) p)
        (gaussianOfPrecision S hS)) ∧
    (∀ k : ℕ, Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (1 + ‖ξ‖) ^ k)
      (gaussianOfPrecision S hS)) ∧
    (∀ p : MvPolynomial (Fin d) ℝ,
      (∀ ξ : EuclideanSpace ℝ (Fin d),
        eval (WithLp.ofLp (-ξ)) p = -eval (WithLp.ofLp ξ) p) → gaussMean S hS p = 0) ∧
    ∃ c > 0, ∀ (p : MvPolynomial (Fin d) ℝ) (r : ℝ), 0 < r →
      ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) => |eval (WithLp.ofLp ξ) p|)
          (Metric.ball 0 (r / Real.sqrt (ε : ℝ)))ᶜ (gaussianOfPrecision S hS) ∧
        (∫ ξ in (Metric.ball 0 (r / Real.sqrt (ε : ℝ)))ᶜ,
          |eval (WithLp.ofLp ξ) p| ∂gaussianOfPrecision S hS) ≤
            C * Real.exp (-c * r ^ 2 / (ε : ℝ)) := by
  have h := gaussian_precision_density S hS
  have hm := gaussian_polynomial_moments S hS
  exact ⟨h.2.1, h.1, h.2.2.1, hm.1, integrable_norm_moment S hS,
    hm.2.1, rescaled_tails S hS⟩

end EyringKramer.Time

end
