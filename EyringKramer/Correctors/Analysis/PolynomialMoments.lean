/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Gaussian.Density
public import EyringKramer.Frozen.Defs.GaussMean

/-! # Polynomial Gaussian moments

Polynomials are integrable against Gaussian densities with positive definite precision. Odd
polynomials have zero mean by symmetry.
-/

public noncomputable section

open MeasureTheory Matrix MvPolynomial ProbabilityTheory

namespace EyringKramer.CorrectorAnalysis

variable {d : ℕ}

private theorem polynomial_radial_gaussian_integrable (P : MvPolynomial (Fin d) ℝ)
    {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
      eval (WithLp.ofLp x) P * Real.exp (-b * ‖x‖ ^ 2)) := by
  have hpi : Integrable (fun x : Fin d → ℝ =>
      eval x P * Real.exp (-b * ∑ i, x i ^ 2)) := by
    induction P using MvPolynomial.induction_on' with
    | monomial u a =>
        have hprod : Integrable (fun x : Fin d → ℝ =>
            ∏ i, (x i ^ u i * Real.exp (-b * x i ^ 2))) :=
          Integrable.fintype_prod (fun i => by
            simpa only [Real.rpow_natCast] using
              (integrable_rpow_mul_exp_neg_mul_sq hb
                (s := (u i : ℝ)) (by
                  exact lt_of_lt_of_le (by norm_num : (-1 : ℝ) < 0) (Nat.cast_nonneg _))))
        convert hprod.const_mul a using 1
        ext x
        simp only [eval_monomial, Finsupp.prod_pow, Finset.prod_mul_distrib,
          ← Real.exp_sum, ← Finset.mul_sum]
        ring
    | add p q hp hq =>
        convert hp.add hq using 1
        ext x
        simp only [eval_add, add_mul, Pi.add_apply]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  convert hpi using 1
  ext x
  simp only [Function.comp_def]
  congr 2
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]

private theorem integral_odd_stdGaussian (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ∀ x, f (-x) = -f x) :
    (∫ x, f x ∂stdGaussian (EuclideanSpace ℝ (Fin d))) = 0 := by
  have hmap : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x => -x) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  have h := integral_map_equiv (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
    (MeasurableEquiv.neg _) f
  rw [show (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin d)) : _ → _) =
    (fun x => -x) from rfl, hmap] at h
  simp_rw [hf] at h
  rw [integral_neg] at h
  linarith only [h]

/-- For positive definite `S` and `a > 0`, a polynomial is absolutely integrable against
`exp(-a * quadraticPhase S ξ)`. If the polynomial is odd, both its integral against this density
and its Gaussian mean `gaussMean S hS` vanish. -/
theorem polynomial_gaussian_integrable {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.PosDef) (P : MvPolynomial (Fin d) ℝ) (a : ℝ) (ha : 0 < a) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      |eval (WithLp.ofLp ξ) P| * Real.exp (-a * quadraticPhase S ξ)) ∧
    ((∀ ξ : Fin d → ℝ, eval (-ξ) P = -eval ξ P) →
      (∫ ξ : EuclideanSpace ℝ (Fin d),
        eval (WithLp.ofLp ξ) P * Real.exp (-a * quadraticPhase S ξ)) = 0 ∧
      gaussMean S hS P = 0) := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_mul_norm_sq_le_quadraticPhase S hS
  have hrad := (polynomial_radial_gaussian_integrable P (mul_pos ha hc)).abs
  have hint : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      |eval (WithLp.ofLp ξ) P| * Real.exp (-a * quadraticPhase S ξ)) := by
    apply hrad.mono' (by
      exact ((P.continuous_eval.comp (PiLp.continuous_ofLp 2 _)).abs.mul
        ((continuous_quadraticPhase S).const_mul (-a)).rexp).aestronglyMeasurable)
    apply ae_of_all
    intro x
    simp only [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hbound x) ha.le
    linarith only [h]
  refine ⟨hint, fun hodd => ⟨?_, ?_⟩⟩
  · have h := integral_neg_eq_self
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        eval (WithLp.ofLp ξ) P * Real.exp (-a * quadraticPhase S ξ)) volume
    simp only [WithLp.ofLp_neg, hodd, quadraticPhase_neg, neg_mul] at h
    rw [integral_neg] at h
    simp only [neg_mul]
    linarith only [h]
  · unfold gaussMean multivariateGaussian
    rw [integral_map (f := fun ξ : EuclideanSpace ℝ (Fin d) => eval (WithLp.ofLp ξ) P)
      (by fun_prop) (P.continuous_eval.comp (PiLp.continuous_ofLp 2 _)).aestronglyMeasurable]
    simp only [zero_add]
    apply integral_odd_stdGaussian
    intro x
    simp only [map_neg, WithLp.ofLp_neg, hodd]

end EyringKramer.CorrectorAnalysis

end
