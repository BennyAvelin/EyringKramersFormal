/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Algebra.Profile
public import EyringKramer.Correctors.Algebra.Frame
public import EyringKramer.Frozen.Defs.CorrectorField
public import EyringKramer.Frozen.Defs.IsCorrectorSeq
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
import EyringKramer.Setting.SaddleTaylor
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Gradients of the local corrector profiles

The leading profile has the Gaussian tail derivative. For each higher profile, the
product rule gives the polynomial field formula `∇h_k = f r_k`, where `f` is the
one-dimensional Gaussian tail derivative evaluated at the longitudinal coordinate.
-/

@[expose] public noncomputable section

open MeasureTheory MvPolynomial
open scoped InnerProductSpace RealInnerProductSpace NNReal

namespace EyringKramer

variable {d : ℕ}

private theorem CorrectorData.hasGradientAt_correctorProfile (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (k : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (correctorProfile D p k)
      (leadingProfileDeriv D.lam ⟪D.e, ξ⟫ • evalVec (correctorField D p k) ξ) ξ := by
  classical
  by_cases hk : k = 0
  · have hi : Integrable (fun t : ℝ => Real.exp (-(D.lam * t ^ 2 / 2))) := by
      convert integrable_exp_neg_mul_sq (half_pos D.lam_pos) using 1
      ext t
      congr 1
      ring
    have hc : Continuous (fun t : ℝ => Real.exp (-(D.lam * t ^ 2 / 2))) := by
      fun_prop
    have htail := hi.integrableOn.hasDerivAt_integral_Ioi
      (a := ⟪D.e, ξ⟫ - 1) hc.continuousAt (by linarith)
    have hlead : HasDerivAt (leadingProfile D.lam)
        (leadingProfileDeriv D.lam ⟪D.e, ξ⟫) ⟪D.e, ξ⟫ := by
      convert htail.const_mul (Real.sqrt (D.lam / (2 * Real.pi))) using 1
      · rfl
      · simp only [leadingProfileDeriv, mul_neg]
    have h := hlead.comp_hasGradientAt (TauCeti.hasGradientAt_inner_const_left D.e ξ)
    have he : evalVec (correctorField D p k) ξ = D.e := by
      ext i
      simp only [evalVec, correctorField, hk, ite_true, PiLp.toLp_apply, eval_C]
    rw [he]
    convert h using 1
    ext x
    simp only [correctorProfile, hk, ite_true, Function.comp_def]
  · have hf : HasDerivAt (leadingProfileDeriv D.lam)
        (-D.lam * ⟪D.e, ξ⟫ * leadingProfileDeriv D.lam ⟪D.e, ξ⟫) ⟪D.e, ξ⟫ := by
      let v : ℝ≥0 := ⟨D.lam⁻¹, inv_nonneg.mpr D.lam_pos.le⟩
      have hv : (v : ℝ) = D.lam⁻¹ := rfl
      have hnorm : (2 * Real.pi * D.lam⁻¹)⁻¹ = D.lam / (2 * Real.pi) := by
        field_simp [D.lam_pos.ne', Real.pi_ne_zero]
      have hform : leadingProfileDeriv D.lam = -ProbabilityTheory.gaussianPDFReal 0 v := by
        funext t
        rw [leadingProfileDeriv, Pi.neg_apply, ProbabilityTheory.gaussianPDFReal, hv,
          ← Real.sqrt_inv, hnorm, sub_zero]
        congr 2
        field_simp [D.lam_pos.ne']
      rw [hform]
      simpa only [Pi.neg_apply, hv, sub_zero, div_inv_eq_mul, neg_mul, mul_neg,
        mul_comm ⟪D.e, ξ⟫ D.lam] using
        (TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 v ⟪D.e, ξ⟫).neg
    have hp : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin d) => eval (WithLp.ofLp y) (p k)) ξ :=
      (MvPolynomial.contDiff_eval_euclidean_algebraMap
        (𝕜 := ℝ) (k := 1) (p k)).differentiable one_ne_zero ξ
    have h := (hf.comp_hasFDerivAt ξ (innerSL ℝ D.e).hasFDerivAt).mul hp.hasFDerivAt
    have haxis := eval_sum_C_mul_X D.e ξ
    rw [hasGradientAt_iff_hasFDerivAt]
    convert h using 1
    · ext x
      simp only [correctorProfile, ite_eq_right hk, Function.comp_def, Pi.mul_apply]
    · ext v
      simp only [InnerProductSpace.toDual_apply_apply, add_apply, smul_apply,
        smul_eq_mul, innerSL_apply_apply, MvPolynomial.fderiv_eval_euclidean_apply,
        Function.comp_def]
      generalize hσ : ⟪D.e, ξ⟫ = σ at haxis ⊢
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, evalVec,
        WithLp.ofLp_smul, Pi.smul_apply, correctorField, ite_eq_right hk,
        map_sub, map_mul, eval_C, haxis, smul_eq_mul]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _hi
      ring

/-- For any solution of the canonical saddle recursion and every index `k`, the local
profile has gradient `f(e · ξ) r_k(ξ)` at every `ξ`, where `f = leadingProfileDeriv λ`
and `r_k` is the polynomial returned by `correctorField`. -/
theorem hasGradientAt_correctorProfile {d : ℕ} (V : EKPotential d) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ)
        (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p) (k : ℕ)
        (ξ : EuclideanSpace ℝ (Fin d)),
        HasGradientAt (correctorProfile (saddleCorrectorData V hS) p k)
          (leadingProfileDeriv (saddleCorrectorData V hS).lam
            ⟪(saddleCorrectorData V hS).e, ξ⟫ •
              evalVec (correctorField (saddleCorrectorData V hS) p k) ξ) ξ := by
  refine ⟨(saddle_precision_posDef V).1, ?_⟩
  intro p _hp k ξ
  exact CorrectorData.hasGradientAt_correctorProfile _ p k ξ

end EyringKramer

end
