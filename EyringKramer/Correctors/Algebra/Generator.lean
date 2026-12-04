/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Algebra.Profile
public import EyringKramer.Frozen.Defs.OuOperator
import EyringKramer.Correctors.Algebra.Frame
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Conjugation of the quadratic generator by the Gaussian profile

Differentiating a Gaussian times a polynomial gives the conjugation identity for the
quadratic saddle generator. The saddle-axis eigenvector relation cancels the longitudinal
terms against the quadratic drift.
-/

public noncomputable section

open Matrix MvPolynomial
open scoped Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-- The signed Gaussian `f = leadingProfileDeriv λ` has derivative `-λσ f(σ)` at `σ`. -/
theorem hasDerivAt_leadingProfileDeriv (lam s : ℝ) :
    HasDerivAt (leadingProfileDeriv lam) (-lam * s * leadingProfileDeriv lam s) s := by
  have h := (((hasDerivAt_id s).pow 2).const_mul lam).div_const 2
  convert ((h.neg.exp.const_mul (Real.sqrt (lam / (2 * Real.pi)))).neg) using 1
  · rfl
  · simp only [id_eq, leadingProfileDeriv, Pi.neg_apply, Pi.pow_apply]
    ring

/-- At `x`, the Fréchet derivative of `f(e · x) p(x)` is the sum of `f(e · x) Dp(x)` and
the linear functional `v ↦ p(x) f'(e · x) ⟪e, v⟫`, with `f = leadingProfileDeriv λ`. -/
private theorem hasFDerivAt_leadingProfileDeriv_mul (lam : ℝ) (e x : EuclideanSpace ℝ (Fin d))
    (p : MvPolynomial (Fin d) ℝ) :
    HasFDerivAt (fun y => leadingProfileDeriv lam ⟪e, y⟫ * eval (WithLp.ofLp y) p)
      (leadingProfileDeriv lam ⟪e, x⟫ •
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) => eval (WithLp.ofLp y) p) x +
        eval (WithLp.ofLp x) p • ((-lam * ⟪e, x⟫ * leadingProfileDeriv lam ⟪e, x⟫) •
          innerSL ℝ e)) x := by
  have ha := AnalyticOnNhd.eval_continuousLinearMap'
    (fun i : Fin d => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) p
  have hp := (ha x (Set.mem_univ x)).differentiableAt
  have hf := (hasDerivAt_leadingProfileDeriv lam ⟪e, x⟫).comp_hasFDerivAt x
    (innerSL ℝ e).hasFDerivAt
  exact hf.mul hp.hasFDerivAt

private theorem contDiff_profile (lam : ℝ) (e : EuclideanSpace ℝ (Fin d))
    (n : WithTop ℕ∞) : ContDiff ℝ n (fun x => leadingProfileDeriv lam ⟪e, x⟫) := by
  have hi : ContDiff ℝ n (fun x => ⟪e, x⟫) := (innerSL ℝ e).contDiff
  have hq := ((contDiff_const (c := lam)).mul (hi.pow 2)).div_const (2 : ℝ)
  exact (contDiff_const.mul hq.neg.exp).neg

private theorem fderiv_profile_mul (lam : ℝ) (e : EuclideanSpace ℝ (Fin d))
    (p : MvPolynomial (Fin d) ℝ) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y => leadingProfileDeriv lam ⟪e, y⟫ * eval (WithLp.ofLp y) p) x v =
      leadingProfileDeriv lam ⟪e, x⟫ *
        ((∑ i, eval (WithLp.ofLp x) (pderiv i p) * v i) -
          lam * ⟪e, x⟫ * ⟪e, v⟫ * eval (WithLp.ofLp x) p) := by
  rw [(hasFDerivAt_leadingProfileDeriv_mul lam e x p).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    MvPolynomial.fderiv_eval_euclidean_apply]
  ring

private theorem laplacian_directional (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) :
    Δ f x = ∑ i, fderiv ℝ
      (fun y => fderiv ℝ f y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single i 1) := by
  simpa only [EuclideanSpace.basisFun_apply] using
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ)
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x)

private theorem pderiv_axis (e : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    pderiv i (∑ j, C (e j) * X j) = C (e i) := by
  simp [pderiv_X, Pi.single_apply, apply_ite]

private theorem fderiv_profile_mul_coord (lam : ℝ) (e : EuclideanSpace ℝ (Fin d))
    (p : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (fun y => leadingProfileDeriv lam ⟪e, y⟫ * eval (WithLp.ofLp y) p) x
        (EuclideanSpace.single i 1) =
      leadingProfileDeriv lam ⟪e, x⟫ * eval (WithLp.ofLp x)
        (pderiv i p - C (lam * e i) * (∑ j, C (e j) * X j) * p) := by
  rw [fderiv_profile_mul]
  simp only [map_sub, map_mul, eval_C, eval_sum_C_mul_X]
  simp only [PiLp.single_apply, EuclideanSpace.inner_single_right,
    one_mul, RCLike.conj_to_real]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem second_profile_mul_coord (lam : ℝ) (e : EuclideanSpace ℝ (Fin d))
    (p : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    fderiv ℝ (fun y => fderiv ℝ
        (fun z => leadingProfileDeriv lam ⟪e, z⟫ * eval (WithLp.ofLp z) p) y
        (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1) =
      leadingProfileDeriv lam ⟪e, x⟫ *
        (eval (WithLp.ofLp x) (pderiv i (pderiv i p)) -
          2 * lam * ⟪e, x⟫ * e i * eval (WithLp.ofLp x) (pderiv i p) +
          (lam ^ 2 * ⟪e, x⟫ ^ 2 - lam) * (e i) ^ 2 * eval (WithLp.ofLp x) p) := by
  simp_rw [fderiv_profile_mul_coord]
  simp only [map_sub, pderiv_mul, pderiv_C, pderiv_axis, zero_mul, zero_add,
    map_add, map_mul, eval_C, eval_sum_C_mul_X, mul_zero]
  ring

private theorem sum_sq_axis (D : CorrectorData d) : ∑ i, (D.e i) ^ 2 = 1 := by
  rw [← EuclideanSpace.real_norm_sq_eq, D.norm_e, one_pow]

private theorem laplacian_profile_mul (D : CorrectorData d)
    (p : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun y => leadingProfileDeriv D.lam ⟪D.e, y⟫ * eval (WithLp.ofLp y) p) x =
      leadingProfileDeriv D.lam ⟪D.e, x⟫ *
        ((∑ i, eval (WithLp.ofLp x) (pderiv i (pderiv i p))) -
          2 * D.lam * ⟪D.e, x⟫ * (∑ i, D.e i * eval (WithLp.ofLp x) (pderiv i p)) +
          (D.lam ^ 2 * ⟪D.e, x⟫ ^ 2 - D.lam) * eval (WithLp.ofLp x) p) := by
  have hp : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) => eval (WithLp.ofLp y) p) :=
    MvPolynomial.contDiff_eval_euclidean_algebraMap (𝕜 := ℝ) (k := 2) p
  rw [laplacian_directional _ ((contDiff_profile D.lam D.e 2).mul hp)]
  simp_rw [second_profile_mul_coord]
  rw [← Finset.mul_sum]
  congr 1
  calc
    _ = (∑ i, eval (WithLp.ofLp x) (pderiv i (pderiv i p))) -
        (∑ i, (2 * D.lam * ⟪D.e, x⟫) *
          (D.e i * eval (WithLp.ofLp x) (pderiv i p))) +
        ∑ i, ((D.lam ^ 2 * ⟪D.e, x⟫ ^ 2 - D.lam) * eval (WithLp.ofLp x) p) *
          (D.e i) ^ 2 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, sum_sq_axis D]; ring

private theorem modelHessian_mulVec (D : CorrectorData d)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (modelHessian D *ᵥ WithLp.ofLp x) i =
      (D.S *ᵥ WithLp.ofLp x) i - 2 * D.lam * ⟪D.e, x⟫ * D.e i := by
  simp only [modelHessian, sub_mulVec, smul_mulVec, vecMulVec_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have he : WithLp.ofLp D.e ⬝ᵥ WithLp.ofLp x = ⟪D.e, x⟫ := by
    simp only [dotProduct, mul_comm, PiLp.inner_apply, RCLike.inner_apply, Real.ringHom_apply]
  simp only [he, op_smul_eq_smul, smul_eq_mul]
  ring

private theorem inner_axis_modelHessian (D : CorrectorData d)
    (hSe : D.S *ᵥ WithLp.ofLp D.e = D.lam • WithLp.ofLp D.e)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪D.e, WithLp.toLp 2 (modelHessian D *ᵥ WithLp.ofLp x)⟫ = -D.lam * ⟪D.e, x⟫ := by
  have hs : ∑ i, D.e i * (D.S *ᵥ WithLp.ofLp x) i = D.lam * ⟪D.e, x⟫ := by
    have h := D.posDef.isHermitian.star_dotProduct_mulVec_comm
      (WithLp.ofLp D.e) (WithLp.ofLp x)
    simp only [star_trivial, hSe, dotProduct, Pi.smul_apply, smul_eq_mul] at h
    rw [h]
    simp [PiLp.inner_apply, Finset.mul_sum, mul_left_comm]
  change (∑ i, (modelHessian D *ᵥ WithLp.ofLp x) i * D.e i) = _
  simp only [modelHessian_mulVec, sub_mul, Finset.sum_sub_distrib]
  simp_rw [mul_comm _ (D.e _)]
  rw [show (∑ i, D.e i * (D.S *ᵥ WithLp.ofLp x) i) = _ from hs]
  have ht : (∑ i, D.e i * (D.e i * (2 * D.lam * ⟪D.e, x⟫))) =
      (2 * D.lam * ⟪D.e, x⟫) * ∑ i, (D.e i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [ht, sum_sq_axis D]
  ring

/-- When the precision sends the saddle axis `e` to `λ e`, the quadratic generator applied to
`f(e · ξ) p(ξ)` gives `-f(e · ξ) (𝓐 p)(ξ)`, with `f = leadingProfileDeriv λ` and
`𝓐 = ouOperator λ S`. -/
theorem quadGenerator_leadingProfileDeriv_mul (D : CorrectorData d)
    (hSe : D.S *ᵥ WithLp.ofLp D.e = D.lam • WithLp.ofLp D.e)
    (p : MvPolynomial (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    quadGenerator (modelHessian D)
        (fun x => leadingProfileDeriv D.lam ⟪D.e, x⟫ * eval (WithLp.ofLp x) p) ξ =
      leadingProfileDeriv D.lam ⟪D.e, ξ⟫ *
        -eval (WithLp.ofLp ξ) (ouOperator D.lam D.S p) := by
  rw [quadGenerator, inner_gradient_right]
  simp only [conj_trivial]
  rw [laplacian_profile_mul, fderiv_profile_mul, inner_axis_modelHessian D hSe]
  have hd : (∑ i, eval (WithLp.ofLp ξ) (pderiv i p) *
      (WithLp.toLp 2 (modelHessian D *ᵥ WithLp.ofLp ξ)) i) =
      (∑ i, (D.S *ᵥ WithLp.ofLp ξ) i * eval (WithLp.ofLp ξ) (pderiv i p)) -
        2 * D.lam * ⟪D.e, ξ⟫ *
          (∑ i, D.e i * eval (WithLp.ofLp ξ) (pderiv i p)) := by
    simp only [modelHessian_mulVec]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hd]
  have hs : (∑ i, (D.S *ᵥ WithLp.ofLp ξ) i *
      eval (WithLp.ofLp ξ) (pderiv i p)) =
      ∑ i, ∑ j, D.S i j * ξ j * eval (WithLp.ofLp ξ) (pderiv i p) := by
    simp only [mulVec, dotProduct, Finset.sum_mul]
  rw [hs]
  simp only [ouOperator, map_sub, map_mul, eval_C, map_sum, eval_X]
  ring

end EyringKramer

end
