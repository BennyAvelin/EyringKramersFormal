/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Integration by parts for compactly supported currents

Apply scalar integration by parts to each compactly supported coordinate of the cutoff current,
then sum in an orthonormal basis.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace EyringKramer.CorrectorAnalysis

private theorem compact_scalar_integration_by_parts {d : ℕ}
    (f g : EuclideanSpace ℝ (Fin d) → ℝ) (e : EuclideanSpace ℝ (Fin d))
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport f) :
    (∫ x, f x * fderiv ℝ g x e) = -(∫ x, fderiv ℝ f x e * g x) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.mul
      hg.continuous).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ e).mul_right
  · exact (hf.continuous.mul ((hg.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right
  · exact fun x _ ↦ hf.differentiable one_ne_zero x
  · exact fun x _ ↦ hg.differentiable one_ne_zero x

/-- For continuously differentiable `J`, `χ` and `v` with `χ` compactly supported, the integral of
`χ ⟪J, ∇v⟫` equals minus the integral of `v` times `χ div J + ⟪J, ∇χ⟫`. -/
theorem compact_current_integration_by_parts {d : ℕ}
    (J : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (χ v : EuclideanSpace ℝ (Fin d) → ℝ)
    (hJ : ContDiff ℝ 1 J) (hχ : ContDiff ℝ 1 χ) (hv : ContDiff ℝ 1 v)
    (hc : HasCompactSupport χ) :
    (∫ x, χ x * ⟪J x, gradient v x⟫) =
      -(∫ x, v x * (χ x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ J x).toLinearMap + ⟪J x, gradient χ x⟫)) := by
  classical
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let f : Fin d → EuclideanSpace ℝ (Fin d) → ℝ := fun i x ↦ χ x * J x i
  have hf (i : Fin d) : ContDiff ℝ 1 (f i) := by
    change ContDiff ℝ 1 (χ * ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ J))
    exact hχ.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hJ)
  have hfc (i : Fin d) : HasCompactSupport (f i) := hc.mul_right
  have hleft (i : Fin d) : Integrable (fun x ↦ f i x * fderiv ℝ v x (b i)) :=
    ((hf i).continuous.mul ((hv.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport (hfc i).mul_right
  have hright (i : Fin d) :
      Integrable (fun x ↦ fderiv ℝ (f i) x (b i) * v x) :=
    (((hf i).continuous_fderiv one_ne_zero).clm_apply continuous_const |>.mul
      hv.continuous).integrable_of_hasCompactSupport ((hfc i).fderiv_apply ℝ (b i)).mul_right
  have hsum (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (y : EuclideanSpace ℝ (Fin d)) :
      ∑ i, y i * L (b i) = L y := by
    have h := congrArg L (b.sum_repr y)
    simpa only [map_sum, map_smul, smul_eq_mul, b,
      EuclideanSpace.basisFun_repr] using h
  have htrace (x : EuclideanSpace ℝ (Fin d)) :
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (fderiv ℝ J x).toLinearMap =
        ∑ i, (fderiv ℝ J x (b i)) i := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, b, EuclideanSpace.basisFun_repr,
      OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe]
  have hdf (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (f i) x (b i) =
        χ x * (fderiv ℝ J x (b i)) i + J x i * fderiv ℝ χ x (b i) := by
    have hi := (EuclideanSpace.proj i).hasFDerivAt.comp x
      (hJ.differentiable one_ne_zero x).hasFDerivAt
    have hp := (hχ.differentiable one_ne_zero x).hasFDerivAt.mul hi
    change fderiv ℝ (χ * ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ J)) x (b i) = _
    rw [hp.fderiv]
    rfl
  calc
    (∫ x, χ x * ⟪J x, gradient v x⟫) =
        ∫ x, ∑ i, f i x * fderiv ℝ v x (b i) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ by
        simp only [inner_gradient_right, RCLike.conj_to_real, f, mul_assoc,
          ← Finset.mul_sum, hsum]
    _ = ∑ i, ∫ x, f i x * fderiv ℝ v x (b i) := by
      exact integral_finsetSum _ (fun i _ ↦ hleft i)
    _ = ∑ i, -(∫ x, fderiv ℝ (f i) x (b i) * v x) := by
      apply Finset.sum_congr rfl
      intro i _
      exact compact_scalar_integration_by_parts (f i) v (b i) (hf i) hv (hfc i)
    _ = -(∫ x, ∑ i, fderiv ℝ (f i) x (b i) * v x) := by
      rw [Finset.sum_neg_distrib, integral_finsetSum _ (fun i _ ↦ hright i)]
    _ = -(∫ x, v x * (χ x * LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ J x).toLinearMap + ⟪J x, gradient χ x⟫)) := by
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x ↦ by
        simp only [hdf, inner_gradient_right, RCLike.conj_to_real, htrace,
          ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
        ring

end EyringKramer.CorrectorAnalysis
