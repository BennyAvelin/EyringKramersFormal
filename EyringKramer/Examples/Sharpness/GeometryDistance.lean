/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.GeometryCoordinates
import EyringKramer.Geometry.TubeAxisCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! # Projection of joining paths onto the exact longitudinal profile

The longitudinal profile `W` bounds the coupled potential below. For a piecewise
`C¹` path whose longitudinal endpoints bracket `[-j, j]`, the integral of
`exp(W(s)/ε)` over that interval is a lower bound on its weighted length.
-/

public noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace EyringKramer.Sharpness

/-- Nonnegative transverse confinement dominates the longitudinal profile globally. -/
theorem model_profile_le_potential (M : Model) (x : EuclideanSpace ℝ (Fin 2)) :
    M.profile.W (x 0) ≤ M.V.U x := by
  rw [M.potential_eq, potential]
  exact (le_add_of_nonneg_right
    (div_nonneg (mul_nonneg M.b_pos.le (sq_nonneg _)) zero_le_two)).trans
      (le_add_of_nonneg_right (mul_nonneg
        (mul_nonneg M.c_pos.le (M.coupling.nonneg _)) (sq_nonneg _)))

/-- Every joining path pays the profile integral over every interval it crosses. -/
theorem profile_integral_le_path_length (M : Model) (ε : Ioc (0 : ℝ) 1)
    {j : ℝ} (hj : 0 < j) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsPiecewiseC1 γ) (hleft : γ 0 0 ≤ -j) (hright : j ≤ γ 1 0) :
    ENNReal.ofReal (∫ s in (-j)..j, Real.exp (M.profile.W s / ε)) ≤
      pathWeightedLength M.V ε γ 0 1 := by
  have hAC : AbsolutelyContinuousOnInterval γ 0 1 := by
    obtain ⟨n, τ, hzero, hone, hmono, hpieces⟩ := hγ
    rw [← hzero, ← hone]
    apply AbsolutelyContinuousOnInterval.of_subdivision
    intro i
    apply ContDiffOn.absolutelyContinuousOnInterval
    simpa only [uIcc_of_le (hmono i.castSucc_lt_succ).le] using hpieces i
  let w : ℝ → ℝ := fun s => Real.exp (M.profile.W s / ε)
  have hw : Continuous w := (M.profile.spec.smooth.continuous.div_const _).rexp
  let A : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, w u
  have hA (s : ℝ) : HasDerivAt A (w s) s :=
    (hw.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hAderiv : deriv A = w := funext fun s => (hA s).deriv
  have hAC1 : ContDiff ℝ 1 A :=
    contDiff_one_iff_deriv.mpr ⟨fun s => (hA s).differentiableAt, hAderiv.symm ▸ hw⟩
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let φ := A ∘ L
  have hφ : ContDiff ℝ 1 φ := hAC1.comp L.contDiff
  have hderiv (x v : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ φ x v = w (x 0) * v 0 := by
    rw [((hA (L x)).hasFDerivAt.comp x L.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, L, mul_comm]
    rfl
  have hV : ∀ᵐ t, t ∈ uIoc (0 : ℝ) 1 → HasDerivAt γ (deriv γ t) t := by
    filter_upwards [hAC.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht ht'
    exact (ht (uIoc_subset_uIcc ht')).hasDerivAt
  have hFTC := hAC.integral_fderiv_apply_eq_sub hV hφ
  have hiφ : IntervalIntegrable (fun t => fderiv ℝ φ (γ t) (deriv γ t)) volume 0 1 := by
    have hcomp := hAC.comp_of_contDiffAt (φ := φ) fun _ _ => hφ.contDiffAt
    apply hcomp.intervalIntegrable_of_ae_hasDerivAt
    filter_upwards [hV] with t ht ht'
    exact (hφ.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t (ht ht')
  have hab : γ 0 0 ≤ γ 1 0 := hleft.trans ((neg_lt_self hj).le.trans hright)
  have hcross : (∫ s in (-j)..j, w s) ≤ |φ (γ 1) - φ (γ 0)| := by
    have heq : φ (γ 1) - φ (γ 0) = ∫ s in (γ 0 0)..(γ 1 0), w s := by
      exact (intervalIntegral.integral_interval_sub_left
        (hw.intervalIntegrable 0 (γ 1 0)) (hw.intervalIntegrable 0 (γ 0 0)))
    rw [heq, abs_of_nonneg
      (intervalIntegral.integral_nonneg hab fun _ _ => (Real.exp_pos _).le)]
    exact intervalIntegral.integral_mono_interval hleft (neg_lt_self hj).le hright
      (ae_of_all _ fun _ => (Real.exp_pos _).le) (hw.intervalIntegrable _ _)
  let W : ℝ → ℝ := fun t => Real.exp (M.V.U (γ t) / ε)
  let g : ℝ → ℝ := fun t => W t * ‖deriv γ t‖
  have hW : ContinuousOn W (Icc 0 1) := by
    rw [← uIcc_of_le zero_le_one]
    exact ((M.V.isEKPotential.smooth.continuous.comp_continuousOn hAC.continuousOn
      ).div_const _).rexp
  have hg : IntegrableOn g (Icc 0 1) := by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      hAC.intervalIntegrable_deriv_of_finiteDimensional.norm
    simpa only [g, mul_comm] using hi.mul_continuousOn hW isCompact_Icc
  have hgi := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hg
  rw [pathWeightedLength_eq_ofReal_intervalIntegral M.V ε γ zero_le_one hgi]
  apply ENNReal.ofReal_le_ofReal
  refine hcross.trans ?_
  rw [← hFTC]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans ?_
  apply intervalIntegral.integral_mono_on zero_le_one
    (by simpa only [Real.norm_eq_abs] using hiφ.norm) hgi
  intro t _
  rw [hderiv, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (model_profile_le_potential M _) ε.property.1.le))
    (PiLp.norm_apply_le (deriv γ t) 0) (abs_nonneg _) (Real.exp_pos _).le

end EyringKramer.Sharpness

end
