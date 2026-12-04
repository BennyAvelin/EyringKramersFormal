/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.Jacobian

/-! # Change of variables under a diffeomorphism

The nonnegative and real integral formulas follow from Mathlib's Jacobian formulas.
The change of variables weights the pulled-back integrand by the absolute Jacobian determinant.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace EyringKramer

/-- Change of variables on a measurable subset of an open Euclidean chart. The chart is `C¹`,
injective and has invertible derivative. Both measurable nonnegative integrands and
integrable real integrands transform with the absolute Jacobian determinant. -/
theorem diffeomorphism_change_of_variables {d : ℕ}
    (W K : Set (EuclideanSpace ℝ (Fin d))) (_hW : IsOpen W) (hK : MeasurableSet K)
    (hKW : K ⊆ W)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (_hΨ : ContDiffOn ℝ 1 Ψ W) (hinj : InjOn Ψ W)
    (hderiv : ∀ x ∈ W, ∃ L : EuclideanSpace ℝ (Fin d) ≃L[ℝ]
        EuclideanSpace ℝ (Fin d),
      HasFDerivAt Ψ (L : EuclideanSpace ℝ (Fin d) →L[ℝ]
        EuclideanSpace ℝ (Fin d)) x) :
    (∀ g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, Measurable g →
      (∫⁻ x in Ψ '' K, g x) =
        ∫⁻ x in K, ENNReal.ofReal |(fderiv ℝ Ψ x).det| * g (Ψ x)) ∧
    (∀ g : EuclideanSpace ℝ (Fin d) → ℝ, IntegrableOn g (Ψ '' K) →
      (∫ x in Ψ '' K, g x) = ∫ x in K, |(fderiv ℝ Ψ x).det| * g (Ψ x)) := by
  have hdiff : ∀ x ∈ K, HasFDerivWithinAt Ψ (fderiv ℝ Ψ x) K x := by
    intro x hx
    obtain ⟨L, hL⟩ := hderiv x (hKW hx)
    exact hL.differentiableAt.hasFDerivAt.hasFDerivWithinAt
  constructor
  · intro g _
    exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hK hdiff (hinj.mono hKW) g
  · intro g _
    simpa only [smul_eq_mul] using
      integral_image_eq_integral_abs_det_fderiv_smul volume hK hdiff (hinj.mono hKW) g

end EyringKramer
