/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Integration lemmas for the Poisson problem

Fatou's lemma and dominated convergence support cutoff and exhaustion limits.
Gaussian integrability bounds the total Gibbs mass.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace EyringKramer.Poisson

/-- The integral of the pointwise lower limit of a sequence of almost-everywhere measurable
nonnegative functions is at most the lower limit of their integrals. -/
theorem fatou_lintegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : ℕ → X → ℝ≥0∞) (hf : ∀ n, AEMeasurable (f n) μ) :
    (∫⁻ x, liminf (fun n => f n x) atTop ∂μ) ≤
      liminf (fun n => ∫⁻ x, f n x ∂μ) atTop := by
  exact MeasureTheory.lintegral_liminf_le' hf

/-- If a sequence of almost-everywhere strongly measurable functions converges almost
everywhere and its norms are bounded almost everywhere by a common integrable function,
then the limit is integrable and the integrals converge to its integral. -/
theorem dominated_integral_limit {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : ℕ → X → ℝ) (g b : X → ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hb : Integrable b μ)
    (hdom : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ b x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Integrable g μ ∧
      Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  exact ⟨⟨aestronglyMeasurable_of_tendsto_ae _ hf hlim,
    hasFiniteIntegral_of_dominated_convergence hb.hasFiniteIntegral hdom hlim⟩,
    tendsto_integral_of_dominated_convergence b hf hb hdom hlim⟩

/-- The isotropic Gaussian `x ↦ exp(-α ‖x‖²)` is integrable on Euclidean space for `α > 0`. -/
theorem isotropic_gaussian_integrable {d : ℕ} (α : ℝ) (hα : 0 < α) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-α * ‖x‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (α : ℂ)) (by simpa only [Complex.ofReal_re] using hα) 0
    (0 : EuclideanSpace ℝ (Fin d))
  simpa only [zero_mul, add_zero, RCLike.re_eq_complex_re, ← Complex.ofReal_neg,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.exp_ofReal_re] using h.re

end EyringKramer.Poisson

end
