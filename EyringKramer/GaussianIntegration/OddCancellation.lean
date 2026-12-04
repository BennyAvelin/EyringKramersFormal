/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.GaussianIntegration.Defs

/-!
# Odd cancellation on Gaussian domains

Negation preserves the domain and additive Haar measure and reverses the sign of a
homogeneous cubic. Its Gaussian integral therefore vanishes, also with an even cutoff.
-/

public section

open MeasureTheory

namespace EyringKramer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integral_odd_on_gaussianDomain (μ : Measure E) [μ.IsAddHaarMeasure]
    {D : Set E} (hD : IsGaussianDomain D) (f : E → ℝ)
    (hf : ∀ x, f (-x) = -f x) : ∫ x in D, f x ∂μ = 0 := by
  have hDneg : Neg.neg ⁻¹' D = D := by
    ext x
    constructor
    · intro hx
      simpa only [neg_neg] using hD.neg_mem (-x) hx
    · exact hD.neg_mem x
  have hchange := (Measure.measurePreserving_neg μ).setIntegral_preimage_emb
    measurableEmbedding_neg f D
  rw [hDneg] at hchange
  simp_rw [hf] at hchange
  rw [integral_neg] at hchange
  linarith only [hchange]

set_option linter.unusedVariables false in
/-- A homogeneous cubic times a Gaussian has zero integral on a symmetric domain;
an even cutoff preserves the cancellation. -/
theorem integral_cubic_mul_gaussian_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : QuadraticForm ℝ E) (hF : F.PosDef) (P : E [×3]→L[ℝ] ℝ)
    (D : Set E) (hD : IsGaussianDomain D) (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    (∫ x in D, P (fun _ ↦ x) * Real.exp (-F x / ε) ∂μ = 0) ∧
      ∀ χ : E → ℝ, Measurable χ → (∃ M : ℝ, ∀ x, |χ x| ≤ M) →
        (∀ x, χ (-x) = χ x) →
          ∫ x in D, χ x * P (fun _ ↦ x) * Real.exp (-F x / ε) ∂μ = 0 := by
  have hP (x : E) : P (fun _ ↦ -x) = -P (fun _ ↦ x) := by
    have h := P.map_smul_univ (fun _ ↦ (-1 : ℝ)) (fun _ ↦ x)
    norm_num at h
    exact h
  constructor
  · apply integral_odd_on_gaussianDomain μ hD
    intro x
    rw [hP, F.map_neg, neg_mul]
  · intro χ _ _ hχ
    apply integral_odd_on_gaussianDomain μ hD
    intro x
    rw [hχ, hP, F.map_neg, mul_neg, neg_mul]

end EyringKramer
