/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Monotone convergence for nonnegative integrals

An increasing sequence of measurable extended nonnegative functions has integral of its
pointwise supremum equal to the supremum of its integrals.
-/

public section

open MeasureTheory
open scoped ENNReal

/-- The nonnegative integral commutes with the pointwise supremum of an increasing sequence
of measurable extended nonnegative functions. -/
theorem EyringKramer.lintegral_monotone_limit {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : ℕ → X → ℝ≥0∞) (hf : ∀ n, Measurable (f n))
    (hmono : Monotone f) : (∫⁻ x, ⨆ n, f n x ∂μ) = ⨆ n, ∫⁻ x, f n x ∂μ := by
  exact MeasureTheory.lintegral_iSup hf hmono

end
