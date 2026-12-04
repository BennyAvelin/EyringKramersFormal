/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Integral and positive semidefinite bilinear Cauchy–Schwarz inequalities

The integral inequality bounds the integral of the absolute inner product by the product of
the `L²` norms. The bilinear inequality uses the energy associated with a positive
semidefinite form.
-/

public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace EyringKramer

/-- The inner product of two `L²` functions with values in a real inner product space is
integrable, and its `L¹` norm is bounded by the product of their `L²` norms. A positive
semidefinite real bilinear form `a` satisfies `|a u v| ^ 2 ≤ a u u * a v v`. -/
theorem integral_and_form_cauchy_schwarz :
    (∀ {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (μ : Measure X) (f g : X → E), MemLp f 2 μ → MemLp g 2 μ →
      Integrable (fun x => ⟪f x, g x⟫) μ ∧
        (∫ x, |⟪f x, g x⟫| ∂μ) ≤
          Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ)) ∧
    (∀ {E : Type*} [AddCommGroup E] [Module ℝ E] (a : LinearMap.BilinForm ℝ E),
      a.IsPosSemidef → ∀ u v : E, |a u v| ^ 2 ≤ a u u * a v v) := by
  constructor
  · intro X E _ _ _ μ f g hf hg
    have hprod : Integrable (fun x => ‖f x‖ * ‖g x‖) μ :=
      memLp_one_iff_integrable.mp (hf.norm.mul hg.norm)
    have hinner : Integrable (fun x => ⟪f x, g x⟫) μ :=
      hprod.mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => norm_inner_le_norm (f x) (g x))
    refine ⟨hinner, ?_⟩
    calc
      (∫ x, |⟪f x, g x⟫| ∂μ) ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ :=
        integral_mono hinner.abs hprod fun x => abs_real_inner_le_norm (f x) (g x)
      _ ≤ Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) * Real.sqrt (∫ x, ‖g x‖ ^ 2 ∂μ) := by
        simpa only [Real.rpow_two, ← Real.sqrt_eq_rpow] using
          integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
            (by simpa only [ENNReal.ofReal_ofNat] using hf)
            (by simpa only [ENNReal.ofReal_ofNat] using hg)
  · intro E _ _ a ha u v
    simpa only [sq_abs] using
      a.apply_sq_le_of_symm ha.isNonneg.nonneg
        (LinearMap.BilinForm.isSymm_iff.mp ha.isSymm) u v

end EyringKramer
