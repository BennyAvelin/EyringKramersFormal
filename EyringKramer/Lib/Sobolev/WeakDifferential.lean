/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Sobolev.Chart
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-! # Comparison of weak differential conventions

These lemmas relate the integration-by-parts predicate `IsWeakGradient` and the unbundled
predicate `HasWeakDifferentialOn` to Tau Ceti's weak derivatives.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace Distributions

namespace EyringKramer

/-- A global Euclidean weak gradient `g` of `u` gives the Tau Ceti weak differential
`x ↦ innerSL ℝ (g x)` of `u` on every open set. -/
theorem IsWeakGradient.hasWeakFDerivOn {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : IsWeakGradient u g) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    TauCeti.HasWeakFDerivOn volume Ω u (fun x => innerSL ℝ (g x)) := by
  refine TauCeti.hasWeakFDerivOn_of_forall_integral_fderiv_smul hu.1
    (locallyIntegrableOn_univ.mp
      ((innerSL ℝ).locallyIntegrableOn_comp (hu.2.1.locallyIntegrableOn univ))) ?_ Ω
  intro φ hφ hφc v
  simpa only [Function.comp_apply, smul_eq_mul, innerSL_apply_apply, mul_comm] using
    hu.2.2 φ hφ hφc v

/-- On an open subset of a finite-dimensional real normed space, the unbundled weak
differential predicate is equivalent to Tau Ceti's weak differential predicate. -/
theorem hasWeakDifferentialOn_iff_hasWeakFDerivOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [_borelSpace : BorelSpace E] {u : E → ℝ} {G : E → E →L[ℝ] ℝ}
    {Ω : Set E} (hΩ : IsOpen Ω) :
    HasWeakDifferentialOn u G Ω ↔ TauCeti.HasWeakFDerivOn volume ⟨Ω, hΩ⟩ u G := by
  have transport (φ : E → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ω) (v : E) :
      (∀ x, lineDeriv ℝ φ x v = fderiv ℝ φ x v) ∧
      (∫ x in Ω, lineDeriv ℝ φ x v * u x) = (∫ x, lineDeriv ℝ φ x v * u x) ∧
      (∫ x in Ω, φ x * G x v) = ∫ x, φ x * G x v := by
    let ψ : 𝓓(⟨Ω, hΩ⟩, ℝ) := ⟨φ, hφ, hφc, hφs⟩
    refine ⟨fun x => (hφ.differentiable (by simp only [ne_eq, WithTop.coe_eq_zero,
      ENat.top_ne_zero, not_false_eq_true]) x).lineDeriv_eq_fderiv, ?_, ?_⟩
    · exact TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) (w := u) ψ v
    · exact TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) (w := fun x => G x v) ψ
  constructor
  · rintro ⟨hu, hG, h⟩
    apply TauCeti.hasWeakFDerivOn_iff.2
    intro v
    apply (TauCeti.hasWeakLineDerivOn_iff hu
      ((ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp hG)).2
    intro φ hφ hφc hφs
    obtain ⟨hd, hl, hr⟩ := transport φ hφ hφc hφs v
    simp only [hd] at hl
    simp only [smul_eq_mul, Function.comp_apply, ContinuousLinearMap.apply_apply, hd]
    rw [← hl, ← hr]
    simpa only [mul_comm] using h φ hφ hφc hφs v
  · intro h
    refine ⟨h.locallyIntegrableOn, h.locallyIntegrableOn_deriv, ?_⟩
    intro φ hφ hφc hφs v
    let ψ : 𝓓(⟨Ω, hΩ⟩, ℝ) := ⟨φ, hφ, hφc, hφs⟩
    obtain ⟨hd, hl, hr⟩ := transport φ hφ hφc hφs v
    have hi := (h.hasWeakLineDerivOn v).integral_lineDeriv_smul_eq_neg_integral_smul ψ
    change (∫ x, lineDeriv ℝ φ x v * u x) = -(∫ x, φ x * G x v) at hi
    simp only [hd] at hl hi
    rw [← hl, ← hr] at hi
    simpa only [mul_comm] using hi

end EyringKramer

end
