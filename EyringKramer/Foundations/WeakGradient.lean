/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.IsWeakGradient

/-!
# Linearity and almost-everywhere invariance of weak gradients

The weak gradient relation supplies local Sobolev regularity in the admissible class for
capacity. It is linear in the function and gradient and is invariant under changes on
Lebesgue-null sets.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

section TestFunctions

variable {φ : EuclideanSpace ℝ (Fin d) → ℝ}

private theorem continuous_fderiv_apply (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (w : EuclideanSpace ℝ (Fin d)) : Continuous fun x => fderiv ℝ φ x w :=
  (hφ.continuous_fderiv fun h => ENat.top_ne_zero (WithTop.coe_injective h)).clm_apply
    continuous_const

private theorem hasCompactSupport_fderiv_apply (hφc : HasCompactSupport φ)
    (w : EuclideanSpace ℝ (Fin d)) : HasCompactSupport fun x => fderiv ℝ φ x w :=
  (hφc.fderiv (𝕜 := ℝ)).mono fun x hx h0 => hx (by simp only [h0, zero_apply])

private theorem integrable_mul_fderiv {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : LocallyIntegrable u) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (w : EuclideanSpace ℝ (Fin d)) : Integrable fun x => u x * fderiv ℝ φ x w := by
  simpa only [smul_eq_mul] using hu.integrable_smul_right_of_hasCompactSupport
    (continuous_fderiv_apply hφ w) (hasCompactSupport_fderiv_apply hφc w)

private theorem integrable_inner_mul {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hg : LocallyIntegrable g) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ)
    (w : EuclideanSpace ℝ (Fin d)) : Integrable fun x => ⟪g x, w⟫ * φ x := by
  have h := (hg.integrable_smul_left_of_hasCompactSupport hφ.continuous hφc).const_inner
    (𝕜 := ℝ) w
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [inner_smul_right, real_inner_comm, mul_comm]

end TestFunctions

/-- The zero function has zero weak gradient. -/
theorem isWeakGradient_zero :
    IsWeakGradient (0 : EuclideanSpace ℝ (Fin d) → ℝ)
      (0 : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
  refine ⟨locallyIntegrable_zero, locallyIntegrable_zero, fun φ _ _ w => ?_⟩
  simp only [Pi.zero_apply, zero_mul, integral_zero, inner_zero_left, neg_zero]

/-- The sum of two functions has the sum of their weak gradients. -/
theorem IsWeakGradient.add {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {g h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : IsWeakGradient u g) (hv : IsWeakGradient v h) :
    IsWeakGradient (u + v) (g + h) := by
  refine ⟨hu.1.add hv.1, hu.2.1.add hv.2.1, fun φ hφ hφc w => ?_⟩
  have e1 : ∫ x, (u + v) x * fderiv ℝ φ x w =
      (∫ x, u x * fderiv ℝ φ x w) + ∫ x, v x * fderiv ℝ φ x w := by
    simp only [Pi.add_apply, add_mul]
    exact integral_add (integrable_mul_fderiv hu.1 hφ hφc w)
      (integrable_mul_fderiv hv.1 hφ hφc w)
  have e2 : ∫ x, ⟪(g + h) x, w⟫ * φ x =
      (∫ x, ⟪g x, w⟫ * φ x) + ∫ x, ⟪h x, w⟫ * φ x := by
    simp only [Pi.add_apply, inner_add_left, add_mul]
    exact integral_add (integrable_inner_mul hu.2.1 hφ hφc w)
      (integrable_inner_mul hv.2.1 hφ hφc w)
  rw [e1, e2, hu.2.2 φ hφ hφc w, hv.2.2 φ hφ hφc w]
  ring

/-- A constant multiple of a function has the same multiple of its weak gradient. -/
theorem IsWeakGradient.const_smul {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : IsWeakGradient u g) (c : ℝ) : IsWeakGradient (c • u) (c • g) := by
  refine ⟨hu.1.smul c, hu.2.1.smul c, fun φ hφ hφc w => ?_⟩
  have e1 : ∫ x, (c • u) x * fderiv ℝ φ x w = c * ∫ x, u x * fderiv ℝ φ x w := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    exact integral_const_mul c _
  have e2 : ∫ x, ⟪(c • g) x, w⟫ * φ x = c * ∫ x, ⟪g x, w⟫ * φ x := by
    simp only [Pi.smul_apply, real_inner_smul_left, mul_assoc]
    exact integral_const_mul c _
  rw [e1, e2, hu.2.2 φ hφ hφc w]
  ring

/-- The weak gradient of the negative is the negative weak gradient. -/
theorem IsWeakGradient.neg {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : IsWeakGradient u g) : IsWeakGradient (-u) (-g) := by
  simpa only [neg_smul, one_smul] using hu.const_smul (-1)

/-- The difference of two functions has the difference of their weak gradients. -/
theorem IsWeakGradient.sub {u v : EuclideanSpace ℝ (Fin d) → ℝ}
    {g h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : IsWeakGradient u g) (hv : IsWeakGradient v h) :
    IsWeakGradient (u - v) (g - h) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- The weak gradient relation depends only on the Lebesgue classes of `u` and `g`. -/
theorem IsWeakGradient.congr_ae {u u' : EuclideanSpace ℝ (Fin d) → ℝ}
    {g g' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : IsWeakGradient u g) (huu : u =ᵐ[volume] u') (hgg : g =ᵐ[volume] g') :
    IsWeakGradient u' g' := by
  refine ⟨hu.1.congr huu, hu.2.1.congr hgg, fun φ hφ hφc w => ?_⟩
  have e1 : ∫ x, u' x * fderiv ℝ φ x w = ∫ x, u x * fderiv ℝ φ x w :=
    integral_congr_ae (huu.mono fun x hx => by simp only [hx])
  have e2 : ∫ x, ⟪g' x, w⟫ * φ x = ∫ x, ⟪g x, w⟫ * φ x :=
    integral_congr_ae (hgg.mono fun x hx => by simp only [hx])
  rw [e1, e2]
  exact hu.2.2 φ hφ hφc w

/-- Replacing the function and gradient by almost-everywhere equal representatives preserves and
reflects the weak gradient relation. -/
theorem isWeakGradient_congr_ae {u u' : EuclideanSpace ℝ (Fin d) → ℝ}
    {g g' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (huu : u =ᵐ[volume] u') (hgg : g =ᵐ[volume] g') :
    IsWeakGradient u g ↔ IsWeakGradient u' g' :=
  ⟨fun h => h.congr_ae huu hgg, fun h => h.congr_ae huu.symm hgg.symm⟩

end EyringKramer

end
