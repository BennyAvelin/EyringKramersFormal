/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.IsC1Hypersurface
import TauCeti.Analysis.Calculus.TangentCone.LevelSet

/-! # Intrinsic tangent space and tangential Jacobian

For a regular embedded hypersurface, the span of its tangent cone is its tangent space.
The span is defined for any subset and is independent of the choice of normal orientation.
The tangential Jacobian is the norm determinant of the derivative restricted to that span.
-/

@[expose] public noncomputable section

open Filter Set Module
open scoped Topology

namespace EyringKramer

/-- The linear span of the tangent cone of a subset at a point. -/
def tangentSpan {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) :=
  Submodule.span ℝ (tangentConeAt ℝ S x)

/-- The norm determinant of the derivative of `f` restricted to `tangentSpan S x`. -/
def tangentialJacobian {d k : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((fderiv ℝ f x).comp (tangentSpan S x).subtypeL).toLinearMap.normDet

/-- If a `C¹` function vanishes at `x`, has nonzero derivative there, and its zero set
agrees locally with `S`, then `tangentSpan S x` is the kernel of that derivative. -/
theorem tangentSpan_eq_ker_of_local_definingFunction
    {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hD : fderiv ℝ φ x ≠ 0) (hx : φ x = 0)
    (hS : ∀ᶠ y in 𝓝 x, y ∈ S ↔ φ y = 0) :
    tangentSpan S x = (fderiv ℝ φ x).ker := by
  have hD' : (fderiv ℝ φ x).toLinearMap ≠ 0 := by
    intro h
    apply hD
    ext v
    exact LinearMap.congr_fun h v
  have hrange : (fderiv ℝ φ x).range = ⊤ :=
    Module.Dual.range_eq_top_of_ne_zero hD'
  have hcone : tangentConeAt ℝ S x = tangentConeAt ℝ (φ ⁻¹' {φ x}) x := by
    apply tangentConeAt_congr
    apply nhdsWithin_eq_iff_eventuallyEqSet.mpr
    filter_upwards [hS] with y hy
    simpa only [mem_preimage, mem_singleton_iff, hx] using hy
  change Submodule.span ℝ (tangentConeAt ℝ S x) = (fderiv ℝ φ x).ker
  rw [hcone]
  exact HasStrictFDerivAt.span_tangentConeAt_preimage_singleton
    (hφ.hasStrictFDerivAt one_ne_zero) hrange
    (fderiv ℝ φ x).ker_closedComplemented_of_finiteDimensional_range

/-- At every point of a regular `C¹` hypersurface in dimension `d`, the intrinsic
tangent span has dimension `d - 1`. -/
theorem IsC1Hypersurface.finrank_tangentSpan
    {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsC1Hypersurface S)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) :
    finrank ℝ (tangentSpan S x) = d - 1 := by
  obtain ⟨W, hW, φ, hφ, hD, hlevel⟩ := hS.2 x hx
  have hxW : x ∈ W := mem_of_mem_nhds hW
  have hD' : (fderiv ℝ φ x).toLinearMap ≠ 0 := by
    intro h
    apply hD x hxW
    ext v
    exact LinearMap.congr_fun h v
  have hker := tangentSpan_eq_ker_of_local_definingFunction hφ (hD x hxW)
    ((hlevel x hxW).mp hx) (Filter.Eventually.mono hW hlevel)
  have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hD'
  rw [← hker, finrank_euclideanSpace_fin] at hdim
  omega

end EyringKramer

end
