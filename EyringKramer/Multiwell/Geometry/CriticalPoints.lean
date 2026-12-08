/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import TauCeti.Analysis.Calculus.Gradient

/-! # Isolation of nondegenerate critical points

The inverse function theorem applied to the gradient gives the isolation statement used in
Milnor's *Morse Theory*, Corollary 2.3.
-/

public section

open Filter Topology

namespace EyringKramer.Multiwell.Geometry

/-- A critical point with bijective gradient derivative is isolated among critical points. -/
theorem nondegenerate_critical_isolated {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContDiff ℝ 2 f) (x : EuclideanSpace ℝ (Fin d)) (hx : fderiv ℝ f x = 0)
    (hH : Function.Bijective (fderiv ℝ (gradient f) x)) :
    ∃ W ∈ 𝓝 x, ∀ y ∈ W, fderiv ℝ f y = 0 → y = x := by
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ (gradient f) x)
    (LinearMap.ker_eq_bot.mpr hH.1) (LinearMap.range_eq_top.mpr hH.2)
  have hg : ContDiff ℝ 1 (gradient f) := hf.gradient_right (by norm_num)
  have hs : HasStrictFDerivAt (gradient f)
      (e : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) x := by
    simpa only [e, ContinuousLinearEquiv.coe_ofBijective] using
      (hg.hasStrictFDerivAt one_ne_zero (x := x))
  refine ⟨{y | hs.localInverse (gradient f) e x (gradient f y) = y},
    hs.eventually_left_inverse, ?_⟩
  intro y hy hy0
  calc
    y = hs.localInverse (gradient f) e x (gradient f y) := hy.symm
    _ = hs.localInverse (gradient f) e x (gradient f x) := by
      rw [TauCeti.gradient_eq_zero_iff.mpr hy0, TauCeti.gradient_eq_zero_iff.mpr hx]
    _ = x := hs.localInverse_apply_image

end EyringKramer.Multiwell.Geometry

end
