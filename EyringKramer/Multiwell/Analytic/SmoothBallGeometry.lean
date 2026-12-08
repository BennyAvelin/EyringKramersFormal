/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Analytic.DirichletData
import TauCeti.Analysis.Calculus.Gradient

/-! # Smooth defining functions for Euclidean balls -/

public noncomputable section

open Metric Set
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Analytic

variable {d : ℕ}

-- Adapted from the ball chart in Analytic/TraceDensity.lean.
/-- A positive-radius Euclidean ball has a bounded smooth-open certificate. -/
theorem isSmoothBoundedOpen_ball (c : (EuclideanSpace ℝ (Fin d))) {R : ℝ} (hR : 0 < R) :
    IsSmoothBoundedOpen (ball c R) := by
  refine ⟨isOpen_ball, isBounded_ball, fun x hx => ?_⟩
  have hxc : x ≠ c := by
    intro h
    subst x
    have hc : c ∈ interior (ball c R) := by
      rw [isOpen_ball.interior_eq]
      exact mem_ball_self hR
    exact hx.2 hc
  refine ⟨{c}ᶜ, isOpen_compl_singleton, hxc,
    (fun y => ‖y - c‖ ^ 2 - R ^ 2),
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const, ?_, ?_⟩
  · intro y hy
    have he : gradient (fun z : (EuclideanSpace ℝ (Fin d)) => ‖z - c‖ ^ 2 - R ^ 2) y = (2 : ℝ) • (y
      - c) := by
      simpa only [sub_eq_add_neg, TauCeti.gradient_add_const] using
        TauCeti.gradient_norm_sq_sub c y
    rw [he]
    exact smul_ne_zero two_ne_zero (sub_ne_zero.mpr hy)
  · intro y _
    rw [mem_ball, dist_eq_norm, sub_neg, sq_lt_sq₀ (norm_nonneg _) hR.le]

end EyringKramer.Multiwell.Analytic

end
