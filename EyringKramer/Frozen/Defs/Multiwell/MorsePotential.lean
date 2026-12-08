/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.HessianMatrix
/-!
# `EyringKramer.Multiwell.MorsePotential`

A smooth Morse potential with the quadratic lower bound and exterior confinement.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- A smooth Morse potential with the quadratic lower bound and exterior confinement. -/
structure MorsePotential (d : ℕ) where
  U : EuclideanSpace ℝ (Fin d) → ℝ
  dim_pos : 0 < d
  smooth : ContDiff ℝ (⊤ : ℕ∞) U
  quadratic_lower : ∃ a > (0 : ℝ), ∃ b : ℝ, ∀ x, a * ‖x‖ ^ 2 - b ≤ U x
  confinement : ∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧
    ∀ x ∉ K, 1 ≤ ‖gradient U x‖ ^ 2 / 4 - Δ U x / 2
  morse : ∀ x, fderiv ℝ U x = 0 → (hessianMatrix U smooth x).det ≠ 0

end EyringKramer.Multiwell

end
