/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.IsMinimumBallTarget
/-!
# `EyringKramer.Multiwell.IsNetworkMeanHittingTime`

The analytic time is the least nonnegative classical solution of the exterior Poisson
problem with zero data on the closed target.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The analytic time is the least nonnegative classical solution of the exterior Poisson
problem with zero data on the closed target. -/
def IsNetworkMeanHittingTime {d : ℕ} (U : MorsePotential d)
    {B : Set (EuclideanSpace ℝ (Fin d))} (_hB : IsMinimumBallTarget U B) (ε : Ioc (0 : ℝ) 1)
    (T : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  let solution := fun (f : EuclideanSpace ℝ (Fin d) → ℝ) =>
    Continuous f ∧ (∀ x ∈ B, f x = 0) ∧ ContDiffOn ℝ 2 f Bᶜ ∧
      (∀ x ∈ Bᶜ, (ε : ℝ) * Δ f x - ⟪gradient U.U x, gradient f x⟫ = -1) ∧
      ∀ x, 0 ≤ f x
  solution T ∧ ∀ f, solution f → ∀ x, T x ≤ f x

end EyringKramer.Multiwell

end
