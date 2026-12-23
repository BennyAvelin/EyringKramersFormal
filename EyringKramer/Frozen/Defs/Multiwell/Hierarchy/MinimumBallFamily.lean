/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.Minima
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsSeparatingSaddle

/-! # Minimum balls at separating heights -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- Positive-radius, pairwise disjoint closed balls with a uniformly positive Hessian on each.
At each separating saddle height, balls centered strictly below or above lie on that
same strict side. A ball centered at the height meets the closed sublevel only at its center. -/
structure MinimumBallFamily {d : ℕ} (U : MorsePotential d) where
  radius : ↥(minima U) → ℝ
  radius_pos : ∀ m, 0 < radius m
  disjoint : Pairwise fun m n : ↥(minima U) =>
    Disjoint (Metric.closedBall m.val (radius m)) (Metric.closedBall n.val (radius n))
  convex : ∀ m : ↥(minima U), ∃ c > (0 : ℝ),
    ∀ x ∈ Metric.closedBall m.val (radius m), ∀ v : Fin d → ℝ,
      c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrix U.U U.smooth x *ᵥ v)
  below : ∀ z, IsSeparatingSaddle U z → ∀ m : ↥(minima U), U.U m.val < U.U z →
    Metric.closedBall m.val (radius m) ⊆ {x | U.U x < U.U z}
  above : ∀ z, IsSeparatingSaddle U z → ∀ m : ↥(minima U), U.U z < U.U m.val →
    Metric.closedBall m.val (radius m) ⊆ {x | U.U z < U.U x}
  at_height : ∀ z, IsSeparatingSaddle U z → ∀ m : ↥(minima U), U.U m.val = U.U z →
    Metric.closedBall m.val (radius m) ∩ {x | U.U x ≤ U.U z} = {m.val}

end EyringKramer.Multiwell.Hierarchy

end
