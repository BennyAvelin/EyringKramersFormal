/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.MorsePotential

/-!
# IsMinimumBallTarget

The closed target carrier for the multiwell exterior Poisson problem.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The target is a finite nonempty union of pairwise disjoint positive-radius closed
balls centered at local minima. -/
def IsMinimumBallTarget {d : ℕ} (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (M : Finset (EuclideanSpace ℝ (Fin d))) (r : ↥M → ℝ), M.Nonempty ∧
    (∀ m : ↥M, IsLocalMin U.U m.val ∧ 0 < r m) ∧
    (Pairwise fun m n : ↥M => Disjoint (Metric.closedBall m.val (r m))
      (Metric.closedBall n.val (r n))) ∧ B = ⋃ m : ↥M, Metric.closedBall m.val (r m)

end EyringKramer.Multiwell

end
