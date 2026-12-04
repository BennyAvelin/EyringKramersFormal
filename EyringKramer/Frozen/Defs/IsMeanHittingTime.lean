/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.IsNonnegPoissonSolution

/-!
# `EyringKramer.IsMeanHittingTime`

The analytic mean hitting time is the least nonnegative classical solution of the exterior
Poisson problem with zero terminal data.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- `T` is the analytic mean hitting time: the least nonnegative classical solution of
`-L_ε T = 1` outside `B` with zero data on `B`. Existence and uniqueness are given by
`meanHittingTime_existsUnique`. -/
def IsMeanHittingTime {d : ℕ} {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1)
    (T : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  IsNonnegPoissonSolution Tm ε T ∧ ∀ S, IsNonnegPoissonSolution Tm ε S → ∀ x, T x ≤ S x

end EyringKramer

end
