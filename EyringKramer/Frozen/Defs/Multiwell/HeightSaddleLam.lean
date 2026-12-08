/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.HeightSaddleAxis

/-!
# HeightSaddleLam

The magnitude of the negative eigenvalue at a common-height saddle.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The negative of the Hessian quadratic form on the canonical unit axis,
using the formula of `EyringKramer.saddleLam`. -/
def HeightSaddle.lam {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} (z : HeightSaddle L) : ℝ :=
  -(WithLp.ofLp z.axis ⬝ᵥ hessianMatrix U.U U.smooth z.val *ᵥ WithLp.ofLp z.axis)

end EyringKramer.Multiwell

end
