/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.HeightSaddleLam

/-!
# HeightSaddlePrecision

The reflected Hessian used as the Gaussian precision at a common-height saddle.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The Hessian with its unstable eigenvalue reflected, using the formula of
`EyringKramer.saddleAbsHessian`. -/
def HeightSaddle.precision {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) : Matrix (Fin d) (Fin d) ℝ :=
  hessianMatrix U.U U.smooth z.val +
    (2 * z.lam) • Matrix.vecMulVec (WithLp.ofLp z.axis) (WithLp.ofLp z.axis)

end EyringKramer.Multiwell

end
