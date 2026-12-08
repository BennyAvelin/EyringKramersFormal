/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.HeightSaddleLam
/-!
# `EyringKramer.Multiwell.saddleLeading`

The leading saddle conductance with its exponential and ε scale removed.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The leading saddle conductance with its exponential and ε scale removed. -/
def saddleLeading {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) : ℝ :=
  (2 * Real.pi) ^ ((d : ℝ) / 2) * z.lam /
    (2 * Real.pi * Real.sqrt |(hessianMatrix U.U U.smooth z.val).det|)

end EyringKramer.Multiwell

end
