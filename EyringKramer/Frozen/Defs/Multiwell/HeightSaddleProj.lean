/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.HeightSaddle

/-!
# HeightSaddleProj

The negative spectral projection at a saddle of the common height.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The spectral projection of the saddle Hessian onto its negative eigenspace,
using the functional calculus in `EyringKramer.saddleProj`. -/
def HeightSaddle.proj {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) : Matrix (Fin d) (Fin d) ℝ :=
  cfc (fun x : ℝ => if x < 0 then (1 : ℝ) else 0) (hessianMatrix U.U U.smooth z.val)

end EyringKramer.Multiwell

end
