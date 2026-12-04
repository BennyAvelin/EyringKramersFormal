/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.EKPotential
public import EyringKramer.Frozen.Defs.HessianMatrix

/-!
# `EyringKramer.saddleProj`

The spectral projection of the saddle Hessian onto its negative eigenspace.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The spectral projection of `H_z = D²U(z)` onto its negative eigenspace, `1_{(-∞,0)}(H_z)`,
by the continuous functional calculus. For an `EKPotential` it is `e eᵀ` for a unit eigenvector
`e` of the negative eigenvalue (`saddleAxis_spec`). -/
def saddleProj {d : ℕ} (V : EKPotential d) : Matrix (Fin d) (Fin d) ℝ :=
  cfc (fun x : ℝ => if x < 0 then (1 : ℝ) else 0) (hessianMatrix V.U V.isEKPotential.smooth V.z)

end EyringKramer

end
