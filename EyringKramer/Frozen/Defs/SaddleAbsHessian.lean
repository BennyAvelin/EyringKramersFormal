/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.SaddleLam

/-!
# `EyringKramer.saddleAbsHessian`

The saddle Hessian with its unstable eigenvalue reflected to a positive value, used as a
Gaussian precision matrix.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- `|D²U(z)| = D²U(z) + 2λ e eᵀ`, which is `diag(λ, Q)` in the saddle coordinates: the
positive-definite precision matrix of the centered saddle Gaussian. -/
def saddleAbsHessian {d : ℕ} (V : EKPotential d) : Matrix (Fin d) (Fin d) ℝ :=
  hessianMatrix V.U V.isEKPotential.smooth V.z +
    (2 * saddleLam V) • vecMulVec (WithLp.ofLp (saddleAxis V)) (WithLp.ofLp (saddleAxis V))

end EyringKramer

end
