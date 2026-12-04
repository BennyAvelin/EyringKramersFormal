/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.SaddleAxis

/-!
# `EyringKramer.saddleZ`

The Gaussian integral of the saddle quadratic form over the hyperplane perpendicular to the
unstable direction.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- `Z_ε = ∫_{ℝ^{d-1}} e^{-G(y)/ε} dy`, `G(y) = yᵀ Q y / 2`: the transverse coordinates `y`
range over the hyperplane `e^⊥`, `Q` is `D²U(z)` restricted to it, and `dy` is its Lebesgue
measure `μHE[d-1]`. -/
def saddleZ {d : ℕ} (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  ∫ y in ((ℝ ∙ saddleAxis V)ᗮ : Set (EuclideanSpace ℝ (Fin d))),
    Real.exp (-(1 / 2 * (WithLp.ofLp y ⬝ᵥ
      hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp y)) / ε) ∂μHE[d - 1]

end EyringKramer

end
