/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.SaddleAxis

/-!
# `EyringKramer.saddleLam`

The magnitude of the negative saddle eigenvalue, computed from the canonical unstable unit
vector.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- `λ = -eᵀ H_z e` for the canonical unstable unit vector `e`, so that `-λ` is the negative
eigenvalue of `H_z` (`saddleAxis_spec`). -/
def saddleLam {d : ℕ} (V : EKPotential d) : ℝ :=
  -(WithLp.ofLp (saddleAxis V) ⬝ᵥ
      hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp (saddleAxis V))

end EyringKramer

end
