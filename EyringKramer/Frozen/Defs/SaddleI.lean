/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.SaddleLam

/-!
# `EyringKramer.saddleI`

The one-dimensional Gaussian integral associated with the unstable saddle eigenvalue.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- `I_ε = ∫_ℝ e^{-g(s)/ε} ds` with `g(s) = λ s² / 2`. -/
def saddleI {d : ℕ} (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  ∫ s : ℝ, Real.exp (-(saddleLam V / 2 * s ^ 2) / ε)

end EyringKramer

end
