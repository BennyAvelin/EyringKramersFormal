/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.HeightSaddlePrecision
/-!
# `EyringKramer.Multiwell.saddleQuadratics`

The unstable and transverse quadratics on physical coordinates centered at the saddle.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The unstable and transverse quadratics on physical coordinates centered at the saddle. -/
def saddleQuadratics {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) (x : EuclideanSpace ℝ (Fin d)) : ℝ × ℝ :=
  let s : ℝ := ⟪x - z.val, z.axis⟫
  let y := WithLp.ofLp (x - z.val - s • z.axis)
  (z.lam * s ^ 2 / 2, dotProduct y (z.precision *ᵥ y) / 2)

end EyringKramer.Multiwell

end
