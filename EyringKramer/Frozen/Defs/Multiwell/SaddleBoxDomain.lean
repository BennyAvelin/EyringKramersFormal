/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.SaddleBox
/-!
# `EyringKramer.Multiwell.SaddleBox.domain`

The open product box of the unstable interval and the transverse ellipsoid.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The open product box of the unstable interval and the transverse ellipsoid. -/
def SaddleBox.domain {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (saddleQuadratics z x).1 < 4 * N.r ∧ (saddleQuadratics z x).2 < N.r}

end EyringKramer.Multiwell

end
