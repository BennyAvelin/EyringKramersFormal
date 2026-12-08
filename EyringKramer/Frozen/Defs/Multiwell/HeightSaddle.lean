/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.CommonHeight
/-!
# `EyringKramer.Multiwell.HeightSaddle`

The saddles at the specified height, indexed by their actual locations.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The saddles at the specified height, indexed by their actual locations. -/
def HeightSaddle {d : ℕ} {U : MorsePotential d} (L : CommonHeight U) :=
  {z : EuclideanSpace ℝ (Fin d) // fderiv ℝ U.U z = 0 ∧ U.U z = L.H}

end EyringKramer.Multiwell

end
