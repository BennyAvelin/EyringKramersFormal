/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.HeightSaddlePrecision
/-!
# `EyringKramer.Multiwell.SaddleFrame`

The positivity and normalization facts needed to form the canonical corrector data.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The positivity and normalization facts needed to form the canonical corrector data. -/
structure SaddleFrame {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) : Prop where
  lam_pos : 0 < z.lam
  norm_axis : ‖z.axis‖ = 1
  posDef : z.precision.PosDef

end EyringKramer.Multiwell

end
