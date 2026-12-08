/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrame
public import EyringKramer.Frozen.Defs.CorrectorData
public import EyringKramer.Frozen.Defs.Jet

/-!
# SaddleFrameData

The polynomial corrector data at a common-height saddle.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- Assemble the canonical saddle data and Taylor jets into the generic corrector carrier,
using the construction of `EyringKramer.saddleCorrectorData`. -/
def SaddleFrame.data {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z) : CorrectorData d where
  lam := z.lam
  e := z.axis
  S := z.precision
  P := jet U.U U.smooth z.val
  lam_pos := F.lam_pos
  norm_e := F.norm_axis
  posDef := F.posDef

end EyringKramer.Multiwell

end
