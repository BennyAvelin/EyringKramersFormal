/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Frozen.Defs.CapCoeff
/-!
# `EyringKramer.Multiwell.saddleCorrection`

The Gaussian quadratic form in the first saddle correction, with A⁻¹ (∂ₑ P₃) = −p₁.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The Gaussian quadratic form in the first saddle correction, with A⁻¹ (∂ₑ P₃) = −p₁. -/
def saddleCorrection {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (F : SaddleFrame z) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (_hp : IsCorrectorSeq F.data p) : ℝ :=
  gaussMean F.data.S F.data.posDef
    ((∑ i, C (F.data.e i) * pderiv i (F.data.P 3)) * (-p 1))

end EyringKramer.Multiwell

end
