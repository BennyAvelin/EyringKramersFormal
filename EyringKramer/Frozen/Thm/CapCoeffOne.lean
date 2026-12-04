/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Frozen.Defs.CapCoeff

import EyringKramer.Provider.CapCoeffOne
/-!
# `EyringKramer.capCoeff_one`

The first capacity correction is the difference of a Gaussian Taylor-weight average and a
quadratic form involving the first corrector.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- **The first capacity correction:** `b_1 = E_{γ_z}[P_3²/2 - P_4] - E_{γ_z}[S 𝓐⁻¹ S]`,
`S = ∂_σ P_3`, where `𝓐⁻¹ S = -p_1`. -/
theorem capCoeff_one {d : ℕ} (V : EKPotential d) :
    ∃ hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
        capCoeff (saddleCorrectorData V hS) p hp 1 =
          gaussMean (saddleAbsHessian V) hS.2.2
              (C (1 / 2) * jet V.U V.isEKPotential.smooth V.z 3 ^ 2 -
                jet V.U V.isEKPotential.smooth V.z 4) -
            gaussMean (saddleAbsHessian V) hS.2.2
              ((∑ i, C (saddleAxis V i) * pderiv i (jet V.U V.isEKPotential.smooth V.z 3)) *
                -p 1) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.capCoeff_one V
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
