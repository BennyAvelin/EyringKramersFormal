/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
import EyringKramer.Coefficients.SaddleFirstCoefficient

/-!
# The first capacity coefficient

The first saddle corrector gives the energy correction to the Gaussian weight mean.
-/

public noncomputable section

open MvPolynomial

namespace EyringKramer.Provider

/-- For any saddle corrector sequence `p`, the first capacity coefficient is the saddle
Gaussian mean of `P₃² / 2 - P₄` minus the mean of `(e · ∇P₃) * (-p 1)`, where `P₃` and
`P₄` are the cubic and quartic saddle jets. -/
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
  saddleCapCoeff_one V

end EyringKramer.Provider

end
