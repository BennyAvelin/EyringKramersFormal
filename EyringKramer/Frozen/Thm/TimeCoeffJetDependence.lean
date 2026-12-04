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
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.TimeCoeff

import EyringKramer.Provider.TimeCoeffJetDependence
/-!
# `EyringKramer.timeCoeff_jetDependence`

The mean-time coefficient of order `n` is determined by the Taylor jets at the first minimum and
saddle through order `2 * n + 2`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- `c_n` depends only on the derivatives of `U` at `m_a` and `z` through order `2n + 2`. -/
theorem timeCoeff_jetDependence {d : ℕ} (n : ℕ) (V V' : EKPotential d)
    (hjet : ∀ j ≤ 2 * n + 2,
      jet V.U V.isEKPotential.smooth V.z j = jet V'.U V'.isEKPotential.smooth V'.z j)
    (hjetA : ∀ j ≤ 2 * n + 2,
      jet V.U V.isEKPotential.smooth V.mA j = jet V'.U V'.isEKPotential.smooth V'.mA j) :
    ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
      (hS' : (0 < saddleLam V' ∧ ‖saddleAxis V'‖ = 1 ∧ (saddleAbsHessian V').PosDef))
      (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef)
      (hHa' : (hessianMatrix V'.U V'.isEKPotential.smooth V'.mA).PosDef),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p)
        p' (hp' : IsCorrectorSeq (saddleCorrectorData V' hS') p'),
        timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
            (jet V.U V.isEKPotential.smooth V.mA)) (capCoeff (saddleCorrectorData V hS) p hp) n =
          timeCoeff (massCoeff (hessianMatrix V'.U V'.isEKPotential.smooth V'.mA) hHa'
            (jet V'.U V'.isEKPotential.smooth V'.mA))
            (capCoeff (saddleCorrectorData V' hS') p' hp') n :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.timeCoeff_jetDependence n V V' hjet hjetA
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
