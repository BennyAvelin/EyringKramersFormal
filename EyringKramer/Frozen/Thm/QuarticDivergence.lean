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
public import EyringKramer.Frozen.Defs.QuarticPotential

import EyringKramer.Provider.QuarticDivergence
/-!
# `EyringKramer.quartic_divergence`

Explicit mean-time coefficients for the quartic double well and divergence of their power series
at every nonzero real argument.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- **The quartic prefactor series diverges.** For the quartic double well the normalized
mean-time coefficients are `c_n = ∑_{k=0}^n j_k j_{n-k}` with `j_n = (4n)! / (16^n (2n)! n!)`,
and `∑ c_n x^n` diverges for every real `x ≠ 0` (zero radius of convergence). -/
theorem quartic_divergence (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) :
    ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
      (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
        (∀ n, timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
            (jet V.U V.isEKPotential.smooth V.mA)) (capCoeff (saddleCorrectorData V hS) p hp) n =
          ∑ k ∈ Finset.range (n + 1),
            ((4 * k).factorial / (16 ^ k * (2 * k).factorial * k.factorial) : ℝ) *
              ((4 * (n - k)).factorial /
                (16 ^ (n - k) * (2 * (n - k)).factorial * (n - k).factorial) : ℝ)) ∧
        ∀ x : ℝ, x ≠ 0 → ¬ Summable fun n =>
          timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
            (jet V.U V.isEKPotential.smooth V.mA)) (capCoeff (saddleCorrectorData V hS) p hp) n *
            x ^ n :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.quartic_divergence V hU hA
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
