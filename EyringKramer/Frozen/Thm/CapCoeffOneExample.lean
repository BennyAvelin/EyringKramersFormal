/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import EyringKramer.Frozen.Defs.CapCoeff

import EyringKramer.Provider.CapCoeffOneExample
/-!
# `EyringKramer.capCoeff_one_example`

Explicit first correctors and a nonpositive first capacity correction for a cubic coupling in
two dimensions.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- **The first correction can change sign.** For `d = 2`, `λ = Q = 1`, `P_3 = βση²` and
`P_4 = 0` (`σ = ξ₀`, `η = ξ₁`): the corrector sequence exists, `p_1 = -(β/3)(η² + 2)`,
`E P_3²/2 = 3β²/2`, `E[S 𝓐⁻¹ S] = 5β²/3` and `b_1 = -β²/6`. -/
theorem capCoeff_one_example (D : CorrectorData 2) (β : ℝ) (hlam : D.lam = 1)
    (he : D.e = EuclideanSpace.single 0 1) (hS : D.S = 1) (hP3 : D.P 3 = C β * X 0 * X 1 ^ 2)
    (hP4 : D.P 4 = 0) :
    (∃ p, IsCorrectorSeq D p) ∧
      ∀ p (hp : IsCorrectorSeq D p),
        p 1 = -(C (β / 3) * (X 1 ^ 2 + 2)) ∧
        gaussMean D.S D.posDef (C (1 / 2) * D.P 3 ^ 2) = 3 / 2 * β ^ 2 ∧
        gaussMean D.S D.posDef (pderiv 0 (D.P 3) * -p 1) = 5 / 3 * β ^ 2 ∧
        capCoeff D p hp 1 = -β ^ 2 / 6 :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.capCoeff_one_example D β hlam he hS hP3 hP4
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
