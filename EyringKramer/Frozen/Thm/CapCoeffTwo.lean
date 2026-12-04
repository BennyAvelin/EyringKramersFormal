/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import EyringKramer.Frozen.Defs.CapCoeff

import EyringKramer.Provider.CapCoeffTwo
/-!
# `EyringKramer.capCoeff_two`

The second capacity coefficient expressed through the first two corrector fields and the first
four weight polynomials.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- **The coefficient of `ε²`:**
`b_2 = E_{γ_z}[w_4 + 2w_3 (r_1)_σ + w_2(|r_1|² + 2(r_2)_σ) + 2w_1 r_1·r_2 + |r_2|²]`, where
`(r)_σ = e · r`. -/
theorem capCoeff_two {d : ℕ} (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : IsCorrectorSeq D p) :
    capCoeff D p hp 2 =
      gaussMean D.S D.posDef
        (weightPoly D.P 4 +
          2 * weightPoly D.P 3 * (∑ i, C (D.e i) * correctorField D p 1 i) +
          weightPoly D.P 2 * ((∑ i, correctorField D p 1 i ^ 2) +
            2 * ∑ i, C (D.e i) * correctorField D p 2 i) +
          2 * weightPoly D.P 1 * (∑ i, correctorField D p 1 i * correctorField D p 2 i) +
          ∑ i, correctorField D p 2 i ^ 2) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.capCoeff_two D p hp
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
