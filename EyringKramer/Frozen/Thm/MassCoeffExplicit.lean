/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import EyringKramer.Frozen.Defs.MassCoeff

import EyringKramer.Provider.MassCoeffExplicit
/-!
# `EyringKramer.massCoeff_explicit`

Explicit Gaussian formulas for the first two local mass coefficients.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The first two mass coefficients: `a_1 = E_{γ_a}[P_{a,3}²/2 - P_{a,4}]` and
`a_2 = E_{γ_a} w_{a,4}`. -/
theorem massCoeff_explicit {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (P : ℕ → MvPolynomial (Fin d) ℝ) :
    massCoeff S hS P 1 = gaussMean S hS (C (1 / 2) * P 3 ^ 2 - P 4) ∧
      massCoeff S hS P 2 = gaussMean S hS (weightPoly P 4) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.massCoeff_explicit S hS P
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
