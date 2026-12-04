/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
import EyringKramer.Coefficients.SecondCoefficient

/-!
# The second capacity coefficient

Collecting terms of fourth order in the square-root noise parameter gives the second
capacity coefficient as a Gaussian mean.
-/

public noncomputable section

open MvPolynomial

namespace EyringKramer.Provider

/-- For a corrector sequence, the second capacity coefficient is the Gaussian mean of
the fourth-order weight and the contributions at the same noise order from the first two fields
`correctorField D p 1` and `correctorField D p 2`, collected by weight order. -/
theorem capCoeff_two {d : ℕ} (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : IsCorrectorSeq D p) :
    capCoeff D p hp 2 =
      gaussMean D.S D.posDef
        (weightPoly D.P 4 +
          2 * weightPoly D.P 3 * (∑ i, C (D.e i) * correctorField D p 1 i) +
          weightPoly D.P 2 * ((∑ i, correctorField D p 1 i ^ 2) +
            2 * ∑ i, C (D.e i) * correctorField D p 2 i) +
          2 * weightPoly D.P 1 * (∑ i, correctorField D p 1 i * correctorField D p 2 i) +
          ∑ i, correctorField D p 2 i ^ 2) := by
  exact capCoeff_two_eq_collected D p hp

end EyringKramer.Provider

end
