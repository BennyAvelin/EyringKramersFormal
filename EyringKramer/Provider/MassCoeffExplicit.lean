/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.MassCoeff
import EyringKramer.Frozen.Thm.WeightPolyExplicit

/-!
# The first two mass coefficients

The second and fourth weight polynomials give the first two mass coefficients by
Gaussian averaging.
-/

public section

open MvPolynomial

namespace EyringKramer.Provider

/-- For positive-definite precision `S`, the first two mass coefficients are the Gaussian
means of `P₃² / 2 - P₄` and `weightPoly P 4`, respectively. -/
theorem massCoeff_explicit {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (P : ℕ → MvPolynomial (Fin d) ℝ) :
    massCoeff S hS P 1 = gaussMean S hS (C (1 / 2) * P 3 ^ 2 - P 4) ∧
      massCoeff S hS P 2 = gaussMean S hS (weightPoly P 4) := by
  constructor
  · change gaussMean S hS (weightPoly P 2) = _
    rw [(EyringKramer.weightPoly_explicit P).2.2.1]
  · rfl

end EyringKramer.Provider

end
