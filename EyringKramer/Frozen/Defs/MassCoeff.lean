/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.WeightPoly
public import EyringKramer.Frozen.Defs.GaussMean

/-!
# `EyringKramer.massCoeff`

Gaussian averages of even-index weight polynomials, giving the local mass expansion
coefficients.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The mass coefficient `a_n = E_{γ_a} w_{a,2n}`, with `γ_a` of positive-definite precision
`S = H_a` and `P = P_{a,·}`. -/
def massCoeff {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (P : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ) : ℝ :=
  gaussMean S hS (weightPoly P (2 * n))

end EyringKramer

end
