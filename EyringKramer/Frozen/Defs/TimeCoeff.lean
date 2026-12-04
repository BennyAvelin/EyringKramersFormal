/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib

/-!
# `EyringKramer.timeCoeff`

The recursive coefficients of the mean-time expansion obtained by dividing the mass expansion by
the capacity expansion.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The mean-time coefficients `c_0 = 1`, `c_n = a_n - ∑_{j=1}^n b_j c_{n-j}`. -/
def timeCoeff (a b : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => a (n + 1) - ∑ j : Fin (n + 1), b (j + 1) * timeCoeff a b (n - j)

end EyringKramer

end
