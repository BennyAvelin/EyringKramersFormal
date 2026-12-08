/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
/-!
# `EyringKramer.Multiwell.networkTimeCoeff`

The triangular recurrence for the vector of time coefficients. In the main theorems the Green
matrix is that of the leading conductances.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The triangular recurrence for the vector of time coefficients. In the main theorems the Green
matrix is that of the leading conductances. -/
def networkTimeCoeff {ι : Type} [Fintype ι] (G : Matrix ι ι ℝ)
    (C : ℕ → Matrix ι ι ℝ) (M : ℕ → ι → ℝ) (n : ℕ) : ι → ℝ :=
  G *ᵥ (M n - ∑ j : Fin n, C (j.val + 1) *ᵥ networkTimeCoeff G C M (n - (j.val + 1)))
termination_by n
decreasing_by exact Nat.sub_lt (Nat.zero_lt_of_lt j.isLt) (Nat.succ_pos _)

end EyringKramer.Multiwell

end
