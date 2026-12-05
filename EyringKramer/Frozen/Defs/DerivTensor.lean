/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib

/-!
# `EyringKramer.derivTensor`

Derivative tensors of a smooth function in the standard basis of `ℝ^d`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The `n`-th derivative tensor of `U` at `x` in the standard basis:
`derivTensor U hU x n i = D^nU(x)[e_{i 0}, …, e_{i (n-1)}]`. -/
noncomputable def derivTensor {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (_hU : ContDiff ℝ (⊤ : ℕ∞) U) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) (i : Fin n → Fin d) : ℝ :=
  iteratedFDeriv ℝ n U x (fun k => EuclideanSpace.single (i k) 1)

end EyringKramer

end
