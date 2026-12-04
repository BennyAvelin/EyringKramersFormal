/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib

/-!
# `EyringKramer.gaussMean`

Polynomial expectation under a centered multivariate Gaussian specified by its positive-definite
precision matrix.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The expectation of a polynomial under the centered Gaussian with positive-definite precision
matrix `S` (covariance `S⁻¹`): `E_{γ_z}` with `S = diag(λ, Q)`, `E_{γ_a}` with `S = H_a`. -/
def gaussMean {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (_hS : S.PosDef)
    (q : MvPolynomial (Fin d) ℝ) : ℝ :=
  ∫ ξ, eval (WithLp.ofLp ξ) q ∂ProbabilityTheory.multivariateGaussian 0 S⁻¹

end EyringKramer

end
