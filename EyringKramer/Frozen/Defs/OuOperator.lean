/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib

/-!
# `EyringKramer.ouOperator`

The shifted Ornstein–Uhlenbeck operator `λ - Δ + (S ξ) · ∇` on multivariate polynomials.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- `𝓐 p = λ p - 𝓛 p` with `𝓛 = Δ_ξ - (S ξ) · ∇_ξ`, on polynomials in the standard coordinates.
With `S = diag(λ, Q)` in the saddle coordinates this is
`𝓛 = ∂_σσ - λσ∂_σ + Δ_η - Qη · ∇_η`. -/
def ouOperator {d : ℕ} (lam : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (p : MvPolynomial (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ :=
  C lam * p -
    (∑ i, pderiv i (pderiv i p) - ∑ i, ∑ j, C (S i j) * X j * pderiv i p)

end EyringKramer

end
