/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import EyringKramer.Frozen.Defs.CapCoeff

import EyringKramer.Provider.CapCoeffInverse
/-!
# `EyringKramer.capCoeff_inverse`

An explicit Gaussian quadratic-form formula for the inverse shifted Ornstein–Uhlenbeck operator
in an orthonormal eigenbasis of the precision matrix.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- **The inverse formula.** In an orthonormal eigenbasis `v` of the precision with eigenvalues
`ν_i`, write `ξ_i = v_i · ξ` and decompose `S = ∂_σ P_3` into Gaussian-orthogonal terms
`S = s_0 + ∑_i a_i (ξ_i² - ν_i⁻¹) + ∑_{i<j} a_{ij} ξ_i ξ_j`. Then
`E[S 𝓐⁻¹ S] = s_0²/λ + ∑_i 2a_i²/(ν_i²(λ + 2ν_i)) + ∑_{i<j} a_{ij}²/(ν_iν_j(λ + ν_i + ν_j))`,
with `𝓐⁻¹ S = -p_1`. -/
theorem capCoeff_inverse {d : ℕ} (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (hp : IsCorrectorSeq D p) (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (ν : Fin d → ℝ) (hv : ∀ i, D.S *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i))
    (s₀ : ℝ) (a : Fin d → ℝ) (b : Fin d → Fin d → ℝ)
    (hdecomp : ∑ i, C (D.e i) * pderiv i (D.P 3) =
      C s₀ + ∑ i, C (a i) * ((∑ k, C (v i k) * X k) ^ 2 - C (ν i)⁻¹) +
        ∑ i, ∑ j, if i < j then
          C (b i j) * (∑ k, C (v i k) * X k) * (∑ k, C (v j k) * X k) else 0) :
    gaussMean D.S D.posDef ((∑ i, C (D.e i) * pderiv i (D.P 3)) * -p 1) =
      s₀ ^ 2 / D.lam + ∑ i, 2 * a i ^ 2 / (ν i ^ 2 * (D.lam + 2 * ν i)) +
        ∑ i, ∑ j, if i < j then b i j ^ 2 / (ν i * ν j * (D.lam + ν i + ν j)) else 0 :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.capCoeff_inverse D p hp v ν hv s₀ a b hdecomp
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
