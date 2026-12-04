/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Coefficients.InverseBasis

/-!
# The inverse formula for the first saddle correction

Decompose the directional derivative of the cubic saddle jet into Gaussian-orthogonal
eigenmodes to evaluate its inverse contribution to the first capacity coefficient.
-/

public noncomputable section

open Matrix MvPolynomial

namespace EyringKramer.Provider

/-- Given an orthonormal precision eigenbasis and a decomposition of `D.e · ∇(D.P 3)`
into constant, centered square and mixed modes, its Gaussian pairing with `-p 1` is the
sum of the squared mode coefficients weighted by squared Gaussian norms and inverse eigenvalues
of the corrector operator. -/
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
        ∑ i, ∑ j, if i < j then b i j ^ 2 / (ν i * ν j * (D.lam + ν i + ν j)) else 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ :=
    gaussMean_firstSource_inverse_eigenmodes D p hp v ν hv s₀ a b hdecomp
  exact h

end EyringKramer.Provider

end
