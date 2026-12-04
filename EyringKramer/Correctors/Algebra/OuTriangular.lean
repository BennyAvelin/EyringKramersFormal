/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.OuOperator

/-!
# Triangularity of the shifted Ornstein–Uhlenbeck operator

In an orthonormal eigenbasis `b`, the coordinate monomial of exponent `α` is the product
of `(b_i · ξ) ^ α_i`. The shifted Ornstein–Uhlenbeck operator maps it to the same monomial
times `λ + ∑ i, ν i * α i` plus terms of strictly lower total degree, where `ν i` is the
precision eigenvalue of `b_i`.
-/

@[expose] public noncomputable section

open Matrix MvPolynomial

namespace EyringKramer

variable {d : ℕ}

/-- The eigen-coordinate monomial `ζ^α = ∏_i (b_i · ξ)^{α_i}` of an orthonormal basis `b`. -/
def basisMonomial (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (α : Fin d →₀ ℕ) : MvPolynomial (Fin d) ℝ :=
  ∏ i, (∑ j, C (b i j) * X j) ^ α i

/-- Triangularity of the shifted operator in the monomial basis associated to `b`.
For every exponent `α`, the diagonal on `ζ^α` is `λ + ∑_i ν_i α_i` and the remaining
terms have strictly lower total degree. -/
def IsOuTriangular (lam : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ) : Prop :=
  ∀ α : Fin d →₀ ℕ, ∃ c : (Fin d →₀ ℕ) →₀ ℝ,
    (∀ β ∈ c.support, ∑ i, β i < ∑ i, α i) ∧
      ouOperator lam S (basisMonomial b α) =
        C (lam + ∑ i, ν i * α i) * basisMonomial b α +
          c.sum fun β a => C a * basisMonomial b β

end EyringKramer

end
