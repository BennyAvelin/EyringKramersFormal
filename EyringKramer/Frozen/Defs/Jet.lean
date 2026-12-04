/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib

/-!
# `EyringKramer.jet`

Homogeneous Taylor polynomials formed from iterated Fréchet derivatives in standard coordinates.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The homogeneous Taylor polynomial `P_j(ξ) = D^jU(x)[ξ, …, ξ] / j!` of a smooth `U` at `x`, as
a polynomial in the standard coordinates `ξ₀, …, ξ_{d-1}`. -/
def jet {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) (_hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (x : EuclideanSpace ℝ (Fin d)) (j : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ f : Fin j → Fin d,
    C (iteratedFDeriv ℝ j U x (fun k => EuclideanSpace.single (f k) 1) / j.factorial) *
      ∏ k, X (f k)

end EyringKramer

end
