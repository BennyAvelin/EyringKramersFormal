/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib

/-!
# `EyringKramer.weightPoly`

Polynomial coefficients of the formal exponential of the higher Taylor terms of a potential.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The weight polynomial `w_m = [t^m] exp(-∑_{ℓ=1}^m t^ℓ P_{ℓ+2})`. -/
def weightPoly {d : ℕ} (P : ℕ → MvPolynomial (Fin d) ℝ) (m : ℕ) : MvPolynomial (Fin d) ℝ :=
  PowerSeries.coeff m
    (PowerSeries.subst (-∑ l ∈ Finset.Icc 1 m, PowerSeries.monomial l (P (l + 2)))
      (PowerSeries.exp (MvPolynomial (Fin d) ℝ)))

end EyringKramer

end
