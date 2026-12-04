/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.CorrectorData

/-!
# `EyringKramer.correctorField`

Vector polynomials constructed from a corrector sequence and its distinguished direction.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The vector polynomials `r_0 = e` and `r_k = ∇p_k - λ σ p_k e` (`k ≥ 1`), `σ = e · ξ`. -/
def correctorField {d : ℕ} (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ) (k : ℕ) :
    Fin d → MvPolynomial (Fin d) ℝ :=
  if k = 0 then fun i => C (D.e i)
  else fun i => pderiv i (p k) - C D.lam * (∑ j, C (D.e j) * X j) * p k * C (D.e i)

end EyringKramer

end
