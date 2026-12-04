/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.CorrectorField

/-!
# The corrected gradient field of a polynomial

For generic corrector data, `correctorFieldOf D q` is the vector polynomial
`r(q) = ∇q - λσq e`, with `σ = e · ξ`. At each positive index the corrector
field agrees with this construction applied to the corrector polynomial `p_k`.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace EyringKramer

variable {d : ℕ}

/-- The constant polynomial squared norm of the unit corrector axis is one. -/
theorem CorrectorData.sum_axis_mul_self (D : CorrectorData d) :
    (∑ i, C (D.e i) * C (D.e i) : MvPolynomial (Fin d) ℝ) = 1 := by
  calc
    _ = C (∑ i, (D.e i) ^ 2) := by simp only [map_sum, pow_two, map_mul]
    _ = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, D.norm_e, one_pow, map_one]

/-- The vector polynomial `r(q) = ∇q - λ σ q e` of a polynomial `q`, `σ = e · ξ`. -/
def correctorFieldOf (D : CorrectorData d) (q : MvPolynomial (Fin d) ℝ) :
    Fin d → MvPolynomial (Fin d) ℝ :=
  fun i => pderiv i q - C D.lam * (∑ j, C (D.e j) * X j) * q * C (D.e i)

/-- For `k ≥ 1` the corrected field `r_k` is `r(p_k)`. -/
theorem correctorField_eq_correctorFieldOf (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) {k : ℕ} (hk : k ≠ 0) :
    correctorField D p k = correctorFieldOf D (p k) := by
  unfold correctorField correctorFieldOf
  simp only [hk, ↓reduceIte]

end EyringKramer

end
