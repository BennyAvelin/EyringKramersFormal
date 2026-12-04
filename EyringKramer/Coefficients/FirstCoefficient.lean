/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
import EyringKramer.Coefficients.EnergyIdentities
import EyringKramer.Frozen.Thm.WeightPolyExplicit

/-!
# The first capacity coefficient

For a precision matrix whose axis eigenvalue is `D.lam`, express `capCoeff D p hp 1`
as the second Gaussian weight mean minus the energy saved by the first corrector.
-/

public noncomputable section

open Matrix MvPolynomial

namespace EyringKramer

/-- The first capacity coefficient is the Gaussian mean of the second weight minus the energy
saved by the first corrector. -/
theorem capCoeff_one_eq_of_precision_axis {d : ℕ} (D : CorrectorData d)
    (hSe : D.S *ᵥ WithLp.ofLp D.e = D.lam • WithLp.ofLp D.e)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq D p) :
    capCoeff D p hp 1 = gaussMean D.S D.posDef (C (1 / 2) * D.P 3 ^ 2 - D.P 4) -
      gaussMean D.S D.posDef ((∑ i, C (D.e i) * pderiv i (D.P 3)) * -p 1) := by
  have hFieldZero : correctorField D p 0 = fun i => C (D.e i) := rfl
  have hFieldOne := correctorField_eq_correctorFieldOf D p (k := 1) Nat.one_ne_zero
  have hWeights := weightPoly_explicit D.P
  obtain ⟨hEnergy, hSquare, -, hZero⟩ :=
    gaussMean_trialEnergy_completed_square D hSe p hp (p 1)
  calc
    capCoeff D p hp 1 = gaussMean D.S D.posDef (weightPoly D.P 2 +
        2 * weightPoly D.P 1 * (∑ i, C (D.e i) * correctorFieldOf D (p 1) i) +
        ∑ i, correctorFieldOf D (p 1) i ^ 2) := by
      unfold capCoeff
      congr 1
      norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      simp only [hFieldZero, hFieldOne, D.sum_axis_mul_self, hWeights.1, mul_one, one_mul, pow_two]
      rw [show (∑ i, correctorFieldOf D (p 1) i * C (D.e i)) =
        ∑ i, C (D.e i) * correctorFieldOf D (p 1) i from
          Finset.sum_congr rfl fun i _ => mul_comm _ _]
      ring
    _ = _ := by
      rw [hEnergy, hSquare, hZero.mpr rfl, add_zero, hWeights.2.2.1]

end EyringKramer

end
