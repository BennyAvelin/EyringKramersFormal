/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
import EyringKramer.Coefficients.CorrectedField
import EyringKramer.Coefficients.WeightPolynomials
import EyringKramer.Frozen.Thm.CorrectorSeqExistsUnique

/-!
# The second capacity coefficient

The second saddle corrector and the order-four coefficient of the weight times the squared
field of the first two correctors.
-/

public noncomputable section

open MvPolynomial

namespace EyringKramer

/-- The shifted OU operator applied to the second saddle corrector is determined by
the cubic and quartic jets and the first corrector. -/
theorem ouOperator_saddleCorrector_two {d : ℕ} (V : EKPotential d) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ p : ℕ → MvPolynomial (Fin d) ℝ, IsCorrectorSeq (saddleCorrectorData V hS) p →
        ouOperator (saddleLam V) (saddleAbsHessian V) (p 2) =
          -(∑ i, C (saddleAxis V i) * pderiv i (jet V.U V.isEKPotential.smooth V.z 4)) -
          ∑ i, pderiv i (jet V.U V.isEKPotential.smooth V.z 3) * pderiv i (p 1) +
          C (saddleLam V) * (∑ i, C (saddleAxis V i) * X i) *
            (∑ i, C (saddleAxis V i) * pderiv i (jet V.U V.isEKPotential.smooth V.z 3)) *
            p 1 := by
  obtain ⟨hS, _⟩ := correctorSeq_existsUnique V
  refine ⟨hS, ?_⟩
  intro p hp
  have hIco : Finset.Ico (1 : ℕ) 2 = {1} := Nat.Ico_succ_singleton 1
  rw [← add_sub_right_comm, ← sub_sub_eq_add_sub]
  simpa only [hIco, Finset.sum_singleton, saddleCorrectorData] using hp 2 (by decide)

/-- Collect the contributions to the second capacity coefficient by weight order. -/
theorem capCoeff_two_eq_collected {d : ℕ} (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq D p) :
    capCoeff D p hp 2 = gaussMean D.S D.posDef
      (weightPoly D.P 4 + 2 * weightPoly D.P 3 * (∑ i, C (D.e i) * correctorField D p 1 i) +
        weightPoly D.P 2 *
          ((∑ i, correctorField D p 1 i ^ 2) + 2 * ∑ i, C (D.e i) * correctorField D p 2 i) +
        2 * weightPoly D.P 1 * (∑ i, correctorField D p 1 i * correctorField D p 2 i) +
        ∑ i, correctorField D p 2 i ^ 2) := by
  have hField : correctorField D p 0 = fun i => C (D.e i) := rfl
  have hWeight := (weightPoly_first_five D.P).1
  unfold capCoeff
  congr 1
  norm_num only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  simp only [hField, D.sum_axis_mul_self, hWeight, mul_one, one_mul, pow_two]
  simp only [mul_comm]
  ring

end EyringKramer

end
