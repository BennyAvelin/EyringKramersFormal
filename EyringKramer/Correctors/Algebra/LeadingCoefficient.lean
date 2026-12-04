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
import EyringKramer.Lib.Gaussian.Normalization
import EyringKramer.Setting.SaddleTaylor
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# The leading capacity coefficient

The centered Gaussian has mass one and the leading corrector field has unit norm.
These facts give `capCoeff` equal to one at order zero for the canonical saddle data.
-/

public noncomputable section

open MeasureTheory MvPolynomial

namespace EyringKramer

private theorem CorrectorData.capCoeff_zero {d : ℕ} (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq D p) :
    capCoeff D p hp 0 = 1 := by
  have hField : correctorField D p 0 = fun i => C (D.e i) := rfl
  have hWeight := (weightPoly_first_five D.P).1
  obtain ⟨-, hZ, hIntegral, hDensity, -⟩ := gaussian_precision_density D.S D.posDef
  have hMeas : Measurable (fun x => quadraticDensity D.S 1 x / quadraticNormalization D.S 1) := by
    unfold quadraticDensity quadraticPhase
    fun_prop
  have hNonneg : 0 ≤ᵐ[volume] (fun x => quadraticDensity D.S 1 x / quadraticNormalization D.S 1) :=
    ae_of_all _ fun _ => div_nonneg (Real.exp_nonneg _) hZ.le
  simp only [capCoeff, Nat.zero_add, Finset.sum_range_one, Nat.mul_zero, Nat.sub_zero,
    hWeight, hField, D.sum_axis_mul_self, one_mul, gaussMean_eq_integral, map_one, hDensity]
  rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hMeas.aemeasurable hNonneg]
  simp only [smul_eq_mul, mul_one, integral_div, hIntegral, div_self hZ.ne']

/-- For any solution of the canonical saddle recursion, the capacity coefficient at index zero
equals one. -/
theorem capCoeff_zero {d : ℕ} (V : EKPotential d) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
        capCoeff (saddleCorrectorData V hS) p hp 0 = 1 := by
  let hS := (saddle_precision_posDef V).1
  exact ⟨hS, CorrectorData.capCoeff_zero (saddleCorrectorData V hS)⟩

end EyringKramer

end
