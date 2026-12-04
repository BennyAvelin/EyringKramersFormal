/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.Construction
public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.MassCoeff
import EyringKramer.Examples.Sharpness.Correctors
import EyringKramer.Examples.Sharpness.Minima
import EyringKramer.Frozen.Thm.CapCoeffOne
import EyringKramer.Frozen.Thm.MassCoeffExplicit
import EyringKramer.Frozen.Thm.WeightPolyExplicit
import EyringKramer.Lib.Gaussian.Moments

/-! # Low-order coefficients of the coupled model

The vanishing higher jets at the starting minimum give zero first and second mass
coefficients. The first capacity coefficient is `-c / (a * b)` for every saddle
corrector sequence.
-/

public section

open Matrix MeasureTheory MvPolynomial

namespace EyringKramer.Sharpness

/-- The first two mass coefficients vanish at the quadratic minimum, and the first capacity
coefficient is the negative Gaussian mean of the saddle quartic. -/
theorem low_coefficients (M : Model) :
    ∃ (hS : 0 < saddleLam M.V ∧ ‖saddleAxis M.V‖ = 1 ∧ (saddleAbsHessian M.V).PosDef)
      (hHa : (hessianMatrix M.V.U M.V.isEKPotential.smooth M.V.mA).PosDef),
      massCoeff (hessianMatrix M.V.U M.V.isEKPotential.smooth M.V.mA) hHa
          (jet M.V.U M.V.isEKPotential.smooth M.V.mA) 1 = 0 ∧
      massCoeff (hessianMatrix M.V.U M.V.isEKPotential.smooth M.V.mA) hHa
          (jet M.V.U M.V.isEKPotential.smooth M.V.mA) 2 = 0 ∧
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData M.V hS) p),
        capCoeff (saddleCorrectorData M.V hS) p hp 1 = -M.c / (M.profile.a * M.b) := by
  obtain ⟨_, _, _, hessian_diag, _, hjet⟩ := exact_quadratic_minima M
  obtain ⟨hS, hcap⟩ := capCoeff_one M.V
  let H := hessianMatrix M.V.U M.V.isEKPotential.smooth M.V.mA
  let P := jet M.V.U M.V.isEKPotential.smooth M.V.mA
  have hHa : H.PosDef := by
    change (hessianMatrix M.V.U M.V.isEKPotential.smooth M.V.mA).PosDef
    rw [hessian_diag]
    apply posDef_diagonal_iff.mpr
    intro i
    fin_cases i
    · exact M.profile.α_pos
    · exact M.b_pos
  have hP (j : ℕ) (hj : 3 ≤ j) : P j = 0 := (hjet j hj).1
  obtain ⟨hmass₁, hmass₂⟩ := massCoeff_explicit H hHa P
  refine ⟨hS, hHa, ?_, ?_, ?_⟩
  · change massCoeff H hHa P 1 = 0
    rw [hmass₁, hP 3 le_rfl, hP 4 (by norm_num)]
    simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, sub_zero,
      gaussMean_eq_integral, map_zero, integral_zero]
  · change massCoeff H hHa P 2 = 0
    rw [hmass₂, (weightPoly_explicit P).2.2.2.2, hP 3 le_rfl, hP 4 (by norm_num),
      hP 5 (by norm_num), hP 6 (by norm_num)]
    simp only [neg_zero, mul_zero, add_zero, sub_zero, gaussMean_eq_integral, map_zero,
      integral_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      zero_pow (by norm_num : (4 : ℕ) ≠ 0)]
  · obtain ⟨_, _, _, hdiag, hP₃, hP₄, _, _, _, _⟩ := saddle_jets_and_correctors M
    have hinv : (saddleAbsHessian M.V)⁻¹ = diagonal ![M.profile.a⁻¹, M.b⁻¹] := by
      rw [hdiag]
      apply inv_eq_right_inv
      rw [diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      fin_cases i <;> simp [M.profile.a_pos.ne', M.b_pos.ne']
    obtain ⟨_, _, hvar, hfactor, _⟩ := gaussian_polynomial_moments (saddleAbsHessian M.V) hS.2.2
    have hprod := hfactor ![M.profile.a, M.b] hdiag (fun _ => 2)
    simp only [Fin.prod_univ_two] at hprod
    have hvar₀ := hvar 0 1
    have hvar₁ := hvar 1 1
    norm_num [hinv, Nat.factorial] at hvar₀ hvar₁
    intro p hp
    rw [hcap p hp, hP₃, hP₄]
    simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_sub, map_zero,
      Finset.sum_const_zero, zero_mul, gaussMean_eq_integral, integral_zero, sub_zero,
      quarticPoly, map_neg, map_mul, eval_C, map_pow, eval_X, mul_assoc, integral_neg,
      integral_const_mul]
    rw [hprod, hvar₀, hvar₁, ← mul_inv]
    simp only [div_eq_mul_inv, neg_mul]

end EyringKramer.Sharpness

end
