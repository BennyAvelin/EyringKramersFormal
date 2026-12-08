/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Local

/-! # Taylor convolution of the corrector energy

The dimension-generic finite convolution used by the multiwell trial energy series.
Extracted from `Correctors/Analysis/EnergyExpansion.lean` (Benny Avelin, Apache-2.0).
-/

public noncomputable section

open Finset MvPolynomial
open scoped RealInnerProductSpace

namespace EyringKramer.CorrectorAnalysis

variable {d : ℕ}

/-- The coefficient of total degree `l` when the weight is truncated at degree `L`. -/
@[expose] def taylorEnergyPolynomial (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (M L l : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ k ∈ range (M + 1), ∑ j ∈ range (M + 1),
    if k + j ≤ l ∧ l - k - j ≤ L then
      weightPoly D.P (l - k - j) * ∑ i, correctorField D p k i * correctorField D p j i
    else 0

theorem taylorEnergyPolynomial_eq_energyPolynomial (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M L l : ℕ) (hl : l ≤ L) :
    taylorEnergyPolynomial D p M L l = energyPolynomial D p M l := by
  simp only [taylorEnergyPolynomial, energyPolynomial,
    show ∀ k j : ℕ, l - k - j ≤ L from fun k j => by omega, and_true]

/-- Collect the weighted squared field by total degree. -/
theorem eval_taylorEnergyPolynomial_sum (D : CorrectorData d)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (M L : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    (∑ w ∈ range (L + 1), t ^ w * eval (WithLp.ofLp ξ) (weightPoly D.P w)) *
        ‖∑ k ∈ range (M + 1), t ^ k • evalVec (correctorField D p k) ξ‖ ^ 2 =
      ∑ l ∈ range (L + 2 * M + 1), t ^ l * eval (WithLp.ofLp ξ)
        (taylorEnergyPolynomial D p M L l) := by
  classical
  let W := fun w => eval (WithLp.ofLp ξ) (weightPoly D.P w)
  let R := fun k j => ∑ i, eval (WithLp.ofLp ξ) (correctorField D p k i) *
    eval (WithLp.ofLp ξ) (correctorField D p j i)
  have hinner (k j : ℕ) :
      ⟪evalVec (correctorField D p k) ξ, evalVec (correctorField D p j) ξ⟫ = R k j := by
    simp only [R, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, evalVec,
      dotProduct, mul_comm]
  calc
    _ = ∑ k ∈ range (M + 1), ∑ j ∈ range (M + 1), ∑ w ∈ range (L + 1),
          t ^ (w + k + j) * (W w * R k j) := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp only [inner_sum, real_inner_smul_left, real_inner_smul_right, hinner, mul_sum]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro j _
      rw [sum_mul]
      apply sum_congr rfl
      intro w _
      simp only [W, pow_add]
      ring
    _ = ∑ k ∈ range (M + 1), ∑ j ∈ range (M + 1), ∑ l ∈ range (L + 2 * M + 1),
          t ^ l * (if k + j ≤ l ∧ l - k - j ≤ L then W (l - k - j) * R k j else 0) := by
      refine sum_congr rfl fun k hk => sum_congr rfl fun j hj => ?_
      simp only [mul_ite, mul_zero, ← sum_filter]
      refine sum_bij (fun w _ => w + k + j) ?_ ?_ ?_ ?_
      · intro w hw
        simp only [mem_filter, Finset.mem_range] at hk hj hw ⊢
        omega
      · intro w _ w' _ h
        omega
      · intro l hl
        simp only [mem_filter, Finset.mem_range] at hl
        refine ⟨l - k - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro w _
        rw [show w + k + j - k - j = w by omega]
    _ = _ := by
      rw [sum_comm_cycle]
      refine sum_congr rfl fun l _ => ?_
      simp only [taylorEnergyPolynomial, eval_sum, mul_sum]
      refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
      split <;> simp only [W, R, eval_mul, eval_sum, map_zero, mul_sum]

end EyringKramer.CorrectorAnalysis

end
