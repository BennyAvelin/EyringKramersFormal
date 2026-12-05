/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Jet
public import EyringKramer.Frozen.Defs.LaplaceTerm
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# Taylor jets in derivative coordinates

The derivative tensors are symmetric, and the cubic and quartic jets are their
coordinate polynomials divided by the corresponding factorials.
-/

public noncomputable section

open MvPolynomial

namespace EyringKramer

variable {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
  (hU : ContDiff ℝ (⊤ : ℕ∞) U) (x : EuclideanSpace ℝ (Fin d))

/-- Smooth derivative tensors are invariant under permutations of their slots. -/
theorem derivTensor_comp_perm (n : ℕ) (i : Fin n → Fin d) (σ : Equiv.Perm (Fin n)) :
    derivTensor U hU x n (i ∘ σ) = derivTensor U hU x n i := by
  exact hU.contDiffAt.iteratedFDeriv_comp_perm_of_minSmoothness (by simp)
    (fun k => EuclideanSpace.single (i k) 1) σ

/-- Adjacent-slot symmetry of the order-3 derivative tensor. -/
theorem derivTensor_3_swap_01 (i j k : Fin d) :
    derivTensor U hU x 3 ![j, i, k] = derivTensor U hU x 3 ![i, j, k] := by
  have h := derivTensor_comp_perm U hU x 3 ![i, j, k] (Equiv.swap 0 1)
  convert h using 2
  funext r
  fin_cases r <;> simp [Equiv.swap_apply_def]

/-- Adjacent-slot symmetry of the order-3 derivative tensor. -/
theorem derivTensor_3_swap_12 (i j k : Fin d) :
    derivTensor U hU x 3 ![i, k, j] = derivTensor U hU x 3 ![i, j, k] := by
  have h := derivTensor_comp_perm U hU x 3 ![i, j, k] (Equiv.swap 1 2)
  convert h using 2
  funext r
  fin_cases r <;> simp [Equiv.swap_apply_def]

/-- Adjacent-slot symmetry of the order-4 derivative tensor. -/
theorem derivTensor_4_swap_01 (i j k l : Fin d) :
    derivTensor U hU x 4 ![j, i, k, l] = derivTensor U hU x 4 ![i, j, k, l] := by
  have h := derivTensor_comp_perm U hU x 4 ![i, j, k, l] (Equiv.swap 0 1)
  convert h using 2
  funext r
  fin_cases r <;> simp [Equiv.swap_apply_def]

/-- Adjacent-slot symmetry of the order-4 derivative tensor. -/
theorem derivTensor_4_swap_12 (i j k l : Fin d) :
    derivTensor U hU x 4 ![i, k, j, l] = derivTensor U hU x 4 ![i, j, k, l] := by
  have h := derivTensor_comp_perm U hU x 4 ![i, j, k, l] (Equiv.swap 1 2)
  convert h using 2
  funext r
  fin_cases r <;> simp [Equiv.swap_apply_def]

/-- Adjacent-slot symmetry of the order-4 derivative tensor. -/
theorem derivTensor_4_swap_23 (i j k l : Fin d) :
    derivTensor U hU x 4 ![i, j, l, k] = derivTensor U hU x 4 ![i, j, k, l] := by
  have h := derivTensor_comp_perm U hU x 4 ![i, j, k, l] (Equiv.swap 2 3)
  convert h using 2
  funext r
  fin_cases r <;> simp [Equiv.swap_apply_def]

/-- Expand a sum over coordinate lists by its first coordinate. -/
theorem sum_coordinate_lists_succ {n : ℕ} {A : Type*} [AddCommMonoid A]
    (f : (Fin (n + 1) → Fin d) → A) :
    ∑ i, f i = ∑ i, ∑ j : Fin n → Fin d, f (Fin.cons i j) := by
  rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Fin d).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.consEquiv_apply]

/-- The cubic jet is the contraction of the third derivative tensor with three coordinates. -/
theorem jet_three_eq :
    jet U hU x 3 = ∑ i, ∑ j, ∑ k,
      C (derivTensor U hU x 3 ![i, j, k] / 6) * (X i * X j * X k) := by
  classical
  unfold jet
  change (∑ f : Fin 3 → Fin d,
    C (derivTensor U hU x 3 f / (Nat.factorial 3 : ℝ)) * ∏ k, X (f k)) = _
  simp only [sum_coordinate_lists_succ, Fintype.sum_unique, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_zero, mul_one]
  norm_num [Nat.factorial, mul_assoc,
    show (default : Fin 0 → Fin d) = ![] from Subsingleton.elim _ _]

/-- The quartic jet is the contraction of the fourth derivative tensor with four coordinates. -/
theorem jet_four_eq :
    jet U hU x 4 = ∑ i, ∑ j, ∑ k, ∑ l,
      C (derivTensor U hU x 4 ![i, j, k, l] / 24) * (X i * X j * X k * X l) := by
  classical
  unfold jet
  change (∑ f : Fin 4 → Fin d,
    C (derivTensor U hU x 4 f / (Nat.factorial 4 : ℝ)) * ∏ k, X (f k)) = _
  simp only [sum_coordinate_lists_succ, Fintype.sum_unique, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_zero, mul_one]
  norm_num [Nat.factorial, mul_assoc,
    show (default : Fin 0 → Fin d) = ![] from Subsingleton.elim _ _]

end EyringKramer

end
