/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Gaussian.Wick
public import EyringKramer.Coefficients.DerivativeForm

/-!
# Gaussian contractions of symmetric tensors

Summing the coordinate Wick formulas against symmetric cubic and quartic tensors
combines equivalent pairings into the contractions in the first Laplace correction.
-/

public noncomputable section

open MvPolynomial Matrix

namespace EyringKramer

variable {d : ℕ}

private theorem sum_six_perm (f : (Fin 6 → Fin d) → ℝ) (σ : Equiv.Perm (Fin 6)) :
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, f (![i, j, k, l, m, n] ∘ σ)) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, f ![i, j, k, l, m, n] := by
  have h := (Equiv.arrowCongr σ.symm (Equiv.refl (Fin d))).sum_comp f
  change (∑ v, f (v ∘ σ)) = ∑ v, f v at h
  simpa only [sum_coordinate_lists_succ, Fintype.sum_unique,
    show (default : Fin 0 → Fin d) = ![] from Subsingleton.elim _ _,
    Fin.cons_vecCons, Fin.cons_vecEmpty] using h

private theorem sum_six_eq_of_perm {f : (Fin 6 → Fin d) → ℝ}
    {g : Fin d → Fin d → Fin d → Fin d → Fin d → Fin d → ℝ}
    (σ : Equiv.Perm (Fin 6))
    (h : ∀ i j k l m n, g i j k l m n = f (![i, j, k, l, m, n] ∘ σ)) :
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, g i j k l m n) =
      ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, f ![i, j, k, l, m, n] := by
  refine Eq.trans ?_ (sum_six_perm f σ)
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  exact h _ _ _ _ _ _

private theorem sum_six_add (f g : Fin d → Fin d → Fin d → Fin d → Fin d → Fin d → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, (f i j k l m n + g i j k l m n)) =
      (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, f i j k l m n) +
      (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, g i j k l m n) := by
  simp only [Finset.sum_add_distrib]

/-- Wick's fifteen cubic pairings reduce to nine trace and six cross contractions. -/
theorem cubic_pairing_contraction (T : Fin d → Fin d → Fin d → ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ)
    (hT₁ : ∀ i j k, T j i k = T i j k) (hT₂ : ∀ i j k, T i k j = T i j k) :
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n,
      (T i j k * T l m n * (Q i j * Q k l * Q m n) +
      T i j k * T l m n * (Q i j * Q k m * Q l n) +
      T i j k * T l m n * (Q i j * Q k n * Q l m) +
      T i j k * T l m n * (Q i k * Q j l * Q m n) +
      T i j k * T l m n * (Q i k * Q j m * Q l n) +
      T i j k * T l m n * (Q i k * Q j n * Q l m) +
      T i j k * T l m n * (Q i l * Q j k * Q m n) +
      T i j k * T l m n * (Q i l * Q j m * Q k n) +
      T i j k * T l m n * (Q i l * Q j n * Q k m) +
      T i j k * T l m n * (Q i m * Q j k * Q l n) +
      T i j k * T l m n * (Q i m * Q j l * Q k n) +
      T i j k * T l m n * (Q i m * Q j n * Q k l) +
      T i j k * T l m n * (Q i n * Q j k * Q l m) +
      T i j k * T l m n * (Q i n * Q j l * Q k m) +
      T i j k * T l m n * (Q i n * Q j m * Q k l))) =
      9 * (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, T i j k * T l m n * (Q i j * Q k n * Q l m)) +
      6 * (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, T i j k * T l m n * (Q i l * Q j m * Q k n)) := by
  classical
  let trace (v : Fin 6 → Fin d) :=
    T (v 0) (v 1) (v 2) * T (v 3) (v 4) (v 5) * (Q (v 0) (v 1) * Q (v 2) (v 5) * Q (v 3) (v 4))
  let cross (v : Fin 6 → Fin d) :=
    T (v 0) (v 1) (v 2) * T (v 3) (v 4) (v 5) * (Q (v 0) (v 3) * Q (v 1) (v 4) * Q (v 2) (v 5))
  let A := ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, trace ![i, j, k, l, m, n]
  let B := ∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, cross ![i, j, k, l, m, n]
  have hTcycle (i j k : Fin d) : T j k i = T i j k := by
    rw [hT₂ j i k, hT₁ i j k]
  -- Compare the summands of each reindexed pairing by tensor symmetry.
  have h0 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, T i j k * T l m n * (Q i j * Q k l * Q m n)) = A := by
    refine sum_six_eq_of_perm (f := trace)
      (Equiv.ofBijective (![0, 1, 2, 4, 5, 3] : Fin 6 → Fin 6) (by decide)) ?_
    intro i j k l m n
    dsimp [trace]
    rw [hTcycle l m n]
  have h1 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, T i j k * T l m n * (Q i j * Q k m * Q l n)) = A := by
    refine sum_six_eq_of_perm (f := trace)
      (Equiv.ofBijective (![0, 1, 2, 3, 5, 4] : Fin 6 → Fin 6) (by decide)) ?_
    intro i j k l m n
    dsimp [trace]
    rw [hT₂ l m n]
  have h2 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, T i j k * T l m n * (Q i j * Q k n * Q l m)) = A := rfl
  have h3 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, T i j k * T l m n * (Q i k * Q j l * Q m n)) = A := by
    refine sum_six_eq_of_perm (f := trace)
      (Equiv.ofBijective (![0, 2, 1, 4, 5, 3] : Fin 6 → Fin 6) (by decide)) ?_
    intro i j k l m n
    dsimp [trace]
    rw [hT₂ i j k, hTcycle l m n]
  have h4 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, T i j k * T l m n * (Q i k * Q j m * Q l n)) = A := by
    refine sum_six_eq_of_perm (f := trace)
      (Equiv.ofBijective (![0, 2, 1, 3, 5, 4] : Fin 6 → Fin 6) (by decide)) ?_
    intro i j k l m n
    dsimp [trace]
    rw [hT₂ i j k, hT₂ l m n]
  have h5 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, T i j k * T l m n * (Q i k * Q j n * Q l m)) = A := by
    refine sum_six_eq_of_perm (f := trace)
      (Equiv.ofBijective (![0, 2, 1, 3, 4, 5] : Fin 6 → Fin 6) (by decide)) ?_
    intro i j k l m n
    dsimp [trace]
    rw [hT₂ i j k]
  have h6 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, T i j k * T l m n * (Q i l * Q j k * Q m n)) = A := by
    refine sum_six_eq_of_perm (f := trace)
      (Equiv.ofBijective (![1, 2, 0, 4, 5, 3] : Fin 6 → Fin 6) (by decide)) ?_
    intro i j k l m n
    dsimp [trace]
    rw [hTcycle i j k, hTcycle l m n]
    ring
  have h7 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, T i j k * T l m n * (Q i l * Q j m * Q k n)) = B := rfl
  have h8 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, T i j k * T l m n * (Q i l * Q j n * Q k m)) = B := by
    refine sum_six_eq_of_perm (f := cross)
      (Equiv.ofBijective (![0, 1, 2, 3, 5, 4] : Fin 6 → Fin 6) (by decide)) ?_
    intro i j k l m n
    dsimp [cross]
    rw [hT₂ l m n]
  have h9 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, T i j k * T l m n * (Q i m * Q j k * Q l n)) = A := by
    refine sum_six_eq_of_perm (f := trace)
      (Equiv.ofBijective (![1, 2, 0, 3, 5, 4] : Fin 6 → Fin 6) (by decide)) ?_
    intro i j k l m n
    dsimp [trace]
    rw [hTcycle i j k, hT₂ l m n]
    ring
  have h10 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, T i j k * T l m n * (Q i m * Q j l * Q k n)) = B := by
    refine sum_six_eq_of_perm (f := cross)
      (Equiv.ofBijective (![0, 1, 2, 4, 3, 5] : Fin 6 → Fin 6) (by decide)) ?_
    intro i j k l m n
    dsimp [cross]
    rw [hT₁ l m n]
  have h11 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, T i j k * T l m n * (Q i m * Q j n * Q k l)) = B := by
    refine sum_six_eq_of_perm (f := cross)
      (Equiv.ofBijective (![0, 1, 2, 4, 5, 3] : Fin 6 → Fin 6) (by decide)) ?_
    intro i j k l m n
    dsimp [cross]
    rw [hTcycle l m n]
  have h12 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, T i j k * T l m n * (Q i n * Q j k * Q l m)) = A := by
    refine sum_six_eq_of_perm (f := trace)
      (Equiv.ofBijective (![1, 2, 0, 3, 4, 5] : Fin 6 → Fin 6) (by decide)) ?_
    intro i j k l m n
    dsimp [trace]
    rw [hTcycle i j k]
    ring
  have h13 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, T i j k * T l m n * (Q i n * Q j l * Q k m)) = B := by
    refine sum_six_eq_of_perm (f := cross)
      (Equiv.ofBijective (![0, 1, 2, 5, 3, 4] : Fin 6 → Fin 6) (by decide)) ?_
    intro i j k l m n
    dsimp [cross]
    rw [hT₁ l n m, hT₂ l m n]
  have h14 : (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, T i j k * T l m n * (Q i n * Q j m * Q k l)) = B := by
    refine sum_six_eq_of_perm (f := cross)
      (Equiv.ofBijective (![0, 1, 2, 5, 4, 3] : Fin 6 → Fin 6) (by decide)) ?_
    intro i j k l m n
    dsimp [cross]
    rw [hT₁ m n l, hTcycle l m n]
  -- Distribute the six sums over one addition at a time.
  simp only [sum_six_add]
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
  change _ = 9 * A + 6 * B
  ring

/-- The fourth Gaussian moment of a symmetric quartic form. -/
theorem gaussMean_quartic_form (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (F : Fin d → Fin d → Fin d → Fin d → ℝ)
    (hF₁ : ∀ i j k l, F i k j l = F i j k l)
    (hF₂ : ∀ i j k l, F i l k j = F i j k l) :
    gaussMeanLinear S hS (∑ i, ∑ j, ∑ k, ∑ l,
      C (F i j k l) * (X i * X j * X k * X l)) =
      3 * ∑ i, ∑ j, ∑ k, ∑ l, F i j k l * S⁻¹ i j * S⁻¹ k l := by
  classical
  let Q := S⁻¹
  have h₁ : (∑ i, ∑ j, ∑ k, ∑ l, F i j k l * Q i k * Q j l) =
      ∑ i, ∑ j, ∑ k, ∑ l, F i j k l * Q i j * Q k l := by
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    simp only [hF₁]
  have h₂ : (∑ i, ∑ j, ∑ k, ∑ l, F i j k l * Q i l * Q j k) =
      ∑ i, ∑ j, ∑ k, ∑ l, F i j k l * Q i j * Q k l := by
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
      arg 2; ext k
      rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    simp only [hF₂]
    have hQ (i j : Fin d) : Q j i = Q i j := by
      simpa only [star_trivial] using hS.inv.isHermitian.apply i j
    simp only [hQ]
  simp only [map_sum, gaussMeanLinear_C_mul, gaussMeanLinear_X_four]
  simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc]
  change _ = 3 * ∑ i, ∑ j, ∑ k, ∑ l, F i j k l * Q i j * Q k l
  rw [h₁, h₂]
  ring

/-- The Gaussian square of a symmetric cubic form has trace and cross contractions. -/
theorem gaussMean_cubic_form_sq (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (T : Fin d → Fin d → Fin d → ℝ)
    (hT₁ : ∀ i j k, T j i k = T i j k) (hT₂ : ∀ i j k, T i k j = T i j k) :
    gaussMeanLinear S hS ((∑ i, ∑ j, ∑ k, C (T i j k) * (X i * X j * X k)) ^ 2) =
      9 * (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n,
        T i j k * T l m n * (S⁻¹ i j * S⁻¹ k n * S⁻¹ l m)) +
      6 * (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n,
        T i j k * T l m n * (S⁻¹ i l * S⁻¹ j m * S⁻¹ k n)) := by
  classical
  rw [pow_two]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  have hprod (i j k l m n : Fin d) :
      (C (T i j k) * (X i * X j * X k)) *
          (C (T l m n) * (X l * X m * X n)) =
        C (T i j k * T l m n) * (X i * (X j * X k * X l * X m * X n)) := by
    rw [map_mul]
    ring
  simp_rw [hprod, gaussMeanLinear_C_mul, gaussMeanLinear_X_six]
  have hQ (i j : Fin d) : S⁻¹ j i = S⁻¹ i j := by
    simpa only [star_trivial] using hS.inv.isHermitian.apply i j
  convert cubic_pairing_contraction T S⁻¹ hT₁ hT₂ using 1 <;>
    (try simp only [Finset.mul_sum]);
    repeat' (apply Finset.sum_congr rfl; intro _ _)
  · simp only [hQ]
    ring

/-- The trace contraction can be evaluated after summing each contracted pair separately. -/
theorem cubic_trace_contraction (T : Fin d → Fin d → Fin d → ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n,
      T i j k * T l m n * (Q i j * Q k n * Q l m)) =
      ∑ k, ∑ n, (∑ i, ∑ j, T i j k * Q i j) * Q k n *
        (∑ l, ∑ m, T l m n * Q l m) := by
  classical
  have h := sum_six_perm (fun v => T (v 0) (v 1) (v 2) * T (v 3) (v 4) (v 5) *
    (Q (v 0) (v 1) * Q (v 2) (v 5) * Q (v 3) (v 4)))
    (Equiv.ofBijective (![4, 5, 0, 2, 3, 1] : Fin 6 → Fin 6) (by decide))
  dsimp at h
  rw [← h]
  simp only [Finset.sum_mul, Finset.mul_sum]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  ring

end EyringKramer

end
