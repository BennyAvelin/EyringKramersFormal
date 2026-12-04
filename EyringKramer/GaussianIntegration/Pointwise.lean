/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.GaussianIntegration.Defs

import EyringKramer.GaussianIntegration.ExpBounds

/-!
# Pointwise cubic exponential remainder

Bound the pointwise error after linearizing a signed exponential perturbation by its
cubic part, using the scalar exponential remainder and the cubic form's operator norm.
-/

public section

namespace EyringKramer

/-- The pointwise exponential remainder for either sign of a cubic perturbation. -/
@[nolint unusedArguments]
theorem exp_cubic_remainder_pointwise
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] (P : E [×3]→L[ℝ] ℝ) (C : ℝ) :
    ∃ δ : QuadraticForm ℝ E → ℝ,
      (∀ F : QuadraticForm ℝ E, F.PosDef → 0 < δ F) ∧
      ∀ D : Set E, IsGaussianDomain D → ∃ K : ℝ,
        ∀ F : QuadraticForm ℝ E, F.PosDef → D ⊆ Metric.ball 0 (δ F) →
        ∀ R : E → ℝ,
          (∀ x ∈ D, |R x - P (fun _ ↦ x)| ≤ C * ‖x‖ ^ 4) →
          (∀ x ∈ D, |R x| ≤ F x / 4) →
          ∀ x ∈ D, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
          ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
            |Real.exp (σ * R x / ε) - 1 - σ * P (fun _ ↦ x) / ε| ≤
              K * ‖x‖ ^ 4 / ε +
                K * ‖x‖ ^ 6 / ε ^ 2 * Real.exp (F x / (4 * ε)) := by
  let A : ℝ := ‖P‖ + |C|
  let K : ℝ := |C| + A ^ 2
  have hA : 0 ≤ A := add_nonneg (norm_nonneg P) (abs_nonneg C)
  have hCK : C ≤ K := (le_abs_self C).trans (le_add_of_nonneg_right (sq_nonneg A))
  have hAK : A ^ 2 ≤ K := le_add_of_nonneg_left (abs_nonneg C)
  refine ⟨fun _ ↦ 1, fun _ _ ↦ zero_lt_one, ?_⟩
  intro D _
  refine ⟨K, ?_⟩
  intro F _ hD R hRP hRF x hx σ hσ ε hε _
  have hxlt : ‖x‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hD hx
  have hx1 : ‖x‖ ≤ 1 := hxlt.le
  have hP : |P (fun _ ↦ x)| ≤ ‖P‖ * ‖x‖ ^ 3 := by
    simpa only [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] using P.le_opNorm (fun _ ↦ x)
  have hpow : ‖x‖ ^ 4 ≤ ‖x‖ ^ 3 := by
    calc
      ‖x‖ ^ 4 = ‖x‖ ^ 3 * ‖x‖ := pow_succ _ 3
      _ ≤ ‖x‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hx1 (by positivity)
      _ = ‖x‖ ^ 3 := mul_one _
  have hR : |R x| ≤ A * ‖x‖ ^ 3 := by
    calc
      |R x| ≤ |R x - P (fun _ ↦ x)| + |P (fun _ ↦ x)| := by
        simpa only [sub_add_cancel] using abs_add_le (R x - P (fun _ ↦ x)) (P (fun _ ↦ x))
      _ ≤ C * ‖x‖ ^ 4 + ‖P‖ * ‖x‖ ^ 3 := add_le_add (hRP x hx) hP
      _ ≤ |C| * ‖x‖ ^ 4 + ‖P‖ * ‖x‖ ^ 3 := by
        gcongr
        exact le_abs_self C
      _ ≤ |C| * ‖x‖ ^ 3 + ‖P‖ * ‖x‖ ^ 3 := by
        gcongr
      _ = A * ‖x‖ ^ 3 := by dsimp [A]; ring
  have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ht_abs : |σ * R x / ε| = |R x| / ε := by
    rw [abs_div, abs_mul, hσabs, one_mul, abs_of_pos hε]
  have ht_sq : (σ * R x / ε) ^ 2 ≤ A ^ 2 * ‖x‖ ^ 6 / ε ^ 2 := by
    calc
      (σ * R x / ε) ^ 2 = (|R x| / ε) ^ 2 := by rw [← ht_abs, sq_abs]
      _ ≤ (A * ‖x‖ ^ 3 / ε) ^ 2 := by
        gcongr
      _ = A ^ 2 * ‖x‖ ^ 6 / ε ^ 2 := by ring
  have ht_exp : Real.exp |σ * R x / ε| ≤ Real.exp (F x / (4 * ε)) := by
    apply Real.exp_le_exp.mpr
    rw [ht_abs, ← div_div]
    exact div_le_div_of_nonneg_right (hRF x hx) hε.le
  have hlinear : |σ * R x / ε - σ * P (fun _ ↦ x) / ε| ≤ K * ‖x‖ ^ 4 / ε := by
    rw [← sub_div, ← mul_sub, abs_div, abs_mul, hσabs, one_mul, abs_of_pos hε]
    exact div_le_div_of_nonneg_right
      ((hRP x hx).trans (mul_le_mul_of_nonneg_right hCK (by positivity))) hε.le
  have hrem : |Real.exp (σ * R x / ε) - 1 - σ * R x / ε| ≤
      K * ‖x‖ ^ 6 / ε ^ 2 * Real.exp (F x / (4 * ε)) := by
    calc
      _ ≤ (σ * R x / ε) ^ 2 * Real.exp |σ * R x / ε| / 2 :=
        (exp_remainder_bounds (σ * R x / ε)).1
      _ ≤ (σ * R x / ε) ^ 2 * Real.exp |σ * R x / ε| := by
        exact div_le_self (by positivity) (by norm_num)
      _ ≤ (A ^ 2 * ‖x‖ ^ 6 / ε ^ 2) * Real.exp (F x / (4 * ε)) :=
        mul_le_mul ht_sq ht_exp (Real.exp_nonneg _) (by positivity)
      _ ≤ K * ‖x‖ ^ 6 / ε ^ 2 * Real.exp (F x / (4 * ε)) := by
        gcongr
  calc
    _ = |(Real.exp (σ * R x / ε) - 1 - σ * R x / ε) +
        (σ * R x / ε - σ * P (fun _ ↦ x) / ε)| := by congr 1; ring
    _ ≤ |Real.exp (σ * R x / ε) - 1 - σ * R x / ε| +
        |σ * R x / ε - σ * P (fun _ ↦ x) / ε| := abs_add_le _ _
    _ ≤ K * ‖x‖ ^ 6 / ε ^ 2 * Real.exp (F x / (4 * ε)) + K * ‖x‖ ^ 4 / ε :=
      add_le_add hrem hlinear
    _ = _ := add_comm _ _

end EyringKramer
