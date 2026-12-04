/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
import EyringKramer.GaussianIntegration.ExpBounds

/-! # Scalar error estimates for the sharpness competitors

These scalar estimates convert exponential errors into quadratic remainders and
control division by the square of a normalization exponentially close to one.
-/

public section

namespace EyringKramer.Sharpness.Competitor

/-- An exponentially small deviation from one places the factor in `[1/2, 2]`
for sufficiently small noise. -/
theorem near_one_of_exp {A c ε t : ℝ} (hc : 0 < c) (hε : 0 < ε)
    (hsmall : ε ≤ c / (2 * (|A| + 1)))
    (ht : |t - 1| ≤ A * Real.exp (-c / ε)) : 1 / 2 ≤ t ∧ t ≤ 2 := by
  have hA : 0 < |A| + 1 := by positivity
  have hmul := (le_div_iff₀ (mul_pos two_pos hA)).mp hsmall
  have hnear : |t - 1| ≤ 1 / 2 := by
    calc
      _ ≤ |A| * Real.exp (-c / ε) := ht.trans
        (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le)
      _ ≤ (|A| + 1) * (ε / c) := mul_le_mul
        (le_add_of_nonneg_right zero_le_one) (exp_neg_div_le_div hc hε)
          (Real.exp_pos _).le hA.le
      _ ≤ _ := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hc).mpr
        linarith only [hmul]
  have h := abs_le.mp hnear
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- For noise in `[0, 1]`, the absolute first-order factor is at most `1 + |b|`. -/
theorem linear_factor_bound {b ε : ℝ} (hε : 0 ≤ ε) (hεone : ε ≤ 1) :
    |1 + b * ε| ≤ 1 + |b| := by
  calc
    _ ≤ |(1 : ℝ)| + |b * ε| := abs_add_le _ _
    _ = 1 + |b| * ε := by rw [abs_one, abs_mul, abs_of_nonneg hε]
    _ ≤ _ := add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg b) hεone)

/-- Dividing by the square of a normalization `t ∈ [1/2, 2]`: if `|A - B| ≤ E`, `|t - 1| ≤ D` and
`|B| ≤ L`, then `|A / t² - B| ≤ 4E + 12 L D`. -/
theorem quotient_sq_error {A B t E D L : ℝ} (htlo : 1 / 2 ≤ t) (hthi : t ≤ 2)
    (hA : |A - B| ≤ E) (ht : |t - 1| ≤ D) (hB : |B| ≤ L) :
    |A / t ^ 2 - B| ≤ 4 * E + 12 * L * D := by
  have htpos : 0 < t := by linarith only [htlo]
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos htpos
  have hquarter : (1 / 4 : ℝ) ≤ t ^ 2 := by
    nlinarith only [htlo, sq_nonneg (t - 1 / 2)]
  have hE : 0 ≤ E := (abs_nonneg _).trans hA
  have hD : 0 ≤ D := (abs_nonneg _).trans ht
  have hL : 0 ≤ L := (abs_nonneg _).trans hB
  have htplus : |1 + t| ≤ 3 := by
    rw [abs_of_pos (by linarith only [htpos])]
    linarith only [hthi]
  have hdiv : |(A - B) / t ^ 2| ≤ 4 * E := by
    rw [abs_div, abs_of_pos ht2]
    apply (div_le_iff₀ ht2).mpr
    calc
      _ ≤ E := hA
      _ = 4 * E * (1 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hquarter (mul_nonneg (by norm_num) hE)
  have hinv : |1 / t ^ 2 - 1| ≤ 12 * D := by
    have hid : 1 / t ^ 2 - 1 = ((1 - t) * (1 + t)) / t ^ 2 := by
      field_simp [htpos.ne']
      ring
    rw [hid, abs_div, abs_of_pos ht2, abs_mul, abs_sub_comm 1 t]
    apply (div_le_iff₀ ht2).mpr
    calc
      _ ≤ D * 3 := mul_le_mul ht htplus (abs_nonneg _) hD
      _ = 12 * D * (1 / 4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hquarter (mul_nonneg (by norm_num) hD)
  have hid : A / t ^ 2 - B = (A - B) / t ^ 2 + B * (1 / t ^ 2 - 1) := by ring
  rw [hid]
  calc
    _ ≤ |(A - B) / t ^ 2| + |B * (1 / t ^ 2 - 1)| := abs_add_le _ _
    _ ≤ 4 * E + L * (12 * D) := add_le_add hdiv (by
      rw [abs_mul]
      exact mul_le_mul hB hinv (abs_nonneg _) hL)
    _ = _ := by ring

/-- Dividing a first-order expansion by the square of an exponentially accurate
normalization preserves its linear coefficient and quadratic remainder. -/
theorem normalize_first_order (k C A c εM : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hεM : 0 < εM) (a t : Set.Ioc (0 : ℝ) 1 → ℝ)
    (ha : ∀ ε : Set.Ioc (0 : ℝ) 1, (ε : ℝ) ≤ εM →
      |a ε - (1 + k * ε)| ≤ C * (ε : ℝ) ^ 2)
    (ht : ∀ ε : Set.Ioc (0 : ℝ) 1, |t ε - 1| ≤ A * Real.exp (-c / ε)) :
    ∃ B > 0, ∃ ε₀ > 0, ∀ ε : Set.Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |a ε / t ε ^ 2 - (1 + k * ε)| ≤ B * (ε : ℝ) ^ 2 := by
  let D := |A| * (2 / c ^ 2)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let ε₀ := min εM (c / (2 * (|A| + 1)))
  have hε₀ : 0 < ε₀ := lt_min hεM (by positivity)
  refine ⟨4 * C + 12 * (1 + |k|) * D, by positivity, ε₀, hε₀,
    fun ε hεsmall => ?_⟩
  obtain ⟨htlo, hthi⟩ := near_one_of_exp hc ε.property.1
    (hεsmall.trans (min_le_right _ _)) (ht ε)
  have ht2 : |t ε - 1| ≤ D * (ε : ℝ) ^ 2 := by
    calc
      _ ≤ |A| * Real.exp (-c / (ε : ℝ)) := (ht ε).trans
        (mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le)
      _ ≤ |A| * ((2 / c ^ 2) * (ε : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (exp_neg_div_le_mul_sq hc ε.property.1) (abs_nonneg _)
      _ = _ := by dsimp only [D]; ring
  exact (quotient_sq_error htlo hthi
    (ha ε (hεsmall.trans (min_le_left _ _))) ht2
    (linear_factor_bound ε.property.1.le ε.property.2)).trans_eq (by ring)

end EyringKramer.Sharpness.Competitor

end
