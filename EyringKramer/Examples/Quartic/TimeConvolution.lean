/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.Integrals
public import EyringKramer.Frozen.Defs.IsMeanHittingTime
import EyringKramer.Examples.Quartic.AllOrderRemainders
import EyringKramer.Examples.Quartic.ExactProfile
import EyringKramer.Examples.Quartic.MinimumCoefficients
import EyringKramer.Examples.Quartic.SaddleCoefficients
import EyringKramer.Examples.Quartic.TimeProduct
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The finite-order mean-time convolution for the quartic double well

Multiplying the two finite-order integral expansions gives the mean-time coefficients
`convolutionCoefficient` and their positive lower bound `factorialCoefficient`.
-/

public section

open Finset MeasureTheory
open Set (Ioc)

namespace EyringKramer.Quartic

private theorem factorial_coefficient_pos (n : ℕ) : 0 < factorialCoefficient n := by
  unfold factorialCoefficient
  positivity

/-- Bound the terms of total degree above `N` in the square of the truncated sum. -/
private theorem factorial_sum_sq_sub_convolution_le (N : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    |(∑ k ∈ range (N + 1), factorialCoefficient k * x ^ k) ^ 2 -
      ∑ n ∈ range (N + 1), convolutionCoefficient n * x ^ n| ≤
      (∑ k ∈ range (N + 1), factorialCoefficient k) ^ 2 * x ^ (N + 1) := by
  let degree (ij : Fin (N + 1) × Fin (N + 1)) : ℕ := (ij.1 : ℕ) + (ij.2 : ℕ)
  let weight (ij : Fin (N + 1) × Fin (N + 1)) : ℝ :=
    factorialCoefficient ij.1 * factorialCoefficient ij.2
  have hw (ij : Fin (N + 1) × Fin (N + 1)) : 0 ≤ weight ij :=
    mul_nonneg (factorial_coefficient_pos _).le (factorial_coefficient_pos _).le
  have hsquare (y : ℝ) :
      (∑ k ∈ range (N + 1), factorialCoefficient k * y ^ k) ^ 2 =
        ∑ ij, weight ij * y ^ degree ij := by
    rw [← Fin.sum_univ_eq_sum_range, pow_two, Fintype.sum_prod_type, Finset.sum_mul]
    simp only [Finset.mul_sum, weight, degree, pow_add, mul_mul_mul_comm]
  have htrunc :
      ∑ n ∈ range (N + 1), convolutionCoefficient n * x ^ n =
        ∑ ij with degree ij ∈ range (N + 1), weight ij * x ^ degree ij := by
    -- Group the pairs of total degree at most N by their degree.
    rw [← sum_fiberwise_eq_sum_filter univ (range (N + 1)) degree]
    apply sum_congr rfl
    intro n hn
    rw [TauCeti.sum_fin_product_eq_sum_antidiagonal (mem_range.mp hn) _
      (fun ij => factorialCoefficient ij.1 * factorialCoefficient ij.2 * x ^ n)
      (fun ij hij => by unfold weight degree; rw [hij])]
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, convolutionCoefficient, Finset.sum_mul]
  have htail :
      (∑ ij, weight ij * x ^ degree ij) -
        (∑ ij with degree ij ∈ range (N + 1), weight ij * x ^ degree ij) =
          ∑ ij with degree ij ∉ range (N + 1), weight ij * x ^ degree ij := by
    rw [← sum_filter_add_sum_filter_not univ (fun ij => degree ij ∈ range (N + 1))
      (fun ij => weight ij * x ^ degree ij), add_sub_cancel_left]
  have hweights : (∑ ij, weight ij) = (∑ k ∈ range (N + 1), factorialCoefficient k) ^ 2 := by
    simpa only [one_pow, mul_one] using (hsquare 1).symm
  rw [hsquare, htrunc, htail, abs_of_nonneg (sum_nonneg fun ij _ => mul_nonneg (hw ij)
    (pow_nonneg hx _))]
  calc
    _ ≤ ∑ ij with degree ij ∉ range (N + 1), weight ij * x ^ (N + 1) := by
      apply sum_le_sum
      intro ij hij
      have hdegree : N + 1 ≤ degree ij := Nat.le_of_not_gt fun h =>
        (mem_filter.mp hij).2 (mem_range.mpr h)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx hx₁ hdegree) (hw ij)
    _ ≤ ∑ ij, weight ij * x ^ (N + 1) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ij _ _ =>
        mul_nonneg (hw ij) (pow_nonneg hx _)
    _ = _ := by rw [← Finset.sum_mul, hweights]

/-- Every fixed-order normalized mean-time expansion has the factorial convolution
coefficients, which dominate the positive coefficients of either integral. -/
theorem mean_time_convolution (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) :
    (∀ n : ℕ, 0 < factorialCoefficient n ∧
      factorialCoefficient n ≤ convolutionCoefficient n) ∧
      ∃ r₀ > 0, ∀ Tm : Terminals V, Tm.A ⊆ Metric.ball V.mA r₀ →
        Tm.B ⊆ Metric.ball V.mB r₀ → ∀ N : ℕ, ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
          ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            ∀ T : EuclideanSpace ℝ (Fin 2) → ℝ, IsMeanHittingTime Tm ε T →
              |T V.mA / (Real.sqrt 2 * Real.pi * Real.exp (1 / (4 * ε))) -
                ∑ n ∈ Finset.range (N + 1), convolutionCoefficient n * (ε : ℝ) ^ n| ≤
                  C * (ε : ℝ) ^ (N + 1) := by
  constructor
  · intro n
    refine ⟨factorial_coefficient_pos n, ?_⟩
    have hzero : factorialCoefficient 0 = 1 := by norm_num [factorialCoefficient]
    unfold convolutionCoefficient
    calc
      factorialCoefficient n = factorialCoefficient 0 * factorialCoefficient (n - 0) := by
        rw [hzero, one_mul, Nat.sub_zero]
      _ ≤ _ := single_le_sum (a := 0)
        (f := fun k => factorialCoefficient k * factorialCoefficient (n - k))
        (fun k _ => mul_nonneg (factorial_coefficient_pos _).le (factorial_coefficient_pos _).le)
        (mem_range.mpr (Nat.zero_lt_succ n))
  obtain ⟨r₀, hr₀, hproduct⟩ := mean_time_product V hU hA
  refine ⟨r₀, hr₀, fun Tm hTA hTB N => ?_⟩
  obtain ⟨ℓ, A, c, εA, hApos, hc, hεA, htime⟩ := hproduct Tm hTA hTB
  obtain ⟨D, εD, hD, hεD, hintegrals⟩ := (all_order_integral_remainders ℓ).1 N
  let K := ∑ k ∈ range (N + 1), factorialCoefficient k
  have hK : 0 ≤ K := sum_nonneg fun k _ => (factorial_coefficient_pos k).le
  let B := K + D
  have hB : 0 ≤ B := add_nonneg hK hD.le
  let F : ℝ := ((N + 1).factorial : ℝ) / c ^ (N + 1)
  have hF : 0 < F := by dsimp only [F]; positivity
  refine ⟨A * F * B ^ 2 + D * (B + K) + K ^ 2, min εA εD,
    by positivity, lt_min hεA hεD, fun ε hε T hT => ?_⟩
  have he : 0 < (ε : ℝ) := ε.property.1
  have he₁ : (ε : ℝ) ≤ 1 := ε.property.2
  let P := ∑ k ∈ range (N + 1), factorialCoefficient k * (ε : ℝ) ^ k
  let m := minimumIntegral ℓ ε / Real.sqrt (Real.pi * ε)
  let j := saddleIntegral ℓ ε / Real.sqrt (2 * Real.pi * ε)
  have hP : |P| ≤ K := by
    rw [abs_of_nonneg (show 0 ≤ P from sum_nonneg fun k _ =>
      mul_nonneg (factorial_coefficient_pos k).le (pow_nonneg he.le k))]
    exact sum_le_sum fun k _ =>
      mul_le_of_le_one_right (factorial_coefficient_pos k).le (pow_le_one₀ he.le he₁)
  obtain ⟨hj, hm⟩ := hintegrals ε (hε.trans (min_le_right _ _))
  simp only [saddle_coefficient_eq_factorial, minimum_coefficient_eq_factorial.1] at hj hm
  have hbounded {z : ℝ} (hz : |z - P| ≤ D * (ε : ℝ) ^ (N + 1)) : |z| ≤ B := calc
    |z| ≤ |z - P| + |P| := by
      simpa only [sub_zero] using abs_sub_le z P 0
    _ ≤ D + K := add_le_add (hz.trans (mul_le_of_le_one_right hD.le
      (pow_le_one₀ he.le he₁))) hP
    _ = B := add_comm _ _
  have hmB : |m| ≤ B := hbounded hm
  have hjB : |j| ≤ B := hbounded hj
  have hint : |m * j - P ^ 2| ≤ D * (B + K) * (ε : ℝ) ^ (N + 1) := by
    rw [show m * j - P ^ 2 = (m - P) * j + P * (j - P) by ring]
    calc
      _ ≤ |m - P| * |j| + |P| * |j - P| := by
        simpa only [abs_mul] using abs_add_le ((m - P) * j) (P * (j - P))
      _ ≤ (D * (ε : ℝ) ^ (N + 1)) * B + K * (D * (ε : ℝ) ^ (N + 1)) :=
        add_le_add (mul_le_mul hm hjB (abs_nonneg _) (by positivity))
          (mul_le_mul hP hj (abs_nonneg _) hK)
      _ = _ := by ring
  have hjpos := (exact_profile_spec ℓ ε).1
  have hmpos : 0 < minimumIntegral ℓ ε := by
    have hℓ : -(ℓ : ℝ) < ℓ := neg_lt_self ℓ.property.1
    have hcont : Continuous fun t : ℝ => Real.exp (-well (-1 + t) / ε) := by
      unfold well
      fun_prop
    rw [minimumIntegral, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hℓ.le]
    exact intervalIntegral.intervalIntegral_pos_of_pos
      (hcont.intervalIntegrable _ _) (fun _ => Real.exp_pos _) hℓ
  let product := Real.exp (1 / (4 * ε)) * minimumIntegral ℓ ε * saddleIntegral ℓ ε / ε
  let leading := Real.sqrt 2 * Real.pi * Real.exp (1 / (4 * ε))
  have hprod : 0 < product := by dsimp only [product]; positivity
  have hGaussian :
      Real.sqrt (Real.pi * ε) * Real.sqrt (2 * Real.pi * ε) =
        Real.sqrt 2 * Real.pi * ε := by
    rw [mul_comm (Real.sqrt (Real.pi * ε)), mul_assoc (2 : ℝ),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc,
      Real.mul_self_sqrt (mul_nonneg Real.pi_pos.le he.le), ← mul_assoc]
  have hnormalized : m * j = product / leading := by
    dsimp only [m, j, product, leading]
    rw [div_mul_div_comm, hGaussian]
    field_simp [he.ne', Real.pi_ne_zero, Real.exp_ne_zero,
      (Real.sqrt_pos.mpr two_pos).ne']
  let R := T V.mA / product
  have hrel : |R - 1| ≤ A * Real.exp (-c / ε) :=
    htime ε (hε.trans (min_le_left _ _)) T hT
  have hexp : Real.exp (-c / ε) ≤ F * (ε : ℝ) ^ (N + 1) := by
    rw [neg_div]
    calc
      _ ≤ ((N + 1).factorial : ℝ) / (c / ε) ^ (N + 1) :=
        TauCeti.exp_neg_le_factorial_div_pow (div_pos hc he) _
      _ = _ := by dsimp only [F]; rw [div_pow]; field_simp
  have htimeError :
      |T V.mA / leading - m * j| ≤ A * F * B ^ 2 * (ε : ℝ) ^ (N + 1) := by
    have heq : T V.mA / leading = R * (m * j) := by
      rw [hnormalized]
      exact (div_mul_div_cancel₀ hprod.ne').symm
    rw [heq, ← sub_one_mul, abs_mul, abs_mul]
    calc
      _ ≤ (A * (F * (ε : ℝ) ^ (N + 1))) * (B * B) :=
        mul_le_mul (hrel.trans (mul_le_mul_of_nonneg_left hexp hApos.le))
          (mul_le_mul hmB hjB (abs_nonneg _) hB) (by positivity) (by positivity)
      _ = _ := by ring
  let Q := ∑ n ∈ range (N + 1), convolutionCoefficient n * (ε : ℝ) ^ n
  have htail : |P ^ 2 - Q| ≤ K ^ 2 * (ε : ℝ) ^ (N + 1) :=
    factorial_sum_sq_sub_convolution_le N he.le he₁
  change |T V.mA / leading - Q| ≤ _
  calc
    _ ≤ |T V.mA / leading - m * j| + (|m * j - P ^ 2| + |P ^ 2 - Q|) :=
      (abs_sub_le _ (m * j) _).trans (add_le_add_right (abs_sub_le _ (P ^ 2) _) _)
    _ ≤ A * F * B ^ 2 * (ε : ℝ) ^ (N + 1) +
        (D * (B + K) * (ε : ℝ) ^ (N + 1) + K ^ 2 * (ε : ℝ) ^ (N + 1)) :=
      add_le_add htimeError (add_le_add hint htail)
    _ = _ := by ring

end EyringKramer.Quartic

end
