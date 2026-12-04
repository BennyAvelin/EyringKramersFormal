/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.TimeCoeff

/-!
# Division of normalized finite asymptotic expansions

The recurrence defining `timeCoeff` determines the quotient coefficients. Its convolution
identity makes all coefficients of the product remainder through the truncation order vanish.
-/

@[expose] public noncomputable section

open Filter Topology Asymptotics

namespace EyringKramer.Time

private theorem coeff_recurrence (a b : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    timeCoeff a b n = a n - ∑ j ∈ Finset.Icc 1 n, b j * timeCoeff a b (n - j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [timeCoeff]
  congr 1
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro j hj
  congr 2 <;> omega

private theorem coeff_unique (a b c : ℕ → ℝ) (hc : c 0 = 1)
    (hr : ∀ n : ℕ, 1 ≤ n →
      c n = a n - ∑ j ∈ Finset.Icc 1 n, b j * c (n - j)) :
    c = timeCoeff a b := by
  funext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      simpa only [timeCoeff] using hc
    · rw [hr n (by omega), coeff_recurrence a b n (by omega)]
      congr 1
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih (n - j) (by obtain ⟨hj, hjn⟩ := Finset.mem_Icc.mp hj; omega)]

private def truncPoly (a : ℕ → ℝ) (M : ℕ) : Polynomial ℝ :=
  Polynomial.ofFn (M + 1) (fun i => a i)

private theorem truncPoly_coeff (a : ℕ → ℝ) (M n : ℕ) (hn : n ≤ M) :
    (truncPoly a M).coeff n = a n :=
  Polynomial.ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_of_le hn)

private theorem truncPoly_eval (a : ℕ → ℝ) (M : ℕ) (x : ℝ) :
    (truncPoly a M).eval x = ∑ n ∈ Finset.range (M + 1), a n * x ^ n := by
  rw [truncPoly, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum,
    Finset.sum_range]
  simp only [Polynomial.eval_monomial]

private theorem coeff_convolution (a b : ℕ → ℝ) (ha : a 0 = 1) (hb : b 0 = 1)
    (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), b j * timeCoeff a b (n - j) = a n := by
  rw [Finset.sum_range_eq_add_Ico _ (by omega), Finset.Ico_add_one_right_eq_Icc]
  simp only [hb, Nat.sub_zero, one_mul]
  by_cases hn : n = 0
  · subst n
    simp [timeCoeff, ha]
  · rw [coeff_recurrence a b n (by omega)]
    ring

private theorem truncPoly_remainder_dvd (a b : ℕ → ℝ) (M : ℕ)
    (ha : a 0 = 1) (hb : b 0 = 1) :
    (Polynomial.X : Polynomial ℝ) ^ (M + 1) ∣
      truncPoly a M - truncPoly b M * truncPoly (timeCoeff a b) M := by
  apply Polynomial.X_pow_dvd_iff.mpr
  intro n hn
  rw [Polynomial.coeff_sub, truncPoly_coeff a M n (by omega),
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have heq :
      (∑ j ∈ Finset.range (n + 1),
        (truncPoly b M).coeff j * (truncPoly (timeCoeff a b) M).coeff (n - j)) =
      ∑ j ∈ Finset.range (n + 1), b j * timeCoeff a b (n - j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [truncPoly_coeff b M j (by omega),
      truncPoly_coeff (timeCoeff a b) M (n - j) (by omega)]
  rw [heq, coeff_convolution a b ha hb, sub_self]

private theorem truncPoly_remainder (a b : ℕ → ℝ) (M : ℕ)
    (ha : a 0 = 1) (hb : b 0 = 1) :
    (fun x => (truncPoly a M).eval x -
      (truncPoly b M).eval x * (truncPoly (timeCoeff a b) M).eval x)
      =O[𝓝[>] (0 : ℝ)] (fun x => x ^ (M + 1)) := by
  obtain ⟨q, hq⟩ := truncPoly_remainder_dvd a b M ha hb
  have hqO : (fun x => q.eval x) =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) :=
    ((q.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have hp := (isBigO_refl (fun x : ℝ => x ^ (M + 1)) (𝓝[>] (0 : ℝ))).mul hqO
  simp only [mul_one] at hp
  apply hp.congr_left
  intro x
  rw [← Polynomial.eval_mul, ← Polynomial.eval_sub, hq,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]

private theorem expansion_tendsto (B : ℝ → ℝ) (b : ℕ → ℝ) (M : ℕ)
    (hb : b 0 = 1)
    (hB : (fun x => B x - (truncPoly b M).eval x)
      =O[𝓝[>] (0 : ℝ)] (fun x => x ^ (M + 1))) :
    Tendsto B (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hp : Tendsto (fun x : ℝ => x ^ (M + 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [id_eq, zero_pow (by omega : M + 1 ≠ 0)] using
      (tendsto_id.mono_left nhdsWithin_le_nhds :
        Tendsto (fun x : ℝ => x) (𝓝[>] (0 : ℝ)) (𝓝 0)).pow (M + 1)
  have hpoly : Tendsto (fun x => (truncPoly b M).eval x)
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h : Tendsto (fun x => (truncPoly b M).eval x) (𝓝[>] (0 : ℝ))
        (𝓝 ((truncPoly b M).eval 0)) :=
      ((truncPoly b M).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [← Polynomial.coeff_zero_eq_eval_zero, truncPoly_coeff b M 0 (Nat.zero_le M),
      hb] at h
  have h := (hB.trans_tendsto hp).add hpoly
  simpa only [sub_add_cancel, zero_add] using h

/-- The normalized quotient expansion, with its exact recurrence and uniqueness. -/
theorem normalized_series_quotient (A B : ℝ → ℝ) (a b : ℕ → ℝ) (M : ℕ)
    (ha : a 0 = 1) (hb : b 0 = 1)
    (hA : (fun ε => A ε - (∑ n ∈ Finset.range (M + 1), a n * ε ^ n))
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ (M + 1)))
    (hB : (fun ε => B ε - (∑ n ∈ Finset.range (M + 1), b n * ε ^ n))
      =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ (M + 1))) :
    timeCoeff a b 0 = 1 ∧
      (∀ n : ℕ, 1 ≤ n → timeCoeff a b n =
        a n - ∑ j ∈ Finset.Icc 1 n, b j * timeCoeff a b (n - j)) ∧
      (∀ c : ℕ → ℝ, c 0 = 1 →
        (∀ n : ℕ, 1 ≤ n → c n = a n - ∑ j ∈ Finset.Icc 1 n, b j * c (n - j)) →
        c = timeCoeff a b) ∧
      (fun ε => A ε / B ε -
        (∑ n ∈ Finset.range (M + 1), timeCoeff a b n * ε ^ n))
        =O[𝓝[>] (0 : ℝ)] (fun ε => ε ^ (M + 1)) := by
  refine ⟨by simp only [timeCoeff], coeff_recurrence a b,
    fun c hc hr => coeff_unique a b c hc hr, ?_⟩
  simp only [← truncPoly_eval] at hA hB ⊢
  have hBt := expansion_tendsto B b M hb hB
  have hne : ∀ᶠ x in 𝓝[>] (0 : ℝ), B x ≠ 0 := hBt.eventually_ne one_ne_zero
  have hcO : (fun x => (truncPoly (timeCoeff a b) M).eval x)
      =O[𝓝[>] (0 : ℝ)] (fun _ => (1 : ℝ)) :=
    (((truncPoly (timeCoeff a b) M).continuous.tendsto 0).mono_left
      nhdsWithin_le_nhds).isBigO_one ℝ
  have hBm := hB.mul hcO
  simp only [mul_one] at hBm
  have hnum := (hA.add (truncPoly_remainder a b M ha hb)).sub hBm
  have hnum' : (fun x => A x - B x * (truncPoly (timeCoeff a b) M).eval x)
      =O[𝓝[>] (0 : ℝ)] (fun x => x ^ (M + 1)) := by
    apply hnum.congr_left
    intro x
    ring
  have hinv := (hBt.inv₀ one_ne_zero).isBigO_one ℝ
  have hdiv := hnum'.mul hinv
  simp only [mul_one] at hdiv
  apply hdiv.congr' _ (Filter.Eventually.of_forall fun _ => rfl)
  filter_upwards [hne] with x hx
  field_simp [hx]

end EyringKramer.Time

end
