/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Lib.Calculus.Taylor

/-! # Finite-order Taylor remainder bounds

`finite_taylor_bound_and_lagrange` gives a finite-order Taylor remainder bound on compact
subsets of an open set of `C^{N+1}` smoothness. It also gives the scalar Lagrange remainder.
-/

public section

open Set

namespace EyringKramer

/-- Remainder bound on a closed ball inside the open set of smoothness. -/
private lemma local_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (N : ℕ) (a : E) (r M : ℝ)
    (hf : ∀ z ∈ Metric.closedBall a r, ContDiffAt ℝ (N + 1 : ℕ) f z)
    (hM : ∀ z ∈ Metric.closedBall a r, ‖iteratedFDeriv ℝ (N + 1) f z‖ ≤ M)
    (x : E) (hx : x ∈ Metric.closedBall a r) :
    |f x - taylorValue f a N (x - a)| ≤ M * ‖x - a‖ ^ (N + 1) := by
  set y := x - a with hy
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + t • y ∈ Metric.closedBall a r := by
    intro t ht
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1]
    have : ‖y‖ ≤ r := by rw [hy, ← dist_eq_norm]; exact hx
    nlinarith [ht.2, norm_nonneg y]
  have hr : 0 ≤ r := dist_nonneg.trans (Metric.mem_closedBall.mp hx)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a (Metric.mem_closedBall_self hr))
  have hT := abs_sub_taylorValue_le_of_norm_iteratedFDeriv_le
    (f := f) (a := a) (x := y) (N := N)
    (fun t ht => by exact_mod_cast hf _ (hseg t ht))
    (fun t ht => hM _ (hseg t (Ioo_subset_Icc_self ht)))
  have hxy : a + y = x := by rw [hy]; abel
  rw [hxy] at hT
  exact hT.trans (div_le_self (mul_nonneg hM0 (by positivity))
    (by exact_mod_cast (Nat.factorial_pos (N + 1))))

/-- At a base point `a` of an open set where `f` is `C^{N+1}`, the degree-`N` remainder is
bounded by `C * ‖x - a‖ ^ (N + 1)` on each compact subset. In the scalar case with `a ≠ x`,
`C^{N+1}` regularity along the closed interval gives the Lagrange remainder at some
point strictly between `a` and `x`. -/
theorem finite_taylor_bound_and_lagrange : (∀ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : E → ℝ) (N : ℕ) (Ω : Set E), IsOpen Ω →
    ContDiffOn ℝ (N + 1 : ℕ) f Ω → ∀ (a : E) (K : Set E), a ∈ Ω → IsCompact K → K ⊆ Ω →
    ∃ C > 0, ∀ x ∈ K, |f x - taylorValue f a N (x - a)| ≤ C * ‖x - a‖ ^ (N + 1)) ∧
    (∀ (f : ℝ → ℝ) (N : ℕ) (a x : ℝ), a ≠ x →
    (∀ t ∈ uIcc a x, ContDiffAt ℝ (N + 1 : ℕ) f t) → ∃ c ∈ uIoo a x,
    f x - taylorValue f a N (x - a) =
      iteratedDeriv (N + 1) f c * (x - a) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro E _ _ _ f N Ω hΩ hf a K ha hK hKΩ
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ a ha
    set r' := r / 2 with hr'
    have hr'0 : 0 < r' := by positivity
    have hcball : Metric.closedBall a r' ⊆ Ω :=
      (Metric.closedBall_subset_ball (by linarith)).trans hball
    have hfat : ∀ z ∈ Ω, ContDiffAt ℝ (N + 1 : ℕ) f z :=
      fun z hz => hf.contDiffAt (hΩ.mem_nhds hz)
    -- Bound on the `(N+1)`-st derivative over the closed ball.
    have hcont : ContinuousOn (fun z => iteratedFDeriv ℝ (N + 1) f z)
        (Metric.closedBall a r') := by
      intro z hz
      exact ((hfat z (hcball hz)).continuousAt_iteratedFDeriv
        (by exact_mod_cast le_rfl)).continuousWithinAt
    obtain ⟨M, hM⟩ := (isCompact_closedBall a r').exists_bound_of_continuousOn hcont
    -- Bound on the remainder over `K`.
    have hRcont : ContinuousOn (fun x => f x - taylorValue f a N (x - a)) K := by
      refine ContinuousOn.sub ((hf.continuousOn).mono hKΩ) ?_
      apply Continuous.continuousOn
      unfold taylorValue
      refine continuous_finsetSum _ fun j _ => ?_
      refine Continuous.div_const ?_ _
      exact (iteratedFDeriv ℝ j f a).cont.comp (continuous_pi fun _ =>
        continuous_id.sub continuous_const)
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hRcont
    refine ⟨|M| + |B| / r' ^ (N + 1) + 1, by positivity, fun x hx => ?_⟩
    have hpow : 0 ≤ ‖x - a‖ ^ (N + 1) := by positivity
    by_cases hxr : ‖x - a‖ ≤ r'
    · have hxb : x ∈ Metric.closedBall a r' := by
        rwa [Metric.mem_closedBall, dist_eq_norm]
      have := local_bound f N a r' |M| (fun z hz => hfat z (hcball hz))
        (fun z hz => (hM z hz).trans (le_abs_self M)) x hxb
      refine this.trans (mul_le_mul_of_nonneg_right ?_ hpow)
      have : 0 ≤ |B| / r' ^ (N + 1) := by positivity
      linarith
    · push Not at hxr
      have hRB : |f x - taylorValue f a N (x - a)| ≤ |B| :=
        (by simpa only [Real.norm_eq_abs] using hB x hx : _ ≤ B).trans (le_abs_self B)
      have hrpow : r' ^ (N + 1) ≤ ‖x - a‖ ^ (N + 1) :=
        pow_le_pow_left₀ hr'0.le hxr.le _
      have hrpos : 0 < r' ^ (N + 1) := by positivity
      have key : |B| ≤ |B| / r' ^ (N + 1) * ‖x - a‖ ^ (N + 1) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hrpos]
        exact mul_le_mul_of_nonneg_left hrpow (abs_nonneg B)
      refine hRB.trans (key.trans (mul_le_mul_of_nonneg_right ?_ hpow))
      have : 0 ≤ |M| := abs_nonneg M
      linarith
  · intro f N a x hax hf
    have hu : UniqueDiffOn ℝ (uIcc a x) := uniqueDiffOn_uIcc hax
    have hfon : ContDiffOn ℝ (N + 1 : ℕ) f (uIcc a x) :=
      fun t ht => (hf t ht).contDiffWithinAt
    obtain ⟨c, hc, hceq⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv hax (by exact_mod_cast hfon)
    refine ⟨c, hc, ?_⟩
    rw [← hceq, taylorValue_real_eq, taylor_within_apply]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkN : (k : ℕ∞) ≤ ((N + 1 : ℕ) : ℕ∞) := by
      have := Finset.mem_range.mp hk
      exact_mod_cast (by omega : k ≤ N + 1)
    rw [iteratedDerivWithin_eq_iteratedDeriv hu
      ((hf a left_mem_uIcc).of_le (by exact_mod_cast hkN)) left_mem_uIcc, smul_eq_mul]
    ring

end EyringKramer

end
