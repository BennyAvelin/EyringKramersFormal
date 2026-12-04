/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Lib.Calculus.Taylor

import TauCeti.Analysis.Calculus.Taylor.Basic

/-! # Rescaled second-order Taylor remainder

For smooth `f`, `secondOrderRemainder f a t ξ` is jointly smooth in `(t, ξ)` and equals
`(f (a + t • ξ) - taylorValue f a 2 (t • ξ)) / t ^ 2` when `t ≠ 0`. Its scale derivatives
of order `k` are bounded by `C * ‖ξ‖ ^ (k + 2)` along segments in a compact convex set.
The scalar Taylor remainder estimate retains the factorial denominator.
-/

open Set Filter MeasureTheory
open scoped Interval

public section

namespace EyringKramer

/-- Differentiation under the integral of `t ↦ ∫ u in 0..1, w u * h (u * t)`. -/
private lemma hasDerivAt_integral_mul_comp_mul {w h h' : ℝ → ℝ} (hw : Continuous w)
    (hh : ∀ s, HasDerivAt h (h' s) s) (hh' : Continuous h') (t : ℝ) :
    HasDerivAt (fun t => ∫ u in (0 : ℝ)..1, w u * h (u * t))
      (∫ u in (0 : ℝ)..1, w u * u * h' (u * t)) t := by
  have hc : Continuous h := continuous_iff_continuousAt.2 fun s => (hh s).continuousAt
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_closedBall t 1)).exists_bound_of_continuousOn
    (f := fun p : ℝ × ℝ => w p.1 * p.1 * h' (p.1 * p.2)) (by fun_prop)
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (F := fun x u => w u * h (u * x))
    (F' := fun x u => w u * u * h' (u * x)) (x₀ := t) (bound := fun _ => B)
    (Metric.ball_mem_nhds t one_pos)
    (Eventually.of_forall fun x =>
      (by fun_prop : Continuous fun u => w u * h (u * x)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun u => w u * h (u * t)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun u => w u * u * h' (u * t)).aestronglyMeasurable)
    (ae_of_all _ fun u hu x hx => by
      rw [uIoc_of_le zero_le_one] at hu
      exact hB (u, x) ⟨Ioc_subset_Icc_self hu, Metric.ball_subset_closedBall hx⟩)
    intervalIntegrable_const
    (ae_of_all _ fun u _ x _ => by
      have := ((hh (u * x)).comp x ((hasDerivAt_id x).const_mul u)).const_mul (w u)
      exact this.congr_deriv (by ring))
  exact this.2

/-- The scalar finite-order Taylor remainder with the sharp factorial. -/
private lemma abs_sub_taylorValue_le (F : ℝ → ℝ) (L : ℕ) (t₀ t M : ℝ)
    (hF : ∀ s ∈ uIcc t₀ t, ContDiffAt ℝ (L + 1 : ℕ) F s)
    (hM : ∀ s ∈ uIcc t₀ t, |iteratedDeriv (L + 1) F s| ≤ M) :
    |F t - taylorValue F t₀ L (t - t₀)| ≤ M * |t - t₀| ^ (L + 1) / ((L + 1).factorial : ℝ) := by
  simpa only [taylorValue_real_eq, taylor_within_apply, iteratedDerivWithin_univ,
    smul_eq_mul, div_eq_inv_mul, mul_comm, mul_assoc] using
    (TauCeti.abs_sub_taylorWithinEval_le (n := L) (fun s hs => by exact_mod_cast hF s hs)
      (fun s hs => hM s (uIoo_subset_uIcc_self hs)))

/-- For smooth `f`, the rescaled degree-two Taylor remainder is jointly smooth in scale and
direction. Multiplying by the squared scale recovers the unscaled remainder at every
scale. For each `k` the scale derivative of order `k` is bounded by `C * ‖ξ‖ ^ (k + 2)`
whenever `a` and `a + t • ξ` lie in the compact convex set `K`. The theorem also gives
the scalar Taylor remainder bound with factorial denominator from a derivative bound
on the intervening interval. -/
theorem rescaled_taylor_continuation_and_remainder {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (a : EuclideanSpace ℝ (Fin d)) (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K)
    (hconv : Convex ℝ K) (ha : a ∈ K) :
    ContDiff ℝ (⊤ : ℕ∞)
        (fun q : ℝ × EuclideanSpace ℝ (Fin d) => secondOrderRemainder f a q.1 q.2) ∧
      (∀ t : ℝ, ∀ ξ : EuclideanSpace ℝ (Fin d),
        t ^ 2 * secondOrderRemainder f a t ξ = f (a + t • ξ) - taylorValue f a 2 (t • ξ)) ∧
      (∀ k : ℕ, ∃ C > 0, ∀ (ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ), a + t • ξ ∈ K →
        |iteratedDeriv k (fun s => secondOrderRemainder f a s ξ) t| ≤ C * ‖ξ‖ ^ (k + 2)) ∧
      (∀ (F : ℝ → ℝ) (L : ℕ) (t₀ t M : ℝ),
        (∀ s ∈ uIcc t₀ t, ContDiffAt ℝ (L + 1 : ℕ) F s) →
        (∀ s ∈ uIcc t₀ t, |iteratedDeriv (L + 1) F s| ≤ M) →
        |F t - taylorValue F t₀ L (t - t₀)| ≤
          M * |t - t₀| ^ (L + 1) / ((L + 1).factorial : ℝ)) := by
  have hle : ∀ m : ℕ, (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun m => by
    exact_mod_cast le_top
  have hlt : ∀ m : ℕ, (m : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞) := fun m => by
    exact_mod_cast ENat.natCast_lt_top m
  have hcont : ∀ m : ℕ, Continuous (iteratedFDeriv ℝ m f) := fun m =>
    hf.continuous_iteratedFDeriv (hle m)
  -- the derivative along a line of a directional iterated derivative
  have hderiv : ∀ (ξ : EuclideanSpace ℝ (Fin d)) (m : ℕ) (s : ℝ),
      HasDerivAt (fun s : ℝ => iteratedFDeriv ℝ m f (a + s • ξ) (fun _ => ξ))
        (iteratedFDeriv ℝ (m + 1) f (a + s • ξ) (fun _ => ξ)) s := by
    intro ξ m s
    have hd : Differentiable ℝ (iteratedFDeriv ℝ m f) := hf.differentiable_iteratedFDeriv (hlt m)
    have h1 : DifferentiableAt ℝ
        (fun s : ℝ => iteratedFDeriv ℝ m f (a + s • ξ) (fun _ => ξ)) s := by fun_prop
    rw [← (hf.contDiffAt.of_le (by exact_mod_cast hle (m + 1))).deriv_fderiv_add_smul]
    exact h1.hasDerivAt
  have hcontm : ∀ (ξ : EuclideanSpace ℝ (Fin d)) (m : ℕ),
      Continuous (fun s : ℝ => iteratedFDeriv ℝ m f (a + s • ξ) (fun _ => ξ)) := fun ξ m =>
    continuous_iff_continuousAt.2 fun s => (hderiv ξ m s).continuousAt
  refine ⟨?_, ?_, ?_, abs_sub_taylorValue_le⟩
  · -- joint smoothness by smoothness of a parametric integral
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (fderiv ℝ f)) :=
      (contDiff_infty_iff_fderiv.1 (contDiff_infty_iff_fderiv.1 hf).2).2
    have hD2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        iteratedFDeriv ℝ 2 f p.1 (fun _ => p.2)) := by
      simp_rw [iteratedFDeriv_two_apply]
      exact ((h2.comp contDiff_fst).clm_apply contDiff_snd).clm_apply contDiff_snd
    have e1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ =>
        (a + (p.2 * p.1.1) • p.1.2, p.1.2)) := by fun_prop
    have e2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ =>
        (a, p.1.2)) := by fun_prop
    have hI : ContDiff ℝ (⊤ : ℕ∞) (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × ℝ => (1 - p.2) *
        (iteratedFDeriv ℝ 2 f (a + (p.2 * p.1.1) • p.1.2) (fun _ => p.1.2) -
          iteratedFDeriv ℝ 2 f a (fun _ => p.1.2))) :=
      (contDiff_const.sub contDiff_snd).mul ((hD2.comp e1).sub (hD2.comp e2))
    exact hI.parametric_intervalIntegral
  · -- the integral Taylor formula of order two, divided by `t ^ 2`
    intro t ξ
    have key := map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := a) (y := t • ξ)
      (n := 1) (fun u _ => hf.contDiffAt.of_le (by exact_mod_cast hle 2))
    have hsc : ∀ x, iteratedFDeriv ℝ 2 f x (fun _ => t • ξ) =
        t ^ 2 * iteratedFDeriv ℝ 2 f x (fun _ => ξ) := by
      intro x
      have := (iteratedFDeriv ℝ 2 f x).map_smul_univ (fun _ => t) (fun _ => ξ)
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using this
    have htv : taylorValue f a 2 (t • ξ) = ∑ k ∈ Finset.range (1 + 1),
        ((k.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ k f a (fun _ => t • ξ) +
        iteratedFDeriv ℝ 2 f a (fun _ => t • ξ) / 2 := by
      unfold taylorValue
      rw [Finset.sum_range_succ]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [smul_eq_mul, div_eq_inv_mul]
    set D : ℝ → ℝ := fun u => iteratedFDeriv ℝ 2 f (a + (u * t) • ξ) (fun _ => ξ) with hD
    have hDc : Continuous D := (hcontm ξ 2).comp (continuous_id.mul continuous_const)
    have hhalf : ∫ u in (0 : ℝ)..1, (1 - u) = 1 / 2 := by
      rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => u) 1]
      norm_num [integral_id]
    have hI1 : ∫ u in (0 : ℝ)..1, (1 - u) * (D u - iteratedFDeriv ℝ 2 f a (fun _ => ξ)) =
        (∫ u in (0 : ℝ)..1, (1 - u) * D u) - iteratedFDeriv ℝ 2 f a (fun _ => ξ) / 2 := by
      simp_rw [mul_sub]
      rw [intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun u : ℝ => (1 - u) * D u).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun u : ℝ =>
            (1 - u) * iteratedFDeriv ℝ 2 f a (fun _ => ξ)).intervalIntegrable _ _),
        intervalIntegral.integral_mul_const, hhalf]
      ring
    have hI2 : ∫ u in (0 : ℝ)..1,
        (1 - u) ^ 1 • iteratedFDeriv ℝ (1 + 1) f (a + u • t • ξ) (fun _ => t • ξ) =
        t ^ 2 * ∫ u in (0 : ℝ)..1, (1 - u) * D u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [hD, smul_eq_mul, pow_one, smul_smul]
      rw [hsc]
      ring
    have hR : secondOrderRemainder f a t ξ =
        ∫ u in (0 : ℝ)..1, (1 - u) * (D u - iteratedFDeriv ℝ 2 f a (fun _ => ξ)) := rfl
    rw [htv, key, hI2, hsc a, hR, hI1]
    simp only [Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
    ring
  · -- derivative bounds along segments in `K`
    have hB : ∀ m : ℕ, ∃ B, 0 ≤ B ∧ ∀ x ∈ K, ‖iteratedFDeriv ℝ m f x‖ ≤ B := fun m => by
      obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hcont m).continuousOn
      exact ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩
    have happ : ∀ (m : ℕ) (x ξ : EuclideanSpace ℝ (Fin d)),
        |iteratedFDeriv ℝ m f x (fun _ => ξ)| ≤ ‖iteratedFDeriv ℝ m f x‖ * ‖ξ‖ ^ m := by
      intro m x ξ
      have := (iteratedFDeriv ℝ m f x).le_opNorm (fun _ => ξ)
      simpa only [ge_iff_le, Real.norm_eq_abs, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] using this
    have hseg : ∀ (ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ), a + t • ξ ∈ K →
        ∀ u ∈ Icc (0 : ℝ) 1, a + (u * t) • ξ ∈ K := by
      intro ξ t h u hu
      have := hconv.add_smul_sub_mem ha h hu
      simpa only [add_sub_cancel_left, smul_smul] using this
    have hu01 : ∀ u ∈ Ι (0 : ℝ) 1, u ∈ Icc (0 : ℝ) 1 := fun u hu => by
      rw [uIoc_of_le zero_le_one] at hu
      exact Ioc_subset_Icc_self hu
    -- `G ξ m` is the `(m + 1)`-st `t`-derivative of the remainder
    let G : EuclideanSpace ℝ (Fin d) → ℕ → ℝ → ℝ := fun ξ m t =>
      ∫ u in (0 : ℝ)..1, ((1 - u) * u ^ (m + 1)) *
        iteratedFDeriv ℝ (m + 3) f (a + (u * t) • ξ) (fun _ => ξ)
    have hGd : ∀ ξ m t, HasDerivAt (G ξ m) (G ξ (m + 1) t) t := by
      intro ξ m t
      have := hasDerivAt_integral_mul_comp_mul (w := fun u => (1 - u) * u ^ (m + 1))
        (h := fun s => iteratedFDeriv ℝ (m + 3) f (a + s • ξ) (fun _ => ξ))
        (h' := fun s => iteratedFDeriv ℝ (m + 1 + 3) f (a + s • ξ) (fun _ => ξ))
        (by fun_prop) (fun s => hderiv ξ (m + 3) s) (hcontm ξ (m + 1 + 3)) t
      exact this.congr_deriv (intervalIntegral.integral_congr fun u _ => by ring)
    have hRd : ∀ ξ t, HasDerivAt (fun s => secondOrderRemainder f a s ξ) (G ξ 0 t) t := by
      intro ξ t
      have := hasDerivAt_integral_mul_comp_mul (w := fun u => 1 - u)
        (h := fun s => iteratedFDeriv ℝ 2 f (a + s • ξ) (fun _ => ξ) -
          iteratedFDeriv ℝ 2 f a (fun _ => ξ))
        (h' := fun s => iteratedFDeriv ℝ (0 + 3) f (a + s • ξ) (fun _ => ξ))
        (by fun_prop) (fun s => (hderiv ξ 2 s).sub_const _) (hcontm ξ (0 + 3)) t
      exact this.congr_deriv
        (intervalIntegral.integral_congr fun u _ => by simp only [zero_add, pow_one])
    have hiter : ∀ ξ (j m : ℕ), iteratedDeriv j (G ξ m) = G ξ (m + j) := by
      intro ξ j
      induction j with
      | zero => intro m; simp only [iteratedDeriv_zero, add_zero]
      | succ j ih =>
        intro m
        rw [iteratedDeriv_succ', show deriv (G ξ m) = G ξ (m + 1) from
          funext fun t => (hGd ξ m t).deriv, ih, Nat.add_right_comm, Nat.add_assoc]
    intro k
    rcases k with _ | k
    · obtain ⟨B, hB0, hB⟩ := hB 2
      refine ⟨2 * B + 1, by positivity, fun ξ t ht => ?_⟩
      rw [iteratedDeriv_zero]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
        (C := (2 * B + 1) * ‖ξ‖ ^ (0 + 2))
        (f := fun u => (1 - u) * (iteratedFDeriv ℝ 2 f (a + (u * t) • ξ) (fun _ => ξ) -
          iteratedFDeriv ℝ 2 f a (fun _ => ξ))) (fun u hu => by
          have hu' := hu01 u hu
          have h1 : |1 - u| ≤ 1 := by
            rw [abs_le]; constructor <;> linarith [hu'.1, hu'.2]
          have h2 := (happ 2 _ ξ).trans
            (mul_le_mul_of_nonneg_right (hB _ (hseg ξ t ht u hu')) (by positivity))
          have h3 := (happ 2 a ξ).trans
            (mul_le_mul_of_nonneg_right (hB _ ha) (by positivity))
          have h4 := (abs_sub _ _).trans (add_le_add h2 h3)
          rw [Real.norm_eq_abs, abs_mul]
          calc |1 - u| * |iteratedFDeriv ℝ 2 f (a + (u * t) • ξ) (fun _ => ξ) -
                iteratedFDeriv ℝ 2 f a (fun _ => ξ)|
              ≤ 1 * (B * ‖ξ‖ ^ 2 + B * ‖ξ‖ ^ 2) :=
                mul_le_mul h1 h4 (abs_nonneg _) zero_le_one
            _ ≤ (2 * B + 1) * ‖ξ‖ ^ (0 + 2) := by
                rw [zero_add]; nlinarith [pow_nonneg (norm_nonneg ξ) 2])
      simpa only [secondOrderRemainder, zero_add, ge_iff_le, Real.norm_eq_abs, sub_zero, abs_one,
        mul_one] using this
    · obtain ⟨B, hB0, hB⟩ := hB (k + 3)
      refine ⟨B + 1, by positivity, fun ξ t ht => ?_⟩
      rw [iteratedDeriv_succ', show deriv (fun s => secondOrderRemainder f a s ξ) = G ξ 0 from
        funext fun t => (hRd ξ t).deriv, hiter, zero_add]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
        (C := (B + 1) * ‖ξ‖ ^ (k + 1 + 2))
        (f := fun u => ((1 - u) * u ^ (k + 1)) *
          iteratedFDeriv ℝ (k + 3) f (a + (u * t) • ξ) (fun _ => ξ)) (fun u hu => by
          have hu' := hu01 u hu
          have h1 : |(1 - u) * u ^ (k + 1)| ≤ 1 := by
            rw [abs_of_nonneg (mul_nonneg (by linarith [hu'.2]) (pow_nonneg hu'.1 _))]
            calc (1 - u) * u ^ (k + 1) ≤ 1 * 1 :=
                  mul_le_mul (by linarith [hu'.1]) (pow_le_one₀ hu'.1 hu'.2)
                    (pow_nonneg hu'.1 _) zero_le_one
              _ = 1 := one_mul 1
          have h2 := (happ (k + 3) _ ξ).trans
            (mul_le_mul_of_nonneg_right (hB _ (hseg ξ t ht u hu')) (by positivity))
          rw [Real.norm_eq_abs, abs_mul]
          calc |(1 - u) * u ^ (k + 1)| *
                |iteratedFDeriv ℝ (k + 3) f (a + (u * t) • ξ) (fun _ => ξ)|
              ≤ 1 * (B * ‖ξ‖ ^ (k + 3)) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ ≤ (B + 1) * ‖ξ‖ ^ (k + 1 + 2) := by
                rw [one_mul, show k + 1 + 2 = k + 3 by ring]
                nlinarith [pow_nonneg (norm_nonneg ξ) (k + 3)])
      simpa only [ge_iff_le, Real.norm_eq_abs, sub_zero, abs_one, mul_one] using this

end EyringKramer

end
