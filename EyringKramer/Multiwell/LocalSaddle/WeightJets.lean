/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.LocalSaddle.ProfileDefs
import EyringKramer.Multiwell.LocalSaddle.JetIdentities
import EyringKramer.Lib.Calculus.RescaledTaylor
import EyringKramer.Lib.Calculus.SmoothTaylor
import EyringKramer.Time.MinimumWeights
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.Taylor.Integral

/-! # Taylor coefficients of the normalized weight at a critical point

The finite-jet calculation generalizes the private minimum-weight calculation in
`EyringKramer/Time/MinimumWeight.lean` to an arbitrary smooth function and critical point.
-/

public section

open MvPolynomial Set
open scoped ContDiff

namespace EyringKramer.Multiwell.LocalSaddle

private theorem weight_exponent_coefficient {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (a : EuclideanSpace ℝ (Fin d)) (hc : fderiv ℝ u a = 0)
    (ξ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (hn : 0 < n) :
    iteratedDeriv n (fun t => weightExponent u a t ξ) 0 / (n.factorial : ℝ) =
      -eval (WithLp.ofLp ξ) (jet u hu a (n + 2)) := by
  let R := fun t => secondOrderRemainder u a t ξ
  let U := fun t : ℝ => u (a + t • ξ)
  let q := quadraticTerm u a ξ
  obtain ⟨hs, hid, -⟩ :=
    rescaled_taylor_continuation_and_remainder u hu a {a}
      isCompact_singleton (convex_singleton a) (mem_singleton a)
  have hpair : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (t, ξ)) :=
    contDiff_id.prodMk contDiff_const
  have hR := hs.comp hpair
  dsimp only [Function.comp_def] at hR
  change ContDiff ℝ (⊤ : ℕ∞) R at hR
  have hpath : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => a + t • ξ) := by fun_prop
  have hU : ContDiff ℝ (⊤ : ℕ∞) U := hu.fun_comp hpath
  have htaylor (t : ℝ) : taylorValue u a 2 (t • ξ) = u a + q * t ^ 2 := by
    have hscale := (iteratedFDeriv ℝ 2 u a).map_smul_univ (fun _ => t) (fun _ => ξ)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hscale
    simp only [taylorValue, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, hc, zero_apply, hscale]
    norm_num only [Nat.factorial, Nat.cast_one, Nat.cast_ofNat, div_one, zero_div,
      add_zero]
    dsimp only [q, quadraticTerm]
    ring
  have hid' : (fun t => t ^ 2 * R t) = fun t => U t - u a - q * t ^ 2 := by
    funext t
    rw [← sub_add_eq_sub_sub, ← htaylor]
    exact hid t ξ
  have hshift :
      iteratedDeriv (2 + n) (fun t => t ^ 2 * R t) 0 / ((2 + n).factorial : ℝ) =
        iteratedDeriv n R 0 / (n.factorial : ℝ) := by
    have hRn : ContDiffAt ℝ (↑(2 + n) : ℕ∞ω) R 0 := hR.contDiffAt.of_le (by simp)
    simpa only [sub_zero, smul_eq_mul, ← div_eq_inv_mul] using
      TauCeti.inv_factorial_smul_iteratedDeriv_pow_sub_smul 2 n hRn
  have h₀ : 2 + n ≠ 0 := by omega
  have h₂ : 2 + n ≠ 2 := by omega
  have hq : ContDiffAt ℝ (↑(2 + n) : ℕ∞ω) (fun t : ℝ => q * t ^ 2) 0 := by fun_prop
  have hUt : ContDiffAt ℝ (↑(2 + n) : ℕ∞ω) U 0 := hU.contDiffAt.of_le (by simp)
  have hconst : ContDiffAt ℝ (↑(2 + n) : ℕ∞ω) (fun _ : ℝ => u a) 0 := contDiffAt_const
  rw [hid', iteratedDeriv_fun_sub (hUt.sub hconst) hq, iteratedDeriv_fun_sub hUt hconst,
    iteratedDeriv_const_mul_field q (fun t : ℝ => t ^ 2), iteratedDeriv_const,
    ite_eq_right h₀, sub_zero, iteratedDeriv_fun_pow_zero, ite_eq_right h₂,
    Nat.cast_zero, mul_zero, sub_zero] at hshift
  have hline : iteratedDeriv (2 + n) U 0 =
      iteratedFDeriv ℝ (2 + n) u a (fun _ => ξ) := by
    have hd : ContDiffAt ℝ (↑(2 + n) : ℕ∞ω) u (a + (0 : ℝ) • ξ) :=
      hu.contDiffAt.of_le (by simp)
    simpa only [zero_smul, add_zero] using hd.iteratedDeriv_comp_add_smul
  rw [hline] at hshift
  change iteratedDeriv n (fun t => -R t) 0 / (n.factorial : ℝ) = _
  rw [iteratedDeriv_fun_neg, neg_div, ← hshift, eval_jet u hu a ξ,
    show n + 2 = 2 + n from Nat.add_comm _ _]

/-- The normalized parameter derivatives at zero are the evaluated formal weight polynomials. -/
theorem normalized_weight_coefficient {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (a : EuclideanSpace ℝ (Fin d)) (hc : fderiv ℝ u a = 0)
    (j : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    iteratedDeriv j (fun t => normalizedWeight u a t ξ) 0 / (j.factorial : ℝ) =
      eval (WithLp.ofLp ξ) (weightPoly (jet u hu a) j) := by
  by_cases hj : j = 0
  · subst j
    rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      (weight_polynomial_formula (jet u hu a)).1, map_one]
    simp only [normalizedWeight, weightExponent, secondOrderRemainder, mul_zero, zero_smul,
      add_zero, sub_self, intervalIntegral.integral_zero, neg_zero, Real.exp_zero]
  let p := fun l => eval (WithLp.ofLp ξ) (jet u hu a l)
  let F := fun t => weightExponent u a t ξ
  have hs := (rescaled_taylor_continuation_and_remainder u hu a {a}
    isCompact_singleton (convex_singleton a) (mem_singleton a)).1
  have hpair : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (t, ξ)) :=
    contDiff_id.prodMk contDiff_const
  have hF := (hs.comp hpair).neg
  change ContDiff ℝ (⊤ : ℕ∞) F at hF
  have hF₀ : F 0 = 0 := by
    simp only [F, weightExponent, secondOrderRemainder, mul_zero, zero_smul, add_zero,
      sub_self, intervalIntegral.integral_zero, neg_zero]
  have hcoeff (n : ℕ) (hn : 0 < n) :
      iteratedDeriv n F 0 / (n.factorial : ℝ) = -p (n + 2) :=
    weight_exponent_coefficient u hu a hc ξ n hn
  rw [EyringKramer.Time.eval_weightPoly]
  change iteratedDeriv j (Real.exp ∘ F) 0 / (j.factorial : ℝ) = _
  -- Use an analytic polynomial with the same finite jet as the smooth exponent.
  let G : ℝ → ℝ := -(∑ l ∈ Finset.Icc 1 j, (fun t : ℝ => p (l + 2) * t ^ l))
  have hterms (l : ℕ) : AnalyticAt ℝ (fun t : ℝ => p (l + 2) * t ^ l) 0 :=
    analyticAt_const.mul (analyticAt_id.pow l)
  have hG : AnalyticAt ℝ G 0 :=
    (Finset.analyticAt_sum _ fun l _ => hterms l).neg
  have hGb : TauCeti.taylorSeries G 0 =
      -∑ l ∈ Finset.Icc 1 j, PowerSeries.monomial l (p (l + 2)) := by
    dsimp only [G]
    rw [TauCeti.taylorSeries_neg, TauCeti.taylorSeries_sum _ fun l _ => hterms l]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    change TauCeti.taylorSeries ((fun _ : ℝ => p (l + 2)) * (id ^ l)) 0 = _
    have hidSeries : TauCeti.taylorSeries (id : ℝ → ℝ) 0 = PowerSeries.X :=
      TauCeti.taylorSeries_id
    rw [TauCeti.taylorSeries_mul analyticAt_const (analyticAt_id.pow l),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_pow analyticAt_id, hidSeries,
      ← PowerSeries.monomial_eq_C_mul_X_pow]
  have hb (n : ℕ) : PowerSeries.coeff n (TauCeti.taylorSeries G 0) =
      if n ∈ Finset.Icc 1 j then -p (n + 2) else 0 := by
    simp only [hGb, map_neg, map_sum, PowerSeries.coeff_monomial, Finset.sum_ite_eq, neg_ite,
      neg_zero]
  have hG₀ : G 0 = 0 := by
    simpa only [hG.coeff_taylorSeries_eq_iteratedDeriv_div, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one] using
      (hb 0).trans (ite_eq_right (by simp))
  have hagree (n : ℕ) (hn : 0 < n) (hnj : n ≤ j) :
      iteratedDeriv n F 0 = iteratedDeriv n G 0 := by
    apply (div_left_inj₀ (by positivity : (n.factorial : ℝ) ≠ 0)).mp
    rw [hcoeff n hn, ← hG.coeff_taylorSeries_eq_iteratedDeriv_div, hb,
      ite_eq_left (Finset.mem_Icc.mpr ⟨hn, hnj⟩)]
  have he : AnalyticAt ℝ Real.exp 0 := analyticAt_rexp
  have hexp : TauCeti.taylorSeries Real.exp 0 = PowerSeries.exp ℝ := by
    ext n
    rw [he.coeff_taylorSeries_eq_iteratedDeriv_div, PowerSeries.coeff_exp]
    have h := congrFun (iteratedDeriv_exp_const_mul n (1 : ℝ)) 0
    simp only [one_mul, one_pow, Real.exp_zero, mul_one] at h
    rw [h, map_div₀, map_one, map_natCast]
  have hcomp :
      iteratedDeriv j (Real.exp ∘ F) 0 = iteratedDeriv j (Real.exp ∘ G) 0 := by
    have hFj : ContDiffAt ℝ j F 0 := hF.contDiffAt.of_le (by simp)
    have hGj : ContDiffAt ℝ j G 0 := hG.contDiffAt
    rw [iteratedDeriv_comp_eq_sum_orderedFinpartition Real.contDiff_exp.contDiffAt hFj le_rfl,
      iteratedDeriv_comp_eq_sum_orderedFinpartition Real.contDiff_exp.contDiffAt hGj le_rfl,
      hF₀, hG₀]
    refine Finset.sum_congr rfl fun c _ =>
      congrArg (fun x => iteratedDeriv c.length Real.exp 0 * x) ?_
    exact Finset.prod_congr rfl fun i _ =>
      hagree _ (c.partSize_pos _) (c.partSize_le _)
  have heG : AnalyticAt ℝ Real.exp (G 0) := by rw [hG₀]; exact he
  rw [hcomp, ← (heG.comp hG).coeff_taylorSeries_eq_iteratedDeriv_div,
    TauCeti.taylorSeries_comp heG hG, hG₀, hGb, hexp, map_zero, sub_zero]

end EyringKramer.Multiwell.LocalSaddle
