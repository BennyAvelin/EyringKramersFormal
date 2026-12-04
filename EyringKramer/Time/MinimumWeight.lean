/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Time.Objects
public import EyringKramer.Frozen.Defs.WeightPoly
public import EyringKramer.Frozen.Defs.Jet
import EyringKramer.Time.MinimumWeights
import EyringKramer.Time.MinimumTaylor
import EyringKramer.Time.Precisions
import EyringKramer.Time.GaussianMoments
import EyringKramer.Lib.Calculus.RescaledTaylor
import EyringKramer.Lib.Calculus.SmoothTaylor
import EyringKramer.Lib.Gaussian.Normalization
import EyringKramer.Setting.Assumptions
import EyringKramer.Setting.SaddleTaylor
import TauCeti.Analysis.Analytic.TaylorSeries
import TauCeti.Analysis.Calculus.IteratedDeriv.Leibniz
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.Deriv

/-!
# Taylor expansion of the minimum Gibbs weight

Identify the Taylor coefficients of `minimumWeight` with the evaluated weight polynomials.
After truncation through degree `2 * M + 1`, bound the Gaussian-weighted absolute
remainder integral on a rescaled ball by a constant times `δ ^ (2 * M + 2)`.
-/

noncomputable section

open MeasureTheory Set Matrix MvPolynomial
open scoped ContDiff ENNReal

namespace EyringKramer.Time

variable {d : ℕ}

/-- The quadratic Taylor polynomial is the minimum value plus the Hessian form scaled by `t²`. -/
public theorem minimum_taylorValue_two (V : EKPotential d) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    taylorValue V.U V.mA 2 (t • ξ) =
      V.U V.mA + t ^ 2 * quadraticPhase (hessianMatrix V.U V.isEKPotential.smooth V.mA) ξ := by
  have hcrit : fderiv ℝ V.U V.mA = 0 :=
    ((potential_assumptions V).fderiv_eq_zero_iff V.mA).2 (Or.inl rfl)
  let D := fderiv ℝ (fderiv ℝ V.U) V.mA
  have hD : D ξ ξ =
      WithLp.ofLp ξ ⬝ᵥ hessianMatrix V.U V.isEKPotential.smooth V.mA *ᵥ WithLp.ofLp ξ :=
    fderiv_fderiv_apply_eq_dotProduct_hessianMatrix V.U V.isEKPotential.smooth V.mA ξ ξ
  have hphase : quadraticPhase (hessianMatrix V.U V.isEKPotential.smooth V.mA) ξ =
      D ξ ξ / 2 := by
    rw [hD, quadraticPhase_eq_dotProduct]
  have hscale := (iteratedFDeriv ℝ 2 V.U V.mA).map_smul_univ (fun _ => t) (fun _ => ξ)
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply] at hscale
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hscale
  simp only [taylorValue, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply,
    hcrit, zero_apply, hscale, hphase]
  norm_num [D, Nat.factorial]
  ring

private theorem minimum_exponent_coefficient (V : EKPotential d)
    (ξ : EuclideanSpace ℝ (Fin d)) (n : ℕ) (hn : 0 < n) :
    iteratedDeriv n (fun t => -secondOrderRemainder V.U V.mA t ξ) 0 / (n.factorial : ℝ) =
      -eval (WithLp.ofLp ξ) (jet V.U V.isEKPotential.smooth V.mA (n + 2)) := by
  let R := fun t => secondOrderRemainder V.U V.mA t ξ
  let U := fun t : ℝ => V.U (V.mA + t • ξ)
  let q := quadraticPhase (hessianMatrix V.U V.isEKPotential.smooth V.mA) ξ
  obtain ⟨hs, hid, -⟩ :=
    rescaled_taylor_continuation_and_remainder V.U V.isEKPotential.smooth V.mA _
      (isCompact_closedBall V.mA (1 : ℝ)) (convex_closedBall _ _)
      (Metric.mem_closedBall_self one_pos.le)
  have hpair : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (t, ξ)) :=
    contDiff_id.prodMk contDiff_const
  have hR := hs.comp hpair
  dsimp only [Function.comp_def] at hR
  change ContDiff ℝ (⊤ : ℕ∞) R at hR
  have hpath : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => V.mA + t • ξ) := by fun_prop
  have hU : ContDiff ℝ (⊤ : ℕ∞) U := V.isEKPotential.smooth.fun_comp hpath
  have hid' : (fun t => t ^ 2 * R t) = fun t => U t - V.U V.mA - q * t ^ 2 := by
    funext t
    rw [mul_comm q, ← sub_add_eq_sub_sub, ← minimum_taylorValue_two]
    exact hid t ξ
  -- Multiplication by `t ^ 2` shifts every coefficient up by two.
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
  have hc : ContDiffAt ℝ (↑(2 + n) : ℕ∞ω) (fun _ : ℝ => V.U V.mA) 0 :=
    contDiffAt_const
  have hUc : ContDiffAt ℝ (↑(2 + n) : ℕ∞ω) (fun t => U t - V.U V.mA) 0 := hUt.sub hc
  rw [hid', iteratedDeriv_fun_sub hUc hq, iteratedDeriv_fun_sub hUt hc,
    iteratedDeriv_const_mul_field q (fun t : ℝ => t ^ 2), iteratedDeriv_const,
    ite_eq_right h₀, sub_zero, iteratedDeriv_fun_pow_zero, ite_eq_right h₂,
    Nat.cast_zero, mul_zero, sub_zero] at hshift
  have hline : iteratedDeriv (2 + n) U 0 =
      iteratedFDeriv ℝ (2 + n) V.U V.mA (fun _ => ξ) := by
    have hd : ContDiffAt ℝ (↑(2 + n) : ℕ∞ω) V.U (V.mA + (0 : ℝ) • ξ) :=
      V.isEKPotential.smooth.contDiffAt.of_le (by simp)
    simpa only [zero_smul, add_zero] using hd.iteratedDeriv_comp_add_smul
  rw [hline] at hshift
  -- Subtract consecutive Taylor sums to isolate the jet evaluation.
  let p := fun l => eval (WithLp.ofLp ξ) (jet V.U V.isEKPotential.smooth V.mA l)
  have hjet (k : ℕ) : taylorValue V.U V.mA k ξ = ∑ l ∈ Finset.range (k + 1), p l :=
    (smooth_taylor_jet_integral_remainder V.U V.isEKPotential.smooth V.mA k
      ∅ isCompact_empty).1 ξ
  have htop := hjet (1 + n + 1)
  simp only [taylorValue, Finset.sum_range_succ _ (1 + n + 1)] at htop
  have hprev := hjet (1 + n)
  unfold taylorValue at hprev
  rw [hprev, add_right_inj] at htop
  change iteratedDeriv n (fun t => -R t) 0 / (n.factorial : ℝ) = -p (n + 2)
  rw [iteratedDeriv_fun_neg, neg_div, ← hshift,
    show 2 + n = 1 + n + 1 by omega, htop, show 1 + n + 1 = n + 2 by omega]

/-- Finite derivatives of a smooth exponent can be computed using its analytic truncation. -/
private theorem exp_coefficient_of_finite_jet {F : ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F)
    (hF₀ : F 0 = 0) (p : ℕ → ℝ) (j : ℕ)
    (hcoeff : ∀ n : ℕ, 0 < n → n ≤ j →
      iteratedDeriv n F 0 / (n.factorial : ℝ) = -p (n + 2)) :
    iteratedDeriv j (Real.exp ∘ F) 0 / (j.factorial : ℝ) =
      PowerSeries.coeff j ((PowerSeries.exp ℝ).subst
        (-∑ l ∈ Finset.Icc 1 j, PowerSeries.monomial l (p (l + 2)))) := by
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
    rw [hcoeff n hn hnj, ← hG.coeff_taylorSeries_eq_iteratedDeriv_div, hb,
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

private theorem minimum_weight_coefficient (V : EKPotential d) (j : ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    iteratedDeriv j (fun t => minimumWeight V t ξ) 0 / (j.factorial : ℝ) =
      eval (WithLp.ofLp ξ) (weightPoly (jet V.U V.isEKPotential.smooth V.mA) j) := by
  let P := jet V.U V.isEKPotential.smooth V.mA
  let p := fun l => eval (WithLp.ofLp ξ) (P l)
  let F := fun t => -secondOrderRemainder V.U V.mA t ξ
  have hs := (rescaled_taylor_continuation_and_remainder V.U V.isEKPotential.smooth V.mA _
    (isCompact_closedBall V.mA (1 : ℝ)) (convex_closedBall _ _)
      (Metric.mem_closedBall_self one_pos.le)).1
  have hF : ContDiff ℝ (⊤ : ℕ∞) F := (hs.comp (contDiff_id.prodMk contDiff_const)).neg
  have hF₀ : F 0 = 0 := by
    simp only [F, secondOrderRemainder, mul_zero, zero_smul, add_zero, sub_self,
      intervalIntegral.integral_zero, neg_zero]
  change iteratedDeriv j (Real.exp ∘ F) 0 / (j.factorial : ℝ) = _
  rw [exp_coefficient_of_finite_jet hF hF₀ p j
    (fun n hn _ => minimum_exponent_coefficient V ξ n hn)]
  rw [eval_weightPoly]

/-- The continued minimum weight has the prescribed Taylor coefficients. Its absolute Taylor
remainder, multiplied by the quadratic density, is integrable with a uniform bound. -/
public theorem minimum_weight_integrated_remainder (V : EKPotential d) (M : ℕ) :
    (∀ j ≤ 2 * M + 1, ∀ ξ : EuclideanSpace ℝ (Fin d),
      iteratedDeriv j (fun t => minimumWeight V t ξ) 0 / (j.factorial : ℝ) =
        eval (WithLp.ofLp ξ) (weightPoly (jet V.U V.isEKPotential.smooth V.mA) j)) ∧
    ∃ r₀ > 0, ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ C > 0, ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) =>
        quadraticDensity (hessianMatrix V.U V.isEKPotential.smooth V.mA) 1 ξ *
          |minimumWeight V δ ξ - ∑ j ∈ Finset.range (2 * M + 2),
            eval (WithLp.ofLp ξ) (weightPoly (jet V.U V.isEKPotential.smooth V.mA) j) * δ ^ j|)
        (Metric.ball 0 (r / δ)) ∧
      (∫ ξ in Metric.ball 0 (r / δ),
        quadraticDensity (hessianMatrix V.U V.isEKPotential.smooth V.mA) 1 ξ *
          |minimumWeight V δ ξ - ∑ j ∈ Finset.range (2 * M + 2),
            eval (WithLp.ofLp ξ) (weightPoly (jet V.U V.isEKPotential.smooth V.mA) j) * δ ^ j|) ≤
        C * δ ^ (2 * M + 2) := by
  classical
  refine ⟨fun j _ ξ => minimum_weight_coefficient V j ξ, ?_⟩
  let H := hessianMatrix V.U V.isEKPotential.smooth V.mA
  let Q := quadraticPhase H
  let R := secondOrderRemainder V.U V.mA
  let N := 2 * M + 2
  have hH : H.PosDef := (minimum_and_saddle_precisions V).2
  have hQ (ξ) : 0 ≤ Q ξ := by
    have h := hH.posSemidef.dotProduct_mulVec_nonneg (WithLp.ofLp ξ)
    simpa only [Q, quadraticPhase, star_trivial, dotProduct, mulVec, Finset.mul_sum,
      mul_assoc] using div_nonneg h (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨r₀, hr₀, _, _, hmin⟩ := minimum_taylor_remainder V M
  obtain ⟨hs, hid, hderiv, hTaylor⟩ :=
    rescaled_taylor_continuation_and_remainder V.U V.isEKPotential.smooth V.mA _
      (isCompact_closedBall V.mA r₀) (convex_closedBall _ _) (Metric.mem_closedBall_self hr₀.le)
  choose A hA hAbound using hderiv
  let B := 1 + ∑ j ∈ Finset.range (N + 1), A j
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hA j).le)
  have hderivWeight (ξ : EuclideanSpace ℝ (Fin d)) (t : ℝ) (ht : ‖t • ξ‖ ≤ r₀) :
      |iteratedDeriv N (fun s => minimumWeight V s ξ) t| ≤
        (N.factorial : ℝ) * Real.exp (Q ξ / 4) * (B * (1 + ‖ξ‖) ^ 3) ^ N := by
    have hrem : |R t ξ| ≤ Q ξ / 4 := by
      by_cases ht₀ : t = 0
      · subst t
        simpa only [R, secondOrderRemainder, mul_zero, zero_smul, add_zero, sub_self,
          intervalIntegral.integral_zero, abs_zero] using
          div_nonneg (hQ ξ) (by norm_num : 0 ≤ (4 : ℝ))
      have h := (hmin (t • ξ) ht).2
      have hscale : Q (t • ξ) = t ^ 2 * Q ξ := by
        unfold Q quadraticPhase
        simp only [PiLp.smul_apply, smul_eq_mul]
        simp_rw [show ∀ i j, t * ξ i * H i j * (t * ξ j) =
          t ^ 2 * (ξ i * H i j * ξ j) from fun i j => by ring, ← Finset.mul_sum]
        ring
      change |V.U (V.mA + t • ξ) - V.U V.mA - Q (t • ξ)| ≤ Q (t • ξ) / 4 at h
      rw [hscale, ← sub_add_eq_sub_sub, ← minimum_taylorValue_two, ← hid, abs_mul,
        abs_of_nonneg (sq_nonneg t), mul_div_assoc] at h
      exact le_of_mul_le_mul_left h (sq_pos_of_ne_zero ht₀)
    let F := fun s => -R s ξ
    have hF : ContDiff ℝ N F :=
      ((hs.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)).neg
    have he (j : ℕ) (_ : j ≤ N) :
        ‖iteratedFDeriv ℝ j Real.exp (F t)‖ ≤ Real.exp (Q ξ / 4) := by
      rw [TauCeti.norm_iteratedFDeriv_real_exp]
      exact Real.exp_le_exp.mpr ((neg_le_abs _).trans hrem)
    have hpow (j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N) :
        ‖iteratedFDeriv ℝ j F t‖ ≤ (B * (1 + ‖ξ‖) ^ 3) ^ j := by
      have hAj : A j ≤ B :=
        (Finset.single_le_sum (fun i _ => (hA i).le)
          (Finset.mem_range.mpr (by omega : j < N + 1))).trans
            (le_add_of_nonneg_left zero_le_one)
      have htBall : V.mA + t • ξ ∈ Metric.closedBall V.mA r₀ := by
        rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hξ : 1 ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg ξ)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      change ‖iteratedDeriv j (fun s => -R s ξ) t‖ ≤ _
      rw [iteratedDeriv_fun_neg, norm_neg, Real.norm_eq_abs]
      calc
        _ ≤ A j * ‖ξ‖ ^ (j + 2) := hAbound j ξ t htBall
        _ ≤ B ^ j * (1 + ‖ξ‖) ^ (3 * j) := by
          refine mul_le_mul (hAj.trans (le_self_pow₀ hB (by omega))) ?_
            (by positivity) (pow_nonneg (zero_le_one.trans hB) _)
          exact (pow_le_pow_left₀ (norm_nonneg ξ) (le_add_of_nonneg_left zero_le_one) _).trans
            (pow_le_pow_right₀ hξ (by omega))
        _ = _ := by rw [mul_pow, ← pow_mul]
    have h := TauCeti.norm_iteratedFDeriv_comp_le_of_contDiffAt
      Real.contDiff_exp.contDiffAt hF.contDiffAt he hpow
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at h
    exact h
  -- The exponential factor from differentiating the weight leaves a Gaussian
  -- with three quarters of the original precision.
  let S := (3 / 4 : ℝ) • H
  have hS : S.PosDef := hH.smul (by norm_num : (0 : ℝ) < 3 / 4)
  have hSphase (ξ) : quadraticPhase S ξ = (3 / 4) * Q ξ := by
    unfold S Q quadraticPhase
    simp only [Matrix.smul_apply, smul_eq_mul]
    simp_rw [show ∀ i j, ξ i * (3 / 4 * H i j) * ξ j =
      (3 / 4) * (ξ i * H i j * ξ j) from fun i j => by ring, ← Finset.mul_sum]
    ring
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ξ => quadraticDensity S 1 ξ * (B * (1 + ‖ξ‖) ^ 3) ^ N
  have hg (ξ) : 0 ≤ g ξ := by dsimp [g, quadraticDensity]; positivity
  have hgInt : Integrable g := by
    obtain ⟨_, hZ, _, hμ, _⟩ := gaussian_precision_density S hS
    have hm := (gaussian_moments_and_rescaled_tails S hS).2.2.2.2.1 (3 * N)
    rw [hμ] at hm
    have hd : Measurable (fun ξ => ENNReal.ofReal
        (quadraticDensity S 1 ξ / quadraticNormalization S 1)) := by
      unfold quadraticDensity quadraticPhase
      fun_prop
    have h := (integrable_withDensity_iff_integrable_smul' hd
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hm
    have hnonneg (ξ) : 0 ≤ quadraticDensity S 1 ξ / quadraticNormalization S 1 :=
      div_nonneg (Real.exp_nonneg _) hZ.le
    simp only [ENNReal.toReal_ofReal (hnonneg _), smul_eq_mul] at h
    convert h.const_mul (quadraticNormalization S 1 * B ^ N) using 1
    ext ξ
    dsimp only [g]
    rw [mul_pow, ← pow_mul]
    field_simp [hZ.ne']
  refine ⟨r₀, hr₀, fun r hr hrr => ?_⟩
  have hgIntegral : 0 ≤ ∫ ξ, g ξ := integral_nonneg hg
  refine ⟨(∫ ξ, g ξ) + 1, by positivity, 1, one_pos, fun δ hδ _ => ?_⟩
  let ball := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / δ)
  let T := fun ξ : EuclideanSpace ℝ (Fin d) => ∑ j ∈ Finset.range N,
    eval (WithLp.ofLp ξ) (weightPoly (jet V.U V.isEKPotential.smooth V.mA) j) * δ ^ j
  let f := fun ξ => quadraticDensity H 1 ξ * |minimumWeight V δ ξ - T ξ|
  change IntegrableOn f ball ∧ (∫ ξ in ball, f ξ) ≤ _
  have hf (ξ) : 0 ≤ f ξ := mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
  have hbound (ξ) (hξ : ξ ∈ ball) : f ξ ≤ δ ^ N * g ξ := by
    have hnorm : ‖ξ‖ < r / δ := by simpa only [ball, Metric.mem_ball, dist_zero_right] using hξ
    have hseg (t : ℝ) (ht : t ∈ uIcc 0 δ) : ‖t • ξ‖ ≤ r₀ := by
      rw [uIcc_of_le hδ.le] at ht
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      have hδξ : δ * ‖ξ‖ ≤ r := by
        simpa only [mul_comm δ ‖ξ‖] using ((lt_div_iff₀ hδ).mp hnorm).le
      exact ((mul_le_mul_of_nonneg_right ht.2 (norm_nonneg ξ)).trans hδξ).trans hrr
    let W := fun t => minimumWeight V t ξ
    have hW : ContDiff ℝ (⊤ : ℕ∞) W :=
      Real.contDiff_exp.comp (hs.comp (contDiff_id.prodMk contDiff_const)).neg
    let Aξ := Real.exp (Q ξ / 4) * (B * (1 + ‖ξ‖) ^ 3) ^ N
    have hN : 2 * M + 1 + 1 = N := rfl
    have hT : taylorValue W 0 (2 * M + 1) δ = T ξ := by
      rw [taylorValue, hN]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      have hc : iteratedDeriv j W 0 / (j.factorial : ℝ) = _ := minimum_weight_coefficient V j ξ
      rw [mul_comm (δ ^ j), ← div_mul_eq_mul_div₀, hc]
    have hWfinite (n : ℕ) (s : ℝ) : ContDiffAt ℝ n W s := hW.contDiffAt.of_le (by simp)
    have hdiff := hTaylor W (2 * M + 1) 0 δ ((N.factorial : ℝ) * Aξ)
      (fun s _ => hWfinite _ s) (fun t ht => by
        rw [hN]
        exact (hderivWeight ξ t (hseg t ht)).trans_eq (mul_assoc _ _ _))
    rw [sub_zero, hT, hN, abs_of_pos hδ] at hdiff
    have hfact : (N.factorial : ℝ) ≠ 0 := by positivity
    rw [mul_assoc, mul_div_cancel_left₀ _ hfact] at hdiff
    calc
      f ξ ≤ quadraticDensity H 1 ξ * (Aξ * δ ^ N) :=
        mul_le_mul_of_nonneg_left hdiff (Real.exp_nonneg _)
      _ = δ ^ N * g ξ := by
        have hprod :
            quadraticDensity H 1 ξ * Real.exp (Q ξ / 4) = quadraticDensity S 1 ξ := by
          rw [quadraticDensity, quadraticDensity, hSphase, ← Real.exp_add, div_one, div_one]
          change Real.exp (-Q ξ + Q ξ / 4) = Real.exp (-(3 / 4 * Q ξ))
          congr 1
          ring
        dsimp only [Aξ, g]
        rw [← hprod]
        ring
  have hInt : IntegrableOn f ball := by
    refine (hgInt.const_mul (δ ^ N)).integrableOn.mono' ?_ ?_
    · have hcont : Continuous f := by
        have hweight : Continuous (fun ξ => minimumWeight V δ ξ) :=
          Real.continuous_exp.comp (hs.continuous.comp (continuous_const.prodMk continuous_id)).neg
        have hTcont : Continuous T :=
          continuous_finsetSum _ fun j _ =>
            (((weightPoly _ j).continuous_eval.comp
              (PiLp.continuous_ofLp 2 _)).mul continuous_const)
        have hden : Continuous (quadraticDensity H 1) := by
          unfold quadraticDensity quadraticPhase
          fun_prop
        exact hden.mul (hweight.sub hTcont).abs
      exact hcont.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (s := ball) Metric.isOpen_ball.measurableSet]
        with ξ hξ
      rw [Real.norm_of_nonneg (hf ξ)]
      exact hbound ξ hξ
  refine ⟨hInt, ?_⟩
  calc
    (∫ ξ in ball, f ξ) ≤ ∫ ξ in ball, δ ^ N * g ξ :=
      setIntegral_mono_on hInt (hgInt.const_mul _).integrableOn
        Metric.isOpen_ball.measurableSet hbound
    _ ≤ ∫ ξ, δ ^ N * g ξ :=
      setIntegral_le_integral (hgInt.const_mul _)
        (ae_of_all _ fun ξ => mul_nonneg (by positivity) (hg ξ))
    _ = (∫ ξ, g ξ) * δ ^ N := by rw [integral_const_mul, mul_comm]
    _ ≤ ((∫ ξ, g ξ) + 1) * δ ^ (2 * M + 2) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

end EyringKramer.Time
