/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
import EyringKramer.GaussianIntegration.Moments
import EyringKramer.Lib.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Normed.Module.QuadraticMap

/-! # Taylor bounds for Gaussian estimates -/

public section

namespace EyringKramer.Multiwell.Spectral.Analytic

/-- The full Gaussian mass with a positive quadratic coefficient and noise. -/
theorem gaussian_full_integral {d : ℕ} (hd : 1 ≤ d) (κ ε : ℝ)
    (hκ : 0 < κ) (hε : 0 < ε) :
    (∫ x : Point d, Real.exp (-κ * ‖x‖ ^ 2 / ε)) =
      (Real.pi * ε / κ) ^ ((d : ℝ) / 2) := by
  have _ := hd
  have hexponent (x : Point d) : -κ * ‖x‖ ^ 2 / ε = -(κ / ε) * ‖x‖ ^ 2 := by
    ring
  simp_rw [hexponent]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (div_pos hκ hε),
    finrank_euclideanSpace_fin, div_div_eq_mul_div]

open MeasureTheory in
/-- A fixed positive-radius ball contains Gaussian mass of order `ε ^ (d / 2)`. -/
theorem gaussian_ball_lower {d : ℕ} (hd : 1 ≤ d) (ρ Λ : ℝ)
    (hρ : 0 < ρ) (hΛ : 0 ≤ Λ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : Noise,
      c * (ε : ℝ) ^ ((d : ℝ) / 2) ≤
        ∫ x : Point d in Metric.closedBall 0 ρ, Real.exp (-Λ * ‖x‖ ^ 2 / ε) := by
  have _ := hd
  let F : QuadraticForm ℝ (Point d) := (Λ + 1) •
    LinearMap.BilinMap.toQuadraticMap (innerₗ (Point d))
  have hF (x : Point d) : F x = (Λ + 1) * ‖x‖ ^ 2 := by
    simp [F]
  have hpos : F.PosDef := by
    intro x hx
    rw [hF]
    exact mul_pos (add_pos_of_nonneg_of_pos hΛ zero_lt_one)
      (pow_pos (norm_pos_iff.mpr hx) _)
  obtain ⟨c, hc, hmass⟩ :=
    (EyringKramer.gaussian_domain_moments volume F hpos _ (isGaussianDomain_ball hρ)).1
  refine ⟨c, hc, fun ε => ?_⟩
  let f (a : ℝ) (x : Point d) := Real.exp (-a * ‖x‖ ^ 2 / (ε : ℝ))
  have hInt (a : ℝ) : IntegrableOn (f a) (Metric.closedBall 0 ρ) := by
    exact (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_norm.pow 2)).div_const _)).continuousOn
        |>.integrableOn_compact (isCompact_closedBall _ _)
  calc
    _ ≤ ∫ x : Point d in Metric.ball 0 ρ, f (Λ + 1) x := by
      simpa only [finrank_euclideanSpace_fin, hF, f, neg_mul] using
        hmass ε ε.property.1 ε.property.2
    _ ≤ ∫ x : Point d in Metric.closedBall 0 ρ, f (Λ + 1) x :=
      setIntegral_mono_set (hInt _) (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall Metric.ball_subset_closedBall)
    _ ≤ _ := by
      apply setIntegral_mono_on (hInt _) (hInt _) measurableSet_closedBall
      intro x _
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only) (sq_nonneg ‖x‖)) ε.property.1.le

/-- At a critical point, the quadratic upper bound on a closed ball uses half
the supremum of the operator norm of the second derivative on that ball. -/
theorem taylor_upper_at_critical {d : ℕ} (hd : 1 ≤ d) (u : Point d → ℝ)
    (hu : ContDiff ℝ 2 u) (m : Point d) (hm : fderiv ℝ u m = 0)
    (r : ℝ) (hr : 0 ≤ r) :
    let Λ := (1 / 2 : ℝ) *
      sSup ((fun x => ‖iteratedFDeriv ℝ 2 u x‖) '' Metric.closedBall m r);
    ∀ y ∈ Metric.closedBall m r, u y ≤ u m + Λ * ‖y - m‖ ^ 2 := by
  have _ := hd
  intro Λ y hy
  let M := sSup ((fun x => ‖iteratedFDeriv ℝ 2 u x‖) '' Metric.closedBall m r)
  have hcontinuous : Continuous (fun x => ‖iteratedFDeriv ℝ 2 u x‖) :=
    (hu.continuous_iteratedFDeriv (n := 2) (by norm_num)).norm
  have hbdd := (isCompact_closedBall m r).bddAbove_image hcontinuous.continuousOn
  have hnorm (x : Point d) (hx : x ∈ Metric.closedBall m r) :
      ‖iteratedFDeriv ℝ 2 u x‖ ≤ M :=
    le_csSup hbdd ⟨x, hx, rfl⟩
  have hsegment {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      m + t • (y - m) ∈ Metric.closedBall m r := by
    rw [add_comm m, ← AffineMap.lineMap_apply_module']
    exact (convex_closedBall m r).segment_subset (Metric.mem_closedBall_self hr) hy
      (lineMap_mem_segment ℝ m y ht)
  have hvalue : taylorValue u m 1 (y - m) = u m := by
    simp only [taylorValue, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, hm, zero_apply,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, zero_add, add_zero]
  have hbound := abs_sub_taylorValue_le_of_norm_iteratedFDeriv_le
    (f := u) (a := m) (x := y - m) (N := 1) (M := M)
    (fun _ _ => hu.contDiffAt)
    (fun _ ht => hnorm _ (hsegment (Set.Ioo_subset_Icc_self ht)))
  rw [add_comm m, sub_add_cancel, hvalue] at hbound
  norm_num [Nat.factorial] at hbound
  change u y ≤ u m + ((1 / 2 : ℝ) * M) * ‖y - m‖ ^ 2
  calc
    u y ≤ u m + M * ‖y - m‖ ^ 2 / 2 :=
      le_add_of_sub_left_le ((le_abs_self _).trans hbound)
    _ = u m + ((1 / 2 : ℝ) * M) * ‖y - m‖ ^ 2 := by ring

/-- A positive definite Hessian gives a quadratic lower bound near a critical point. -/
theorem taylor_lower_at_minimum {d : ℕ} (hd : 1 ≤ d) (u : Point d → ℝ)
    (hu : ContDiff ℝ 2 u) (m : Point d) (hm : fderiv ℝ u m = 0)
    (hess : ∀ v : Point d, v ≠ 0 →
      0 < iteratedFDeriv ℝ 2 u m (fun _ => v)) :
    ∃ ρ κ : ℝ, 0 < ρ ∧ 0 < κ ∧ ∀ x ∈ Metric.closedBall m ρ,
      u m + κ * ‖x - m‖ ^ 2 ≤ u x := by
  have _ := hd
  let B := fderiv ℝ (fderiv ℝ u) m
  let Q : QuadraticForm ℝ (Point d) := LinearMap.BilinMap.toQuadraticMap B.toLinearMap₁₂
  have hQ (v : Point d) : Q v = iteratedFDeriv ℝ 2 u m (fun _ => v) := by
    rw [iteratedFDeriv_two_apply]
    rfl
  have hpos : Q.PosDef := fun v hv => hQ v ▸ hess v hv
  have hQcont : Continuous Q := by
    change Continuous (fun v => B v v)
    fun_prop
  obtain ⟨c, hc, hcoerc⟩ := hpos.anisotropic.exists_pos_mul_norm_sq_le hQcont
  have hcoercive (v : Point d) : c * ‖v‖ ^ 2 ≤
      iteratedFDeriv ℝ 2 u m (fun _ => v) := by
    have hb := hcoerc v
    rwa [Real.norm_eq_abs, abs_of_nonneg (hpos.nonneg v), hQ v] at hb
  have hcont : ContinuousAt (iteratedFDeriv ℝ 2 u) m :=
    (hu.continuous_iteratedFDeriv (by norm_num)).continuousAt
  obtain ⟨r, hr, hclose⟩ := Metric.continuousAt_iff.mp hcont (c / 2) (half_pos hc)
  refine ⟨r / 2, c / 4, half_pos hr, by positivity, fun x hx => ?_⟩
  let v := x - m
  have hv : ‖v‖ ≤ r / 2 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, v] using hx
  have hsegment (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      dist (m + t • v) m < r := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt
      (hv.trans_lt (half_lt_self hr))
  have hlower (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (c / 2) * ‖v‖ ^ 2 ≤ iteratedFDeriv ℝ 2 u (m + t • v) (fun _ => v) := by
    have hb := (hclose (hsegment t ht)).le
    rw [dist_eq_norm] at hb
    have he := (iteratedFDeriv ℝ 2 u (m + t • v) -
      iteratedFDeriv ℝ 2 u m).le_opNorm (fun _ => v)
    simp only [sub_apply, Real.norm_eq_abs,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
    have he' := he.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg ‖v‖))
    have hp := hcoercive v
    linarith only [neg_abs_le (iteratedFDeriv ℝ 2 u (m + t • v) (fun _ => v) -
      iteratedFDeriv ℝ 2 u m (fun _ => v)), he', hp]
  have hvalue : taylorValue u m 1 v = u m := by
    simp only [taylorValue, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, hm, zero_apply,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, zero_add, add_zero]
  have htaylor := map_add_eq_taylorValue_add_integral (N := 1) (a := m) (x := v)
    (fun _ _ => hu.contDiffAt)
  have hInt : Continuous (fun t : ℝ =>
      (1 - t) * iteratedFDeriv ℝ 2 u (m + t • v) (fun _ => v)) := by
    apply Continuous.mul (continuous_const.sub continuous_id)
    exact ((hu.continuous_iteratedFDeriv (n := 2) (by norm_num)).comp
      (continuous_const.add (continuous_id.smul continuous_const))).eval_const _
  have hbound := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (a := (0 : ℝ)) (b := 1)
    (by norm_num : (0 : ℝ) ≤ 1)
    (f := fun t => (1 - t) * ((c / 2) * ‖v‖ ^ 2))
    ((by fun_prop : Continuous (fun t : ℝ =>
      (1 - t) * ((c / 2) * ‖v‖ ^ 2))).intervalIntegrable 0 1)
    (hInt.intervalIntegrable 0 1) (fun t ht =>
      mul_le_mul_of_nonneg_left (hlower t ht) (sub_nonneg.mpr ht.2))
  have hconst : (∫ t in (0 : ℝ)..1, (1 - t) * ((c / 2) * ‖v‖ ^ 2)) =
      (c / 4) * ‖v‖ ^ 2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub]
    · norm_num
      ring
    · exact intervalIntegrable_const
    · exact continuous_id.intervalIntegrable _ _
  rw [hconst] at hbound
  rw [hvalue] at htaylor
  norm_num [Nat.factorial] at htaylor
  have hxv : m + v = x := add_sub_cancel _ _
  rw [hxv] at htaylor
  change u m + (c / 4) * ‖v‖ ^ 2 ≤ u x
  linarith only [htaylor, hbound]

end EyringKramer.Multiwell.Spectral.Analytic

end
