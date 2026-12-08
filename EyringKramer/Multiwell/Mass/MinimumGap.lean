/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Foundations.BallUnions
public import EyringKramer.Lib.Gaussian.Density
import EyringKramer.Lib.Calculus.SmoothTaylor
import EyringKramer.Multiwell.Geometry.Minima
import EyringKramer.Setting.SaddleTaylor
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Morse.GradientFlow

/-!
# Taylor balls and strict minimum gaps

Attraction of the supplied negative-gradient flow excludes other stationary points and
makes the center the strict minimum of its whole closed ball. Compactness then gives
a positive gap outside a smaller ball on which the quadratic Taylor error is small.
The Taylor calculation follows `Time/MinimumTaylor.lean`, with the one-eighth constant.
-/

public section

open Filter Function Set Topology Matrix

namespace EyringKramer.Multiwell.Mass

private theorem minimum_taylor_eighth {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (A : MinimumBalls L) (m : ↥A.minima)
    (hQ : (hessianMatrix U.U U.smooth m.val).PosDef) :
    ∃ r > (0 : ℝ), ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ r →
      |U.U (m.val + y) - U.U m.val -
        quadraticPhase (hessianMatrix U.U U.smooth m.val) y| ≤
          quadraticPhase (hessianMatrix U.U U.smooth m.val) y / 8 := by
  have hcrit := ((A.mem_minima m.val).mp m.property).fderiv_eq_zero
  let H := hessianMatrix U.U U.smooth m.val
  let D := fderiv ℝ (fderiv ℝ U.U) m.val
  have hphase (y : EuclideanSpace ℝ (Fin d)) : quadraticPhase H y = D y y / 2 := by
    rw [quadraticPhase_eq_dotProduct,
      ← fderiv_fderiv_apply_eq_dotProduct_hessianMatrix U.U U.smooth m.val y y]
  have htaylor (y : EuclideanSpace ℝ (Fin d)) :
      taylorValue U.U m.val 2 y = U.U m.val + quadraticPhase H y := by
    simp only [taylorValue, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply,
      hcrit, zero_apply, hphase]
    norm_num [D, Nat.factorial]
  obtain ⟨c, hc, hcoercive⟩ := exists_pos_mul_norm_sq_le_quadraticPhase H hQ
  obtain ⟨_, C, hC, hbound⟩ := smooth_taylor_jet_integral_remainder U.U U.smooth m.val 2
    (Metric.closedBall 0 1) (isCompact_closedBall _ _)
  refine ⟨min 1 (c / 8 / C), lt_min one_pos (by positivity), fun y hy => ?_⟩
  have hyK : y ∈ Metric.closedBall 0 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hy.trans (min_le_left _ _)
  have hsmall : C * ‖y‖ ≤ c / 8 :=
    (mul_comm C ‖y‖).trans_le ((le_div_iff₀ hC).mp (hy.trans (min_le_right _ _)))
  calc
    _ ≤ C * ‖y‖ ^ 3 := by
      simpa only [htaylor y, sub_add_eq_sub_sub] using (hbound y hyK).2
    _ = (C * ‖y‖) * ‖y‖ ^ 2 := by ring
    _ ≤ (c / 8) * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg _)
    _ = (c * ‖y‖ ^ 2) / 8 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (hcoercive y) (by norm_num)

private theorem potential_strict_min_on_ball {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (A : MinimumBalls L) (m : ↥A.minima)
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ A.ball m) (hne : x ≠ m.val) :
    U.U m.val < U.U x := by
  let X := -gradient U.U
  let γ := fun t => TauCeti.forwardSemiflow X univ t x
  have hX : LocallyLipschitzOn univ X :=
    (U.smooth.locallyLipschitz_neg_gradient (by simp)).locallyLipschitzOn
  have hlim : Tendsto γ atTop (𝓝 m.val) := A.attracts m x hx
  have hglobal : TauCeti.forwardSemiflowInterval X univ x = Ici 0 := by
    rcases TauCeti.forwardSemiflowInterval_eq_Ici_or_exists_eq_Ico X univ x with h | h
    · exact h
    · obtain ⟨b, _, hb⟩ := h
      have heq : γ =ᶠ[atTop] fun _ => x := by
        filter_upwards [eventually_ge_atTop b] with t ht
        exact TauCeti.forwardSemiflow_of_notMem (by rw [hb]; exact fun h => h.2.not_ge ht)
      exact (hne (tendsto_nhds_unique (tendsto_const_nhds.congr' heq.symm) hlim)).elim
  have hcurve : IsIntegralCurveOn γ (fun _ y => -gradient U.U y) (Ici 0) := by
    intro t ht
    have hd := hX.hasDerivWithinAt_forwardSemiflow (x := x) (hglobal.symm ▸ ht)
    rwa [hglobal] at hd
  have hdiff (t : ℝ) : DifferentiableAt ℝ U.U (γ t) :=
    (U.smooth.differentiable (by simp)).differentiableAt
  have hanti := hcurve.antitoneOn_comp_neg_gradient (convex_Ici 0) (fun t _ => hdiff t)
  have henergy : Tendsto (U.U ∘ γ) atTop (𝓝 (U.U m.val)) :=
    U.smooth.continuous.continuousAt.tendsto.comp hlim
  have hlower (t : ℝ) (ht : 0 ≤ t) : U.U m.val ≤ U.U (γ t) := by
    apply le_of_tendsto henergy
    filter_upwards [eventually_ge_atTop t] with s hs
    exact hanti ht (ht.trans hs) hs
  have hzero : γ 0 = x := TauCeti.forwardSemiflow_zero X univ x
  have hle : U.U m.val ≤ U.U x := hzero ▸ hlower 0 le_rfl
  refine hle.lt_of_ne ?_
  intro heq
  have hconst (t : ℝ) (ht : 0 ≤ t) : U.U (γ t) = U.U x := by
    apply le_antisymm
    · simpa only [Function.comp_apply, hzero] using
        hanti (show 0 ∈ Ici (0 : ℝ) from le_rfl) ht ht
    · exact heq ▸ hlower t ht
  have hd := hcurve.hasDerivWithinAt_comp_neg_gradient (t := 0) le_rfl (hdiff 0)
  have hdconst : HasDerivWithinAt (fun _ : ℝ => U.U x)
      (-‖gradient U.U x‖ ^ 2) (Ici 0) 0 := by
    rw [hzero] at hd
    exact hd.congr (fun t ht => (hconst t ht).symm) (hconst 0 le_rfl).symm
  have hnorm : -‖gradient U.U x‖ ^ 2 = 0 :=
    UniqueDiffWithinAt.eq_deriv (Ici 0) (uniqueDiffWithinAt_Ici 0) hdconst
      (hasDerivWithinAt_const 0 (Ici 0) (U.U x))
  have hgrad : gradient U.U x = 0 := norm_eq_zero.mp (by nlinarith only [hnorm])
  have hstationary (t : ℝ) (ht : 0 ≤ t) : γ t = x := by
    exact (hX.eqOn_forwardSemiflow (b := t + 1) (by linarith) rfl
      (fun _ _ => mem_univ x) (fun s _ => by
        simpa only [X, Pi.neg_apply, hgrad, neg_zero] using
          (hasDerivWithinAt_const s (Ico 0 (t + 1)) x))
      ⟨ht, lt_add_one t⟩).symm
  have hlimx : Tendsto γ atTop (𝓝 x) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hstationary t ht).symm)
  exact hne (tendsto_nhds_unique hlimx hlim)

/-- A smaller Taylor ball and a uniform positive potential gap on its closed complement. -/
theorem minimum_ball_gap {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (m : ↥A.minima)
    (hQ : (hessianMatrix U.U U.smooth m.val).PosDef) :
    ∃ r : ℝ, 0 < r ∧ r < A.radius m ∧
      (∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ r →
        |U.U (m.val + y) - U.U m.val -
          quadraticPhase (hessianMatrix U.U U.smooth m.val) y| ≤
            quadraticPhase (hessianMatrix U.U U.smooth m.val) y / 8) ∧
      ∃ gap : ℝ, 0 < gap ∧ ∀ x ∈ A.ball m \ Metric.ball m.val r,
        U.U m.val + gap ≤ U.U x := by
  obtain ⟨ρ, hρ, htaylor⟩ := minimum_taylor_eighth A m hQ
  let r := min ρ (A.radius m / 2)
  have hr : 0 < r := lt_min hρ (half_pos (A.radius_pos m))
  refine ⟨r, hr, (min_le_right _ _).trans_lt (half_lt_self (A.radius_pos m)),
    fun y hy => htaylor y (hy.trans (min_le_left _ _)), ?_⟩
  let S := A.ball m \ Metric.ball m.val r
  rcases S.eq_empty_or_nonempty with hS | hS
  · exact ⟨1, zero_lt_one, fun x hx => (hS ▸ hx : x ∈ (∅ : Set _)).elim⟩
  obtain ⟨y, hy, hmin⟩ := ((isCompact_closedBall m.val (A.radius m)).diff
    Metric.isOpen_ball).exists_isMinOn hS U.smooth.continuous.continuousOn
  have hyne : y ≠ m.val := fun h => hy.2 (h ▸ Metric.mem_ball_self hr)
  have hylt := potential_strict_min_on_ball A m y hy.1 hyne
  refine ⟨U.U y - U.U m.val, sub_pos.mpr hylt, fun x hx => ?_⟩
  rw [add_sub_cancel]
  exact hmin hx

end EyringKramer.Multiwell.Mass

end
