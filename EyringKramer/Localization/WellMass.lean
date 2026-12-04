/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
import EyringKramer.Foundations.Gibbs
import EyringKramer.Lib.Calculus.SmoothTaylor
import EyringKramer.Localization.Sublevels
import EyringKramer.Setting.Assumptions
import TauCeti.Topology.ConnectedComponents

/-! # Local Gibbs mass and the closed well gap
-/

public noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal

namespace EyringKramer.Localization

private theorem well_quadratic_upper_bound {d : ℕ} (V : EKPotential d) (Ba : MassBall V) :
    ∃ C > 0, ∀ x ∈ Metric.ball V.mA Ba.r, V.U x ≤ V.U V.mA + C * ‖x - V.mA‖ ^ 2 := by
  have hV := potential_assumptions V
  have hcrit : fderiv ℝ V.U V.mA = 0 := (hV.fderiv_eq_zero_iff V.mA).2 (Or.inl rfl)
  obtain ⟨C, hC, hrem⟩ :=
    (smooth_taylor_jet_integral_remainder V.U hV.smooth V.mA 1
      (Metric.closedBall 0 Ba.r) (isCompact_closedBall _ _)).2
  refine ⟨C, hC, fun x hx => ?_⟩
  have hdisp : x - V.mA ∈ Metric.closedBall 0 Ba.r := by
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hx).le
  have hpoly : taylorValue V.U V.mA 1 (x - V.mA) = V.U V.mA := by
    unfold taylorValue
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, hcrit,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, zero_add,
      zero_apply, add_zero]
  have hbound := (hrem (x - V.mA) hdisp).2
  rw [hpoly, add_sub_cancel] at hbound
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hbound)

private theorem volume_real_ball_sqrt {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) {e : ℝ}
    (he : 0 < e) :
    volume.real (Metric.ball a (Real.sqrt e)) =
      e ^ ((d : ℝ) / 2) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [measureReal_def, Measure.addHaar_ball_of_pos volume a (Real.sqrt_pos.2 he),
    finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_ofReal
      (pow_nonneg (Real.sqrt_nonneg e) _), ← measureReal_def]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast he.le, div_mul_eq_mul_div, one_mul]

/-- Integrating on the ball of radius `√ε` gives a uniform lower bound for the well mass. -/
theorem well_mass_lower_bound {d : ℕ} (V : EKPotential d) (Ba : MassBall V) :
    ∃ c > 0, ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      c * (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-V.U V.mA / (ε : ℝ)) ≤ wellMass Ba ε := by
  obtain ⟨C, hC, hquad⟩ := well_quadratic_upper_bound V Ba
  let v := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hv : 0 < v := ENNReal.toReal_pos
    (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  refine ⟨v * Real.exp (-C), mul_pos hv (Real.exp_pos _), Ba.r ^ 2,
    pow_pos Ba.r_pos _, fun ε hε => ?_⟩
  have hεpos : 0 < (ε : ℝ) := ε.property.1
  let B := Metric.ball V.mA (Real.sqrt (ε : ℝ))
  have hsub : B ⊆ Metric.ball V.mA Ba.r :=
    Metric.ball_subset_ball (by rw [← Real.sqrt_sq Ba.r_pos.le]; exact Real.sqrt_le_sqrt hε)
  have hcont : Continuous fun x => Real.exp (-V.U x / (ε : ℝ)) :=
    ((potential_assumptions V).smooth.continuous.neg.div_const _).rexp
  have hint : IntegrableOn (fun x => Real.exp (-V.U x / (ε : ℝ))) (Metric.ball V.mA Ba.r) :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall V.mA Ba.r)).mono_set
      Metric.ball_subset_closedBall
  have hweight (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ B) :
      Real.exp (-V.U V.mA / (ε : ℝ) - C) ≤ Real.exp (-V.U x / (ε : ℝ)) := by
    have hdist : ‖x - V.mA‖ < Real.sqrt (ε : ℝ) := by
      simpa only [Metric.mem_ball, dist_eq_norm, B] using hx
    have hsq : ‖x - V.mA‖ ^ 2 ≤ (ε : ℝ) := by
      rw [← Real.sq_sqrt hεpos.le]
      exact pow_le_pow_left₀ (norm_nonneg _) hdist.le _
    have hU := (hquad x (hsub hx)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hsq hC.le) _)
    apply Real.exp_le_exp.mpr
    calc
      -V.U V.mA / (ε : ℝ) - C = -(V.U V.mA + C * (ε : ℝ)) / (ε : ℝ) := by
        field_simp [hεpos.ne']
        ring
      _ ≤ -V.U x / (ε : ℝ) := div_le_div_of_nonneg_right (neg_le_neg hU) hεpos.le
  calc
    _ = Real.exp (-V.U V.mA / (ε : ℝ) - C) * volume.real B := by
      rw [volume_real_ball_sqrt V.mA hεpos, sub_eq_add_neg, Real.exp_add]
      change (v * _) * _ * _ = _ * (_ * v)
      ring
    _ ≤ ∫ x in B, Real.exp (-V.U x / (ε : ℝ)) :=
      setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne hweight
        (hint.mono_set hsub)
    _ ≤ wellMass Ba ε :=
      setIntegral_mono_set hint (ae_of_all _ fun _ => (Real.exp_pos _).le)
        (Filter.Eventually.of_forall hsub)

private theorem well_mass_lower_bound_all_noise {d : ℕ} (V : EKPotential d) (Ba : MassBall V)
    (hmin : ∀ x ∈ Metric.ball V.mA Ba.r, V.U V.mA ≤ V.U x) :
    ∃ D > 0, ∀ ε : Ioc (0 : ℝ) 1,
      D * (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-V.U V.mA / (ε : ℝ)) ≤ wellMass Ba ε := by
  obtain ⟨A, hA, ε₀, hε₀, hsmall⟩ := well_mass_lower_bound V Ba
  let η : Ioc (0 : ℝ) 1 := ⟨min ε₀ 1, lt_min hε₀ zero_lt_one, min_le_right _ _⟩
  let p : ℝ := (d : ℝ) / 2
  have hp : 0 ≤ p := by positivity
  let B := Metric.ball V.mA Ba.r
  let f (ε : Ioc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin d)) :=
    Real.exp (-(V.U x - V.U V.mA) / (ε : ℝ))
  have hU := (potential_assumptions V).smooth.continuous
  have hint (ε : Ioc (0 : ℝ) 1) : IntegrableOn (f ε) B := by
    have hcont : Continuous (f ε) :=
      ((hU.sub continuous_const).neg.div_const _).rexp
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall V.mA Ba.r)).mono_set
      Metric.ball_subset_closedBall
  have hfactor (ε : Ioc (0 : ℝ) 1) :
      wellMass Ba ε = (∫ x in B, f ε x) * Real.exp (-V.U V.mA / (ε : ℝ)) := by
    rw [wellMass, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [f]
    rw [← Real.exp_add]
    congr 1
    ring
  have hsmall' (ε : Ioc (0 : ℝ) 1) (hε : (ε : ℝ) ≤ ε₀) :
      A * (ε : ℝ) ^ p ≤ ∫ x in B, f ε x := by
    apply (mul_le_mul_iff_left₀ (Real.exp_pos _)).1
    rw [← hfactor]
    exact hsmall ε hε
  refine ⟨A * (η : ℝ) ^ p, by positivity [noise_pos η], fun ε => ?_⟩
  rw [hfactor]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hrpow_le_one (e : Ioc (0 : ℝ) 1) : (e : ℝ) ^ p ≤ 1 :=
    Real.rpow_le_one (noise_pos e).le (noise_le_one e) hp
  by_cases hε : (ε : ℝ) ≤ ε₀
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hA.le (hrpow_le_one η))
      (Real.rpow_nonneg (noise_pos ε).le _)).trans (hsmall' ε hε)
  · calc
      _ ≤ A * (η : ℝ) ^ p :=
        mul_le_of_le_one_right (by positivity [noise_pos η]) (hrpow_le_one ε)
      _ ≤ ∫ x in B, f η x := hsmall' η (min_le_left _ _)
      _ ≤ ∫ x in B, f ε x := by
        refine setIntegral_mono_on (hint η) (hint ε) measurableSet_ball fun x hx => ?_
        apply Real.exp_le_exp.mpr
        simp only [neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hmin x hx)) (noise_pos η)
          ((min_le_left ε₀ 1).trans (lt_of_not_ge hε).le)

/-- The closed well has a unique minimum at `mA`, and the Gibbs mass outside a sufficiently small
centered ball is exponentially small relative to its local mass. -/
theorem closed_well_mass_gap {d : ℕ} (V : EKPotential d) (Tm : Terminals V) (b c : ℝ)
    (hlevels : max (sSup (V.U '' Tm.A)) (sSup (V.U '' Tm.B)) < b ∧ b < c ∧ c < V.U V.z) :
    ∃ r₀ > 0, ∀ Ba : MassBall V, Ba.r ≤ r₀ →
      (V.mA ∈ closedWellSublevel V b ∧ ∀ x ∈ closedWellSublevel V b,
        V.U V.mA ≤ V.U x ∧ (V.U x = V.U V.mA → x = V.mA)) ∧
      ∃ δ > 0, (∀ x ∈ closedWellSublevel V b \ Metric.ball V.mA Ba.r,
        V.U V.mA + δ ≤ V.U x) ∧ ∃ C > 0, ∃ c > 0, ∀ ε : Ioc (0 : ℝ) 1,
        ((gibbs V ε) (closedWellSublevel V b \ Metric.ball V.mA Ba.r)).toReal / wellMass Ba ε ≤
          C * Real.exp (-c / (ε : ℝ)) := by
  obtain ⟨⟨hDomA, _, hdisj, _⟩, _, _, hsubA, hsubB⟩ :=
    (exists_localization_levels V Tm).2 b c hlevels
  let K := closedWellSublevel V b
  have hV := potential_assumptions V
  have hcont := hV.smooth.continuous
  have hmA : V.mA ∈ wellSublevel V b := hsubA (interior_subset Tm.mA_mem_interior)
  have hmB : V.mB ∈ connectedComponentIn {x | V.U x < b} V.mB :=
    hsubB (interior_subset Tm.mB_mem_interior)
  have hmAK : V.mA ∈ K := subset_closure hmA
  have hmAb : V.U V.mA < b := connectedComponentIn_subset _ _ hmA
  have hK : IsCompact K := hDomA.2.2.1.isCompact_closure
  have hmin_eq (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ K) (hmin : IsMinOn V.U K x) :
      x = V.mA := by
    have hxb := (hmin hmAK).trans_lt hmAb
    have hxA : x ∈ wellSublevel V b := by
      change x ∈ connectedComponentIn {y | V.U y < b} V.mA
      rw [← closure_connectedComponentIn_inter_self {y | V.U y < b} V.mA]
      exact ⟨hx, hxb⟩
    have hloc : IsLocalMin V.U x :=
      (hmin.of_subset subset_closure).isLocalMin (hDomA.1.mem_nhds hxA)
    rcases (hV.fderiv_eq_zero_iff x).1 hloc.fderiv_eq_zero with hA | hB | hz
    · exact hA
    · exact (Set.disjoint_left.mp hdisj (hB ▸ hxA) hmB).elim
    · have hzlt : V.U V.z < b := hz ▸ hxb
      exact (lt_asymm hzlt (hlevels.2.1.trans hlevels.2.2)).elim
  obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn ⟨V.mA, hmAK⟩ hcont.continuousOn
  have hminA : IsMinOn V.U K V.mA := hmin_eq m hm hmin ▸ hmin
  have hunique (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ K) (heq : V.U x = V.U V.mA) :
      x = V.mA := hmin_eq x hx (fun y hy => heq.symm ▸ hminA hy)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hDomA.1 V.mA hmA
  refine ⟨r₀, hr₀, fun Ba hBa => ⟨?_, ?_⟩⟩
  · exact ⟨hmAK, fun x hx => ⟨hminA hx, hunique x hx⟩⟩
  let S := K \ Metric.ball V.mA Ba.r
  have hS : IsCompact S := hK.diff Metric.isOpen_ball
  have hgap : ∃ δ > 0, ∀ x ∈ S, V.U V.mA + δ ≤ V.U x := by
    rcases S.eq_empty_or_nonempty with hS₀ | hS₁
    · exact ⟨1, zero_lt_one, fun x hx => (hS₀ ▸ hx : x ∈ (∅ : Set _)).elim⟩
    obtain ⟨y, hy, hminS⟩ := hS.exists_isMinOn hS₁ hcont.continuousOn
    have hyne : y ≠ V.mA := fun heq => hy.2 (heq ▸ Metric.mem_ball_self Ba.r_pos)
    have hylt : V.U V.mA < V.U y :=
      (hminA hy.1).lt_of_ne (fun heq => hyne (hunique y hy.1 heq.symm))
    refine ⟨V.U y - V.U V.mA, sub_pos.mpr hylt, fun x hx => ?_⟩
    rw [add_sub_cancel]
    exact hminS hx
  obtain ⟨δ, hδ, hgap⟩ := hgap
  obtain ⟨D, hD, hden⟩ := well_mass_lower_bound_all_noise V Ba fun x hx =>
    hminA (subset_closure (hball (Metric.ball_subset_ball hBa hx)))
  let p : ℝ := (d : ℝ) / 2
  let k := δ / 2
  let M := (p / k) ^ p
  have hk : 0 < k := half_pos hδ
  have hM : 0 ≤ M := Real.rpow_nonneg (by positivity) _
  refine ⟨δ, hδ, hgap, 1 + volume.real S / D * M, ?_, k, hk, fun ε => ?_⟩
  · positivity [measureReal_nonneg (μ := volume) (s := S)]
  have hε := noise_pos ε
  have hnum :
      ((gibbs V ε) S).toReal ≤ volume.real S * Real.exp (-(V.U V.mA + δ) / (ε : ℝ)) := by
    have hint : IntegrableOn (gibbsDensity V ε) S :=
      (continuous_gibbsDensity V ε).continuousOn.integrableOn_compact hS
    rw [gibbs_eq_withDensity, withDensity_apply _ hS.measurableSet,
      ← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun x => (gibbsDensity_pos V ε x).le),
      ENNReal.toReal_ofReal (integral_nonneg fun x => (gibbsDensity_pos V ε x).le), mul_comm]
    refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const
      hS.measure_lt_top fun x hx => ?_)
    rw [Real.norm_of_nonneg (gibbsDensity_pos V ε x).le]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hgap x hx)) hε.le)
  have hpoly : ((ε : ℝ) ^ p)⁻¹ ≤ M * Real.exp (k / (ε : ℝ)) := by
    have h := ProbabilityTheory.rpow_abs_le_mul_exp_abs ((ε : ℝ)⁻¹)
      (p := p) (t := k) (by positivity) hk.ne'
    rwa [abs_of_pos hk, abs_of_nonneg (inv_nonneg.mpr hε.le), Real.inv_rpow hε.le,
      ← div_eq_mul_inv] at h
  calc
    _ ≤ (volume.real S * Real.exp (-(V.U V.mA + δ) / (ε : ℝ))) /
        (D * (ε : ℝ) ^ p * Real.exp (-V.U V.mA / (ε : ℝ))) :=
      div_le_div₀ (by positivity) hnum (by positivity) (hden ε)
    _ = (volume.real S / D) * ((ε : ℝ) ^ p)⁻¹ * Real.exp (-δ / (ε : ℝ)) := by
      rw [show -(V.U V.mA + δ) / (ε : ℝ) = -δ / (ε : ℝ) + -V.U V.mA / (ε : ℝ) by ring,
        Real.exp_add]
      field_simp [Real.exp_ne_zero, hD.ne', (Real.rpow_pos_of_pos hε p).ne']
    _ ≤ (volume.real S / D) * (M * Real.exp (k / (ε : ℝ))) * Real.exp (-δ / (ε : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (by positivity))
        (Real.exp_pos _).le
    _ = (volume.real S / D * M) * Real.exp (-k / (ε : ℝ)) := by
      rw [← mul_assoc, mul_assoc (volume.real S / D * M), ← Real.exp_add]
      congr 2
      dsimp only [k]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.exp_pos _).le

end EyringKramer.Localization

end
