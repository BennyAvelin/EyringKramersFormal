/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Frozen.Defs.Multiwell.IsNetworkMeanHittingTime
public import EyringKramer.Multiwell.Foundations.BallUnions
public import EyringKramer.Multiwell.Foundations.Variational
import EyringKramer.Multiwell.Analytic.AnalyticTime
import EyringKramer.Multiwell.Analytic.ExteriorRegularity
import EyringKramer.Multiwell.Analytic.Flatness
import EyringKramer.Multiwell.Analytic.Flux
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Analytic.PoissonVariational
import EyringKramer.Multiwell.Comparison.TargetSeparation
import EyringKramer.Multiwell.Foundations.FrozenBridges

/-! # The continuum load/capacity formula for the mean time

The boundary averaging argument generalizes `Poisson.capacity_averaging` and
`Time.mean_time_center_averaging` (Apache-2.0).
-/

public noncomputable section

open Filter MeasureTheory Metric Set Topology

namespace EyringKramer.Multiwell.Comparison

/-- The specified analytic time has an exact flux average, with strictly positive mass. -/
private theorem mean_time_flux_average {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) (hB : IsMinimumBallTarget U (absorbingSet P))
    (ε : Ioc (0 : ℝ) 1) (T q : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hT : IsNetworkMeanHittingTime U hB ε T)
    (hq : IsBallCommittor U.U ε (A.ball P.m) (absorbingSet P) q g) :
    Continuous T ∧ ∃ η : Measure (EuclideanSpace ℝ (Fin d)), IsFiniteMeasure η ∧
      η (frontier (A.ball P.m))ᶜ = 0 ∧
      η.real univ = gibbsEnergy U.U ε g g ∧ 0 < η.real univ ∧
      (∫ x, T x ∂η) = ∫ x, q x ∂gibbs U.U ε := by
  have hU := U.smooth.continuous.measurable
  have hdisj := Geometry.starting_ball_disjoint_absorbingSet P
  obtain ⟨v, hvq, hvc, hvA, hvB, hvs, hvup, _⟩ :=
    Analytic.committor_exists_classical U P.m.val (A.radius P.m) (A.radius_pos P.m)
      (absorbingSet P) hB hdisj ε q g hq
  have hv : IsBallCommittor U.U ε (A.ball P.m) (absorbingSet P) v g := by
    refine ⟨⟨⟨hq.1.1.1.congr_ae hvq.symm EventuallyEq.rfl,
      hq.1.1.2.1.ae_eq ((ae_eq_gibbs_iff hU ε).mpr hvq.symm), hq.1.1.2.2⟩,
      ae_of_all _ hvA, ae_of_all _ hvB⟩, hq.2⟩
  have hr : Continuous v ∧ EqOn v 1 (A.ball P.m) ∧ EqOn v 0 (absorbingSet P) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v (A.ball P.m ∪ absorbingSet P)ᶜ ∧
      EyringKramer.Poisson.SmoothUpTo v (A.ball P.m ∪ absorbingSet P)ᶜ
        (frontier ((A.ball P.m ∪ absorbingSet P)ᶜ)) := ⟨hvc, hvA, hvB, hvs, hvup⟩
  obtain ⟨η, hη, hsupp, hpair, hmass⟩ :=
    Analytic.exists_committor_flux_measure U P ε v g hv hr
  let := hη
  have htotal : η.real univ = gibbsEnergy U.U ε g g := by
    rw [measureReal_def, ← measure_add_measure_compl isClosed_frontier.measurableSet,
      hsupp, add_zero]
    exact hmass
  obtain ⟨J, hJ, _⟩ := Analytic.variational_poisson_existsUnique U (absorbingSet P) hB ε
  obtain ⟨w, hwJ, hw⟩ := Analytic.variational_poisson_is_network_time U
    (absorbingSet P) hB ε (jetValue J.val) (jetGradient J.val) hJ
  have hTw : T = w :=
    (Analytic.network_mean_hitting_time_existsUnique U (absorbingSet P) hB ε).unique hT hw
  have hTJ : T =ᵐ[volume] jetValue J.val := hTw ▸ hwJ
  have hTc := ((isNetworkMeanHittingTime_iff hB ε T).mp hT).1.1
  have hweak : Analytic.IsVariationalPoisson U.U (absorbingSet P) ε T
      (jetGradient J.val) :=
    ⟨⟨⟨hJ.1.1.1.congr_ae hTJ.symm EventuallyEq.rfl,
      hJ.1.1.2.1.ae_eq ((ae_eq_gibbs_iff hU ε).mpr hTJ.symm), hJ.1.1.2.2⟩,
      hJ.1.2.congr (by filter_upwards [hTJ] with x hx; rw [hx])⟩, hJ.2⟩
  have havg : (∫ x, T x ∂η) = ∫ x, q x ∂gibbs U.U ε := by
    rw [hpair T hTc]
    obtain ⟨hflux, hload⟩ :=
      Analytic.committor_flux_poisson_eq U P ε v g hv hr T (jetGradient J.val) hweak hTc
    rw [hflux, hload]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hvB (not_not.mp hx))).trans
        (integral_congr_ae ((ae_eq_gibbs_iff hU ε).mpr hvq))
  obtain ⟨a, ha, b, hb⟩ := U.quadratic_lower
  let : IsFiniteMeasure (gibbs U.U ε) :=
    ⟨((Analytic.gibbs_tailmass_le U).2 ε univ MeasurableSet.univ (-b)
      (fun x _ => by
        simpa only [zero_sub] using
          (sub_le_sub_right (mul_nonneg ha.le (sq_nonneg _)) b).trans
            (hb x))).trans_lt ENNReal.ofReal_lt_top⟩
  have hint : Integrable v (gibbs U.U ε) := hv.1.1.2.1.integrable (by norm_num)
  have hnonneg : 0 ≤ᵐ[gibbs U.U ε] v :=
    (ae_gibbs_iff hU ε).mpr ((Analytic.committor_ae_mem_unit_interval U P.m.val
      (A.radius P.m) (A.radius_pos P.m) (absorbingSet P) hB hdisj ε v g hv).mono
        fun _ hx => hx.1)
  have hloadpos : 0 < ∫ x, v x ∂gibbs U.U ε := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnonneg) ?_
    intro hz
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hz.symm
    have heq : v = fun _ => 0 :=
      Measure.eq_of_ae_eq ((ae_eq_gibbs_iff hU ε).mp hae) hvc continuous_const
    have hone := hvA (mem_closedBall_self (A.radius_pos P.m).le)
    rw [heq] at hone
    exact zero_ne_one hone
  have hmasspos : 0 < η.real univ := by
    apply ENNReal.toReal_pos _ (measure_ne_top η univ)
    intro hz
    have hηzero := Measure.measure_univ_eq_zero.mp hz
    have hloadq : 0 < ∫ x, q x ∂gibbs U.U ε :=
      (integral_congr_ae ((ae_eq_gibbs_iff hU ε).mpr hvq)) ▸ hloadpos
    rw [← havg, hηzero, integral_zero_measure] at hloadq
    exact (lt_irrefl 0) hloadq
  exact ⟨hTc, η, hη, hsupp, htotal, hmasspos, havg⟩

set_option linter.unusedVariables false in
/-- On compacts of the starting cluster, the mean time is the continuum committor load
divided by its energy, with exponentially small relative error. -/
theorem mean_time_committor_capacity_ratio {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) (N : SaddleNeighborhoods A P.h)
    (hB : IsMinimumBallTarget U (absorbingSet P))
    (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ)
    (hT : ∀ ε, IsNetworkMeanHittingTime U hB ε (T ε))
    (q : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ)
    (gq : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hq : ∀ ε, IsBallCommittor U.U ε (A.ball P.m) (absorbingSet P) (q ε) (gq ε))
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKu : K ⊆ P.u.val.val) :
    ∃ C δ ε₀ : ℝ, 0 < C ∧ 0 < δ ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1,
      (ε : ℝ) ≤ ε₀ → ∀ x ∈ K,
        |T ε x / ((∫ y, q ε y ∂(gibbs U.U ε)) /
          (gibbsEnergy U.U ε (gq ε) (gq ε))) - 1| ≤ C * Real.exp (-δ / ε) := by
  have hball : A.ball P.m ⊆ P.u.val.val := by
    obtain ⟨p, _, hp⟩ := G.vertex_cluster P.u.val.val P.u.val.property
    have hc := hp.trans (connectedComponentIn_eq (hp ▸ P.m_mem))
    have hmH := connectedComponentIn_subset {x | U.U x < L.H} P.m.val (hc ▸ P.m_mem)
    rw [hc]
    exact A.below P.m hmH
  let S := K ∪ A.ball P.m
  have hS : IsCompact S := hK.union (isCompact_closedBall _ _)
  have hSu : S ⊆ P.u.val.val := union_subset hKu hball
  obtain ⟨C, hC, δ, hδ, εf, hεf, hflat⟩ :=
    Analytic.network_mean_hitting_time_relative_flatness U P S hS hSu hB
  have hdecay : Tendsto (fun e : ℝ => C * Real.exp (-δ / e)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_inv_nhdsGT_zero.const_mul_atTop hδ)).const_mul C
  obtain ⟨εs, hεs, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hdecay.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨4 * C, δ, min εf εs, mul_pos (by norm_num) hC, hδ, lt_min hεf hεs, ?_⟩
  intro ε hε x hx
  let r := C * Real.exp (-δ / (ε : ℝ))
  have hr : r ≤ 1 / 2 := (hsmall ⟨ε.property.1, hε.trans (min_le_right _ _)⟩).le
  have hf := hflat ε (T ε) (hT ε) (hε.trans (min_le_left _ _))
  have hmS : P.m.val ∈ S := Or.inr (mem_closedBall_self (A.radius_pos P.m).le)
  have htne : T ε P.m.val ≠ 0 := by
    intro hz
    have hc := hf P.m.val hmS
    simp only [hz, div_zero, zero_sub, abs_neg, abs_one] at hc
    linarith only [hc, hr]
  have htpos : 0 < T ε P.m.val := lt_of_le_of_ne
    (((isNetworkMeanHittingTime_iff hB ε (T ε)).mp (hT ε)).1.2.2.2.2 P.m.val) htne.symm
  obtain ⟨hTc, η, hη, hsupp, hmass, hmasspos, havg⟩ :=
    mean_time_flux_average P hB ε (T ε) (q ε) (gq ε) (hT ε) (hq ε)
  let := hη
  have hae : ∀ᵐ y ∂η, y ∈ frontier (A.ball P.m) := ae_iff.mpr hsupp
  have hint : Integrable (T ε) η := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae]
    exact hTc.continuousOn.integrableOn_compact
      ((isCompact_closedBall _ _).of_isClosed_subset isClosed_frontier
        isClosed_closedBall.frontier_subset)
  have hbound := norm_integral_le_of_norm_le_const
    (f := fun y => T ε y / T ε P.m.val - 1)
    (hae.mono fun y hy => by
      rw [Real.norm_eq_abs]
      exact hf y (Or.inr (isClosed_closedBall.frontier_subset hy)))
  rw [integral_sub (hint.div_const _) (integrable_const _), integral_div,
    integral_const, smul_eq_mul, mul_one, Real.norm_eq_abs, havg] at hbound
  let a := (∫ y, q ε y ∂gibbs U.U ε) / T ε P.m.val / η.real univ
  have ha : |a - 1| ≤ r := by
    rw [div_sub_one hmasspos.ne', abs_div, abs_of_pos hmasspos]
    exact (div_le_iff₀ hmasspos).mpr hbound
  have halower : (1 / 2 : ℝ) ≤ a := by
    linarith only [(abs_le.mp ha).1, hr]
  have hapos : 0 < a := lt_of_lt_of_le (by norm_num) halower
  have hquotpos : 0 < (∫ y, q ε y ∂gibbs U.U ε) / η.real univ := by
    have heq : (∫ y, q ε y ∂gibbs U.U ε) / η.real univ = a * T ε P.m.val := by
      dsimp only [a]
      field_simp
    rw [heq]
    exact mul_pos hapos htpos
  have heq : T ε x / ((∫ y, q ε y ∂gibbs U.U ε) / η.real univ) =
      (T ε x / T ε P.m.val) / a := by
    dsimp only [a]
    field_simp
  rw [← hmass, heq, div_sub_one hapos.ne', abs_div, abs_of_pos hapos]
  have hnum : |T ε x / T ε P.m.val - a| ≤ 2 * r := by
    calc
      _ = |(T ε x / T ε P.m.val - 1) - (a - 1)| := by congr 1; ring
      _ ≤ |T ε x / T ε P.m.val - 1| + |a - 1| := abs_sub _ _
      _ ≤ r + r := add_le_add (hf x (Or.inl hx)) ha
      _ = 2 * r := by ring
  calc
    _ ≤ (2 * r) / a := div_le_div_of_nonneg_right hnum hapos.le
    _ ≤ (2 * r) / (1 / 2) := div_le_div_of_nonneg_left
      (mul_nonneg (by norm_num) ((abs_nonneg _).trans ha)) (by norm_num) halower
    _ = 4 * C * Real.exp (-δ / (ε : ℝ)) := by dsimp only [r]; ring

end EyringKramer.Multiwell.Comparison
