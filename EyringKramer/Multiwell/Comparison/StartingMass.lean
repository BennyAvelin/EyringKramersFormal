/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterMass
public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart

import EyringKramer.Coefficients.WeightPolynomials
import EyringKramer.Multiwell.Foundations.FrozenBridges
import EyringKramer.Multiwell.Geometry.Landscape
import EyringKramer.Multiwell.Geometry.Minima
import EyringKramer.Multiwell.Mass.LeadingMass
import EyringKramer.Multiwell.Mass.MinimumCoefficients
import EyringKramer.Multiwell.Mass.MinimumExpansion

/-! # The starting cluster's mass -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace EyringKramer.Multiwell.Comparison

private theorem minimum_ball_mass_comparable {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (A : MinimumBalls L) (m : ↥A.minima) :
    ∃ a b η : ℝ, 0 < a ∧ 0 < b ∧ 0 < η ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η →
      let scale := (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-U.U m.val / ε)
      let mass := ∫ x in A.ball m, gibbsDensity U.U ε x
      a * scale ≤ mass ∧ mass ≤ b * scale := by
  have hQ := Geometry.hessian_posDef_of_isLocalMin U m.val ((A.mem_minima m.val).mp m.property)
  have hcoeff : massCoeff (hessianMatrix U.U U.smooth m.val) hQ (jet U.U U.smooth m.val) 0 = 1 := by
    rw [Mass.minimum_massCoeff_eq_gaussMean A m hQ 0, Nat.mul_zero, (weightPoly_first_five _).1]
    simp only [gaussMean, map_one, integral_const, probReal_univ, one_smul]
  obtain ⟨C, η, hη, hexpansion⟩ := Mass.minimum_ball_mass_expansion A m hQ 0
  let c := minimumMassLeading A m
  have hc : 0 < c := div_pos
    (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _) (Real.sqrt_pos.mpr hQ.det_pos)
  let K := max C 1
  have hK : 0 < K := zero_lt_one.trans_le (le_max_right C 1)
  have ha : 0 < c / 2 := half_pos hc
  refine ⟨c / 2, c + c / 2, min η ((c / 2) / K), ha, add_pos hc ha,
    lt_min hη (div_pos ha hK), fun ε hε => ?_⟩
  let scale := (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-U.U m.val / ε)
  let mass := ∫ x in A.ball m, gibbsDensity U.U ε x
  have hscale : 0 < scale := mul_pos (Real.rpow_pos_of_pos ε.property.1 _) (Real.exp_pos _)
  have herr : |mass / scale - c| ≤ C * (ε : ℝ) := by
    simpa only [mass, scale, c, Nat.zero_add, Finset.sum_range_one, hcoeff, pow_zero,
      one_mul, mul_one, pow_one] using hexpansion ε (hε.trans (min_le_left _ _))
  have hsmall : (ε : ℝ) * K ≤ c / 2 :=
    (le_div_iff₀ hK).mp (hε.trans (min_le_right _ _))
  have habs : |mass / scale - c| ≤ c / 2 := herr.trans
    ((mul_le_mul_of_nonneg_right (le_max_left C 1) ε.property.1.le).trans
      ((mul_comm K (ε : ℝ)).le.trans hsmall))
  have ⟨hl, hu⟩ := abs_le.mp habs
  exact ⟨(le_div_iff₀ hscale).mp (by linarith only [hl]),
    (div_le_iff₀ hscale).mp (by linarith only [hu])⟩

/-- The starting cluster has positive Gibbs mass and the scale of its starting minimum. -/
theorem starting_cluster_mass_pos_and_comparable {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) :
    (∀ ε : Ioc (0 : ℝ) 1, 0 < clusterMass A (G.vertex_cluster P.u.val.val P.u.val.property) ε) ∧
    ∃ a b ε₀ : ℝ, 0 < a ∧ 0 < b ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      a * ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε)) ≤
        clusterMass A (G.vertex_cluster P.u.val.val P.u.val.property) ε ∧
      clusterMass A (G.vertex_cluster P.u.val.val P.u.val.property) ε ≤
        b * ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε)) := by
  classical
  obtain ⟨_, htargets, _, hfree, hm, hheight, hdepth, _⟩ := Geometry.cluster_start_assumptions P
  let v := P.u.val.val
  let hv := G.vertex_cluster v P.u.val.property
  let s := Finset.univ.filter fun m : ↥A.minima => m.val ∈ v
  have hs : P.m ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
  have hne : s.Nonempty := by
    have hleading := Mass.starting_cluster_massLeading_pos P
    unfold clusterMassLeading at hleading
    obtain ⟨m, hms, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hleading.ne'
    exact ⟨m, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hms).2.1⟩⟩
  let mass (m : ↥A.minima) (ε : Ioc (0 : ℝ) 1) := ∫ x in A.ball m, gibbsDensity U.U ε x
  have hint (m : ↥A.minima) (ε : Ioc (0 : ℝ) 1) :
      IntegrableOn (gibbsDensity U.U ε) (A.ball m) :=
    (continuous_gibbsDensity U.smooth.continuous ε).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hsum (ε : Ioc (0 : ℝ) 1) : clusterMass A hv ε = ∑ m ∈ s, mass m ε := by
    have hballs : A.clusterBalls v = ⋃ m ∈ s, A.ball m := by
      ext x
      simp only [MinimumBalls.mem_clusterBalls, mem_iUnion, exists_prop, s, Finset.mem_filter,
        Finset.mem_univ, true_and]
    rw [clusterMass_eq_integral, hballs]
    exact integral_biUnion_finset s (fun _ _ => Metric.isClosed_closedBall.measurableSet)
      (fun _ _ _ _ hmn => A.disjoint hmn) (fun m _ => hint m ε)
  have hstart (ε : Ioc (0 : ℝ) 1) : mass P.m ε ≤ clusterMass A hv ε := by
    rw [hsum ε]
    exact Finset.single_le_sum (f := fun m => mass m ε) (fun _ _ => integral_nonneg fun x =>
      (gibbsDensity_pos U.U ε x).le) hs
  constructor
  · intro ε
    refine lt_of_lt_of_le ?_ (hstart ε)
    have hsupport : Function.support (gibbsDensity U.U ε) = univ := by
      ext x
      simp only [Function.mem_support, mem_univ]
      exact ⟨fun _ => trivial, fun _ => (gibbsDensity_pos U.U ε x).ne'⟩
    rw [integral_pos_iff_support_of_nonneg (fun x => (gibbsDensity_pos U.U ε x).le)
      (hint P.m ε), hsupport, Measure.restrict_apply_univ]
    exact Metric.measure_closedBall_pos volume P.m.val (A.radius_pos P.m)
  · choose a b η ha hb hη hbounds using minimum_ball_mass_comparable A
    refine ⟨a P.m, ∑ m ∈ s, b m, s.inf' hne η, ha P.m, Finset.sum_pos (fun m _ => hb m) hne,
      (Finset.lt_inf'_iff hne).mpr (fun m _ => hη m), fun ε hε => ?_⟩
    have hsmall (m : ↥A.minima) (hms : m ∈ s) : (ε : ℝ) ≤ η m :=
      hε.trans (Finset.inf'_le η hms)
    constructor
    · have hlower := (hbounds P.m ε (hsmall P.m hs)).1
      rw [hheight] at hlower
      exact hlower.trans (hstart ε)
    · rw [hsum ε, Finset.sum_mul]
      refine Finset.sum_le_sum fun m hms => (hbounds m ε (hsmall m hms)).2.trans ?_
      have hmh : P.h ≤ U.U m.val := by
        apply hdepth m
        intro w hw hmw
        have hmv := (Finset.mem_filter.mp hms).2
        obtain ⟨x, _, hx⟩ := hv
        obtain ⟨y, _, hy⟩ := G.vertex_cluster w (htargets hw)
        rw [hx] at hmv
        rw [hy] at hmw
        have hvw := (hx.trans (connectedComponentIn_eq hmv)).trans
          ((connectedComponentIn_eq hmw).symm.trans hy.symm)
        apply hfree
        change v ∈ P.D
        rwa [hvw]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hmh) ε.property.1.le))
          (Real.rpow_nonneg ε.property.1.le _)) (hb m).le

end EyringKramer.Multiwell.Comparison

end
