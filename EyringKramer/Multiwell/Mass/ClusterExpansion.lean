/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterMass
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassCoeff
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassLeading
public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
import EyringKramer.Multiwell.Foundations.FrozenBridges
import EyringKramer.Multiwell.Geometry.Minima
import EyringKramer.Multiwell.Mass.MinimumExpansion
import EyringKramer.Multiwell.Mass.MinimumCoefficients
import EyringKramer.Multiwell.Analytic.Normalization

/-! # The finite cluster mass expansion

Sum the minimum-ball expansions at the starting depth. Higher minima contribute
only to the remainder, by exponential absorption at every fixed order.
-/

public section

open MeasureTheory Set

namespace EyringKramer.Multiwell.Mass

/-- The normalized mass of a free cluster has the depth-filtered all-orders series. -/
theorem cluster_mass_series {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef)
    (v : {v : ↥G.V // v.val ∉ P.D}) (N : ℕ) :
    let hv := G.vertex_cluster v.val.val v.val.property
    (∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |clusterMass A hv ε / ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε)) -
        ∑ n ∈ Finset.range (N + 1), clusterMassCoeff A P.h hv Q n * (ε : ℝ) ^ n| ≤
          C * (ε : ℝ) ^ (N + 1)) ∧
      clusterMassCoeff A P.h hv Q 0 = clusterMassLeading A P.h hv ∧
      ((∀ m : ↥A.minima, m.val ∈ v.val.val → U.U m.val ≠ P.h) →
        ∀ n : ℕ, clusterMassCoeff A P.h hv Q n = 0) := by
  classical
  dsimp only
  let hv := G.vertex_cluster v.val.val v.val.property
  let s := Finset.univ.filter fun m : ↥A.minima => m.val ∈ v.val.val
  let a := fun (m : ↥A.minima) (n : ℕ) => if U.U m.val = P.h then
    minimumMassLeading A m *
      massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) n else 0
  let mass := fun (m : ↥A.minima) (ε : Ioc (0 : ℝ) 1) =>
    ∫ x in A.ball m, gibbsDensity U.U ε x
  let scale := fun ε : Ioc (0 : ℝ) 1 =>
    (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε)
  have hcoeff (n : ℕ) : clusterMassCoeff A P.h hv Q n = ∑ m ∈ s, a m n := by
    unfold clusterMassCoeff
    rw [show Finset.univ.filter (fun m : ↥A.minima =>
      m.val ∈ v.val.val ∧ U.U m.val = P.h) = s.filter (fun m => U.U m.val = P.h) by
        ext m
        simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]]
    rw [Finset.sum_filter]
  have hlocal (m : ↥A.minima) : ∃ C η : ℝ, 0 < η ∧
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ η → m ∈ s →
        |mass m ε / scale ε - ∑ n ∈ Finset.range (N + 1), a m n * (ε : ℝ) ^ n| ≤
          C * (ε : ℝ) ^ (N + 1) := by
    by_cases hm : m ∈ s
    · have hmv := (Finset.mem_filter.mp hm).2
      by_cases hh : U.U m.val = P.h
      · obtain ⟨C, η, hη, hbound⟩ := minimum_ball_mass_expansion A m (Q m) N
        refine ⟨C, η, hη, fun ε hε _ => ?_⟩
        simpa only [mass, scale, a, hh, ite_eq_left, Finset.mul_sum, mul_assoc] using hbound ε hε
      · have hdepth : P.h ≤ U.U m.val := by
          apply P.nontarget_depth m
          intro w hw hmw
          obtain ⟨x, _, hx⟩ := hv
          obtain ⟨y, _, hy⟩ := G.vertex_cluster w (P.targets_subset hw)
          rw [hx] at hmv
          rw [hy] at hmw
          have hvw := (hx.trans (connectedComponentIn_eq hmv)).trans
            ((connectedComponentIn_eq hmw).symm.trans hy.symm)
          exact v.property (hvw ▸ hw)
        have hgap := lt_of_le_of_ne hdepth (Ne.symm hh)
        obtain ⟨C, η, hC, hη, hbound⟩ := higher_minimum_mass_bound P v m hmv hgap
        obtain ⟨B, _, hB⟩ := Analytic.inv_rpow_mul_exp_le (N + 1 : ℕ)
          (by positivity) (U.U m.val - P.h) (sub_pos.mpr hgap)
        refine ⟨C * B, η, hη, fun ε hε _ => ?_⟩
        have hpoly : Real.exp (-(U.U m.val - P.h) / ε) ≤ B * (ε : ℝ) ^ (N + 1) := by
          have hb := (hB ε).1
          rw [Real.rpow_neg ε.property.1.le, Real.rpow_natCast, inv_mul_eq_div] at hb
          exact (div_le_iff₀ (pow_pos ε.property.1 _)).mp hb
        simp only [a, ite_eq_right hh, zero_mul, Finset.sum_const_zero, sub_zero]
        exact (hbound ε hε).trans
          ((mul_le_mul_of_nonneg_left hpoly hC.le).trans_eq (mul_assoc _ _ _).symm)
    · exact ⟨0, 1, one_pos, fun _ _ hms => (hm hms).elim⟩
  refine ⟨?_, clusterMassCoeff_zero P Q v, ?_⟩
  · choose C η hη hbound using hlocal
    have hne : (Finset.univ : Finset ↥A.minima).Nonempty := ⟨P.m, Finset.mem_univ _⟩
    refine ⟨∑ m ∈ s, C m, Finset.univ.inf' hne η,
      (Finset.lt_inf'_iff hne).mpr (fun m _ => hη m), fun ε hε => ?_⟩
    have hsum : clusterMass A hv ε = ∑ m ∈ s, mass m ε := by
      have hballs : A.clusterBalls v.val.val = ⋃ m ∈ s, A.ball m := by
        ext x
        simp only [MinimumBalls.mem_clusterBalls, mem_iUnion, exists_prop, s,
          Finset.mem_filter, Finset.mem_univ, true_and]
      rw [clusterMass_eq_integral, hballs]
      exact integral_biUnion_finset s (fun _ _ => Metric.isClosed_closedBall.measurableSet)
        (fun _ _ _ _ hmn => A.disjoint hmn) (fun m _ =>
          (continuous_gibbsDensity U.smooth.continuous ε).continuousOn.integrableOn_compact
            (isCompact_closedBall _ _))
    have hseries : (∑ n ∈ Finset.range (N + 1),
        clusterMassCoeff A P.h hv Q n * (ε : ℝ) ^ n) =
        ∑ m ∈ s, ∑ n ∈ Finset.range (N + 1), a m n * (ε : ℝ) ^ n := by
      simp_rw [hcoeff, Finset.sum_mul]
      rw [Finset.sum_comm]
    change |clusterMass A hv ε / scale ε - _| ≤ _
    rw [hsum, Finset.sum_div, hseries, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm =>
      hbound m ε (hε.trans (Finset.inf'_le η (Finset.mem_univ m))) hm)
  · intro hempty n
    unfold clusterMassCoeff
    apply Finset.sum_eq_zero
    intro m hm
    exact ((hempty m (Finset.mem_filter.mp hm).2.1) (Finset.mem_filter.mp hm).2.2).elim

/-- Local minimum mass series and their sum at the common minimum height on each free cluster. -/
theorem cluster_mass_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) :
    ∃ Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef,
      (∀ (v : {v : ↥G.V // v.val ∉ P.D}) (m : ↥A.minima), m.val ∈ v.val.val →
        ∀ N : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |(∫ x in Metric.closedBall m.val (A.radius m), Real.exp (-U.U x / ε)) /
              ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-U.U m.val / ε)) -
            minimumMassLeading A m * ∑ n ∈ Finset.range (N + 1),
              massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) n *
                (ε : ℝ) ^ n| ≤ C * (ε : ℝ) ^ (N + 1)) ∧
      ∀ (v : {v : ↥G.V // v.val ∉ P.D}) (N : ℕ),
        let hv := G.vertex_cluster v.val.val v.val.property
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |clusterMass A hv ε / ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε)) -
            ∑ n ∈ Finset.range (N + 1), clusterMassCoeff A P.h hv Q n * (ε : ℝ) ^ n| ≤
              C * (ε : ℝ) ^ (N + 1) := by
  let Q (m : ↥A.minima) : (hessianMatrix U.U U.smooth m.val).PosDef :=
    Geometry.hessian_posDef_of_isLocalMin U m.val ((A.mem_minima m.val).mp m.property)
  refine ⟨Q, ?_, ?_⟩
  · intro _ m _ N
    exact minimum_ball_mass_expansion A m (Q m) N
  · intro v N
    exact (cluster_mass_series P Q v N).1

end EyringKramer.Multiwell.Mass

end
