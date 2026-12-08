/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.LoadObjects
public import EyringKramer.Multiwell.Foundations.FrozenBridges
public import EyringKramer.Multiwell.Foundations.Variational
public import EyringKramer.Multiwell.Foundations.GroundedEnergy
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods

import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Analytic.PoissonVariational
import EyringKramer.Multiwell.Analytic.LowCubeChains
import EyringKramer.Multiwell.Comparison.CapacityComparison
import EyringKramer.Multiwell.Comparison.FreeBallLoad
import EyringKramer.Multiwell.Comparison.LoadRemainder
import EyringKramer.Multiwell.Comparison.References
import EyringKramer.Multiwell.Comparison.ReferenceCubes
import EyringKramer.Multiwell.Comparison.StartingMass
import EyringKramer.Multiwell.Comparison.TargetDomain
import EyringKramer.Multiwell.Comparison.TargetSeparation
import EyringKramer.Multiwell.Comparison.TargetLoad
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Multiwell.Mass.ClusterExpansion
import EyringKramer.Multiwell.Network.Committor
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # The committor integral and the full exact network load -/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators

namespace EyringKramer.Multiwell.Comparison

private theorem load_mass_measure {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (A : MinimumBalls L) {v : Set (EuclideanSpace ℝ (Fin d))}
    (hv : IsCluster L v) (ε : Ioc (0 : ℝ) 1) :
    (gibbs U.U ε).real (A.clusterBalls v) = clusterMass A hv ε := by
  rw [clusterMass_eq_integral, gibbs_eq_withDensity,
    TauCeti.MeasureTheory.measureReal_withDensity_ofReal
      (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le)
      (A.measurableSet_clusterBalls v).nullMeasurableSet
      (continuous_gibbsDensity U.smooth.continuous ε).measurable.aemeasurable]

private theorem load_free_balls_disjoint {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) :
    Pairwise (fun v w : {v : ↥G.V // v.val ∉ P.D} =>
      Disjoint (A.clusterBalls v.val.val) (A.clusterBalls w.val.val)) := by
  intro v w hne
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨m, hm, hxm⟩ := A.mem_clusterBalls.mp hx
  obtain ⟨n, hn, hxn⟩ := A.mem_clusterBalls.mp hy
  have hmn : m = n := by
    by_contra h
    exact disjoint_left.mp (A.disjoint h) hxm hxn
  obtain ⟨a, _, hv⟩ := G.vertex_cluster v.val.val v.val.property
  obtain ⟨b, _, hw⟩ := G.vertex_cluster w.val.val w.val.property
  have heq : v.val.val = w.val.val :=
    (hv.trans (connectedComponentIn_eq (hv ▸ hm))).trans
      (hw.trans (connectedComponentIn_eq (hw ▸ (hmn ▸ hn)))).symm
  exact hne (Subtype.ext (Subtype.ext heq))

/-- A finite cover estimate, using the closed free balls and no boundary subtraction. -/
private theorem load_cover_error {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) (t : ℝ) (ε : Ioc (0 : ℝ) 1)
    [IsFiniteMeasure (gibbs U.U ε)]
    (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (c : {v : ↥G.V // v.val ∉ P.D} → ℝ)
    (hi : Integrable q (gibbs U.U ε))
    (hn : ∀ᵐ x ∂gibbs U.U ε, 0 ≤ q x)
    (hz : ∀ᵐ x ∂gibbs U.U ε, x ∈ absorbingSet P → q x = 0)
    (hR : MeasurableSet (loadRemainder P t))
    (hT : ∀ v : ↥P.D, MeasurableSet (perforatedTarget A v.val t)) :
    |(∫ x, q x ∂gibbs U.U ε) -
      ∑ v, clusterMass A (G.vertex_cluster v.val.val v.val.property) ε * c v| ≤
      (∑ v : {v : ↥G.V // v.val ∉ P.D},
        ∫ x in A.clusterBalls v.val.val, |q x - c v| ∂gibbs U.U ε) +
      (∑ v : ↥P.D, ∫ x in perforatedTarget A v.val t, q x ∂gibbs U.U ε) +
      ∫ x in loadRemainder P t, q x ∂gibbs U.U ε := by
  classical
  let I := {v : ↥G.V // v.val ∉ P.D}
  let S := ⋃ v : I, A.clusterBalls v.val.val
  have hS : MeasurableSet S := MeasurableSet.iUnion fun v =>
    A.measurableSet_clusterBalls v.val.val
  have hsplit : (∫ x, q x ∂gibbs U.U ε) =
      (∑ v : I, ∫ x in A.clusterBalls v.val.val, q x ∂gibbs U.U ε) +
        ∫ x in Sᶜ, q x ∂gibbs U.U ε := by
    rw [← integral_iUnion_fintype
      (fun v : I => A.measurableSet_clusterBalls v.val.val)
      (load_free_balls_disjoint P) (fun _ => hi.integrableOn)]
    exact (integral_add_compl hS hi).symm
  have hfree (v : I) :
      |(∫ x in A.clusterBalls v.val.val, q x ∂gibbs U.U ε) -
        clusterMass A (G.vertex_cluster v.val.val v.val.property) ε * c v| ≤
      ∫ x in A.clusterBalls v.val.val, |q x - c v| ∂gibbs U.U ε := by
    rw [← load_mass_measure A _ ε, ← smul_eq_mul, ← setIntegral_const,
      ← integral_sub hi.integrableOn (integrable_const (c v))]
    exact abs_integral_le_integral_abs
  let F := fun x => (∑ v : ↥P.D, (perforatedTarget A v.val t).indicator q x) +
    (loadRemainder P t).indicator q x
  have hFi : Integrable F (gibbs U.U ε) :=
    (integrable_finsetSum _ (fun v _ => hi.indicator (hT v))).add (hi.indicator hR)
  have hpoint : ∀ᵐ x ∂gibbs U.U ε, x ∈ Sᶜ → q x ≤ F x := by
    filter_upwards [hn, hz] with x hx hzx hxS
    have hind (s : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ s.indicator q x :=
      Set.indicator_apply_nonneg (fun _ => hx)
    have hnon (v : ↥P.D) : 0 ≤ (perforatedTarget A v.val t).indicator q x :=
      hind _
    have hnonR : 0 ≤ (loadRemainder P t).indicator q x :=
      hind _
    by_cases hxt : ∃ v : ↥P.D, x ∈ targetCut U v.val t
    · obtain ⟨v, hv⟩ := hxt
      by_cases hxb : x ∈ A.clusterBalls v.val
      · have hxB : x ∈ absorbingSet P := by
          rw [absorbingSet_eq_closedBallUnion]
          obtain ⟨m, hm, hxm⟩ := A.mem_clusterBalls.mp hxb
          exact mem_closedBallUnion.mpr ⟨m, ⟨v.val, v.property, hm⟩, hxm⟩
        rw [hzx hxB]
        exact add_nonneg (Finset.sum_nonneg fun w _ => hnon w) hnonR
      · have hp : x ∈ perforatedTarget A v.val t := ⟨hv, hxb⟩
        have hle := Finset.single_le_sum (fun w _ => hnon w) (Finset.mem_univ v)
        rw [indicator_of_mem hp] at hle
        exact hle.trans (le_add_of_nonneg_right hnonR)
    · have hxR : x ∈ loadRemainder P t := by
        intro h
        rcases h with h | h
        · obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp h
          exact hxt ⟨⟨v, hv⟩, hxv⟩
        · obtain ⟨v, hv⟩ := mem_iUnion.mp h
          exact hxS (mem_iUnion.mpr ⟨v, interior_subset hv⟩)
      dsimp only [F]
      rw [indicator_of_mem hxR]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun w _ => hnon w)
  have hout : (∫ x in Sᶜ, q x ∂gibbs U.U ε) ≤
      (∑ v : ↥P.D, ∫ x in perforatedTarget A v.val t, q x ∂gibbs U.U ε) +
        ∫ x in loadRemainder P t, q x ∂gibbs U.U ε := by
    calc
      _ ≤ ∫ x in Sᶜ, F x ∂gibbs U.U ε :=
        setIntegral_mono_on_ae hi.integrableOn hFi.integrableOn hS.compl hpoint
      _ ≤ ∫ x, F x ∂gibbs U.U ε := by
        apply setIntegral_le_integral hFi
        filter_upwards [hn] with x hx
        have hind (s : Set (EuclideanSpace ℝ (Fin d))) : 0 ≤ s.indicator q x :=
          Set.indicator_apply_nonneg (fun _ => hx)
        exact add_nonneg (Finset.sum_nonneg fun v _ => hind _) (hind _)
      _ = _ := by
        rw [integral_add (integrable_finsetSum _ (fun v _ => hi.indicator (hT v)))
          (hi.indicator hR), integral_finsetSum _ (fun v _ => hi.indicator (hT v))]
        simp only [integral_indicator, hT, hR]
  rw [hsplit]
  calc
    _ = |(∑ v : I, ((∫ x in A.clusterBalls v.val.val, q x ∂gibbs U.U ε) -
        clusterMass A (G.vertex_cluster v.val.val v.val.property) ε * c v)) +
          ∫ x in Sᶜ, q x ∂gibbs U.U ε| := by rw [Finset.sum_sub_distrib]; congr 1; ring
    _ ≤ (∑ v : I, |(∫ x in A.clusterBalls v.val.val, q x ∂gibbs U.U ε) -
        clusterMass A (G.vertex_cluster v.val.val v.val.property) ε * c v|) +
          ∫ x in Sᶜ, q x ∂gibbs U.U ε := by
      exact (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _)
        (le_of_eq (abs_of_nonneg (integral_nonneg_of_ae (ae_restrict_of_ae hn)))))
    _ ≤ _ := by
      simpa only [add_assoc] using add_le_add (Finset.sum_le_sum fun v _ => hfree v) hout

private theorem load_absorb_power (d : ℕ) (h p r : ℝ)
    (hp : 0 ≤ (d : ℝ) / 2 - p) (hr : 0 < r) :
    ∃ B > 0, ∀ ε : Ioc (0 : ℝ) 1,
      (ε : ℝ) ^ p * Real.exp (-h / ε) * Real.exp (-r / ε) ≤
        B * ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-h / ε)) *
          Real.exp (-(r / 2) / ε) := by
  obtain ⟨B, hB, hb⟩ := Analytic.inv_rpow_mul_exp_le ((d : ℝ) / 2 - p) hp
    (r / 2) (half_pos hr)
  refine ⟨B, hB, fun ε => ?_⟩
  have heq : (ε : ℝ) ^ ((d : ℝ) / 2) *
      (ε : ℝ) ^ (-((d : ℝ) / 2 - p)) = (ε : ℝ) ^ p := by
    rw [← Real.rpow_add ε.property.1]
    congr 1
    ring
  calc
    _ = ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-h / ε)) *
        ((ε : ℝ) ^ (-((d : ℝ) / 2 - p)) * Real.exp (-r / ε)) := by
      rw [mul_mul_mul_comm, heq, mul_assoc]
    _ ≤ ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-h / ε)) *
        (B * Real.exp (-(r / 2) / ε)) := by
      exact mul_le_mul_of_nonneg_left ((hb ε).2 r (r / 2) (by ring))
        (mul_nonneg (Real.rpow_pos_of_pos ε.property.1 _).le (Real.exp_pos _).le)
    _ = _ := by ring

private theorem load_mass_upper {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (v : {v : ↥G.V // v.val ∉ P.D}) :
    ∃ B ε₀ : ℝ, 0 < B ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      clusterMass A (G.vertex_cluster v.val.val v.val.property) ε ≤
        B * ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε)) := by
  obtain ⟨Q, _, hs⟩ := Mass.cluster_mass_expansion P
  obtain ⟨C, ε₀, hε₀, hb⟩ := hs v 0
  let a := clusterMassCoeff A P.h (G.vertex_cluster v.val.val v.val.property) Q 0
  refine ⟨|a| + |C| + 1, ε₀, by positivity, hε₀, fun ε hε => ?_⟩
  let M := (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε)
  have hM : 0 < M := mul_pos (Real.rpow_pos_of_pos ε.property.1 _) (Real.exp_pos _)
  have he : |clusterMass A (G.vertex_cluster v.val.val v.val.property) ε / M - a| ≤
      C * (ε : ℝ) := by
    simpa only [M, a, Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one, pow_one]
      using hb ε hε
  have hC : C * (ε : ℝ) ≤ |C| :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) ε.property.1.le).trans
      (mul_le_of_le_one_right (abs_nonneg _) ε.property.2)
  apply (div_le_iff₀ hM).mp
  linarith only [(le_abs_self _).trans (he.trans hC), le_abs_self a]

/-- The full committor load agrees with the exact grounded network load at the mass scale. -/
theorem committor_integral_network_load {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) (N : SaddleNeighborhoods A P.h)
    (κ : Ioc (0 : ℝ) 1 → ↥G.E → ℝ)
    (hκ : ∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e))
    (q : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ)
    (gq : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hq : ∀ ε, IsBallCommittor U.U ε (A.ball P.m) (absorbingSet P) (q ε) (gq ε))
    (cstar : Ioc (0 : ℝ) 1 → {v : ↥G.V // v.val ∉ P.D} → ℝ)
    (hu : ∀ ε, cstar ε P.u = 1)
    (hmin : ∀ ε (w : {v : ↥G.V // v.val ∉ P.D} → ℝ), w P.u = 1 →
      networkEnergy G P.D (κ ε) (cstar ε) ≤ networkEnergy G P.D (κ ε) w) :
    (∀ ε : Ioc (0 : ℝ) 1,
      clusterMass A (G.vertex_cluster P.u.val.val P.u.val.property) ε ≤
        (∑ v, clusterMass A (G.vertex_cluster v.val.val v.val.property) ε * cstar ε v)) ∧
    ∃ C δ ε₀ : ℝ, 0 < C ∧ 0 < δ ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |(∫ x, q ε x ∂(gibbs U.U ε)) -
        (∑ v, clusterMass A (G.vertex_cluster v.val.val v.val.property) ε * cstar ε v)| ≤
          C * ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε)) * Real.exp (-δ / ε) ∧
      ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε)) ≤
        C * (∑ v, clusterMass A (G.vertex_cluster v.val.val v.val.property) ε * cstar ε v) := by
  classical
  let I := {v : ↥G.V // v.val ∉ P.D}
  let mass (ε : Ioc (0 : ℝ) 1) (v : I) :=
    clusterMass A (G.vertex_cluster v.val.val v.val.property) ε
  let M (ε : Ioc (0 : ℝ) 1) := (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε)
  have hM (ε : Ioc (0 : ℝ) 1) : 0 < M ε :=
    mul_pos (Real.rpow_pos_of_pos ε.property.1 _) (Real.exp_pos _)
  have hm (ε : Ioc (0 : ℝ) 1) (v : I) : 0 ≤ mass ε v := by
    unfold mass clusterMass
    exact integral_nonneg fun _ => (Real.exp_pos _).le
  have hrange (ε : Ioc (0 : ℝ) 1) (v : I) : cstar ε v ∈ Icc (0 : ℝ) 1 := by
    have hw (e : ↥G.E) : 0 < κ ε e :=
      LocalSaddle.saddle_conductance_pos (N.box e.val) ε (κ ε e) (hκ ε e)
    obtain ⟨c, hc, hcmin, hunique, hrange, _⟩ :=
      Network.exists_unique_network_committor G P.D P.targets_subset P.targets_nonempty
        P.u (κ ε) hw
    have heq : cstar ε = c := hunique _ (hu ε)
      (le_antisymm (hmin ε c hc) (hcmin _ (hu ε)))
    exact heq ▸ hrange v
  have hstart (ε : Ioc (0 : ℝ) 1) : mass ε P.u ≤ ∑ v : I, mass ε v * cstar ε v := by
    have hs := Finset.single_le_sum (f := fun v : I => mass ε v * cstar ε v)
      (fun v _ => mul_nonneg (hm ε v) (hrange ε v).1) (Finset.mem_univ P.u)
    simpa only [hu ε, mul_one] using hs
  refine ⟨hstart, ?_⟩
  obtain ⟨_, a, _, εa, ha, _, hεa, hstartmass⟩ :=
    starting_cluster_mass_pos_and_comparable P
  obtain ⟨ref, hminRef, hstartRef, hclimb⟩ := exists_reference_minima P N
  obtain ⟨η₀, hη₀, hmean⟩ := capacity_and_committor_network_error P N ref hminRef
    hstartRef κ hκ q gq hq cstar hu hmin
  have hI : (Finset.univ : Finset I).Nonempty := ⟨P.u, Finset.mem_univ _⟩
  let gap (v : I) := L.H - P.h - referenceClimb v.val (ref v.val)
  have hgap (v : I) : 0 < gap v := sub_pos.mpr ((hclimb v.val).2 v.property)
  let η := min η₀ (Finset.univ.inf' hI gap) / 2
  have hη : 0 < η := half_pos (lt_min hη₀
    ((Finset.lt_inf'_iff hI).mpr fun v _ => hgap v))
  have hη₀lt : η < η₀ := by
    have := min_le_left η₀ (Finset.univ.inf' hI gap)
    dsimp only [η]
    linarith only [this, hη₀]
  have hηgap (v : I) : η < gap v := by
    have hle := (min_le_right η₀ (Finset.univ.inf' hI gap)).trans
      (Finset.inf'_le gap (Finset.mem_univ v))
    dsimp only [η]
    linarith only [hle, hgap v]
  let Q : ∀ v : ↥G.V, ReferenceCube (ref v).val η :=
    fun v => (exists_reference_cube (ref v).val η hη).some
  obtain ⟨Cc, δc, εc, hCc, hδc, hεc, hmean⟩ := hmean η hη hη₀lt Q
  choose Cf εf hCf hεf hfree using fun v : I =>
    free_ball_committor_l1_deviation P N v (ref v.val) (hminRef v.val) η hη
      (by have := hηgap v; dsimp only [gap] at this; linarith only [this])
      (Q v.val) q gq hq
  let r (v : I) := (L.H - P.h - referenceClimb v.val (ref v.val) - η) / 2
  have hr (v : I) : 0 < r v := by
    have := hηgap v
    dsimp only [gap] at this
    dsimp only [r]
    linarith only [this]
  choose Bf hBf habsorbF using fun v : I =>
    load_absorb_power d P.h ((d : ℝ) / 4 - 1 / 2) (r v)
      (by have := Nat.cast_nonneg (α := ℝ) d; linarith only [this]) (hr v)
  choose Bm εm hBm hεm hmass using fun v : I => load_mass_upper P v
  let t := (N.s + L.H) / 2
  have hst : N.s < t := by dsimp only [t]; linarith only [N.below_H]
  have htH : t < L.H := by dsimp only [t]; linarith only [N.below_H]
  let b := (N.s + t) / 2
  have hsb : N.s < b := by dsimp only [b]; linarith only [hst]
  have hbt : b < t := by dsimp only [b]; linarith only [hst]
  obtain ⟨b', hbb', hb't⟩ := exists_between hbt
  have hd : Disjoint (Iic b) (Ici b') :=
    disjoint_left.mpr fun _ hy hy' => hbb'.not_ge (hy'.trans hy)
  obtain ⟨τ, hτ, _, hzero, hone⟩ :=
    exists_contDiff_zero_iff_one_iff_of_isClosed isClosed_Iic isClosed_Ici hd
  have hτ₀ : EqOn τ 0 (Iic b) := fun y hy => (hzero y).mp hy
  have hτ₁ : ∀ᶠ y in 𝓝 t, τ y = 1 := by
    filter_upwards [lt_mem_nhds hb't] with y hy
    exact (hone y).mp hy.le
  let β := (b - P.h) / 2
  have hhb : P.h < b := N.above_h.trans hsb
  have hβ : 0 < β := half_pos (sub_pos.mpr hhb)
  have hβb : β < b - P.h := by dsimp only [β]; linarith only [hhb]
  let rt := b - β - P.h
  have hrt : 0 < rt := sub_pos.mpr (by linarith only [hβb])
  choose Ct hCt htarget using fun v : ↥P.D =>
    target_committor_integral_le_exp P N t hst htH v.val v.property b hsb hbt
      τ hτ hτ₀ hτ₁ β hβ hβb q gq hq
  obtain ⟨Bt, hBt, habsorbT⟩ := load_absorb_power d P.h 0 rt (by
    simpa only [sub_zero] using div_nonneg (Nat.cast_nonneg d) (by norm_num : (0 : ℝ) ≤ 2)) hrt
  obtain ⟨hclosed, _, Cr, rr, hCr, hrr, hrem⟩ :=
    committor_load_remainder_gap P N t hst htH q gq hq
  obtain ⟨Br, hBr, habsorbR⟩ := load_absorb_power d P.h 0 rr (by
    simpa only [sub_zero] using div_nonneg (Nat.cast_nonneg d) (by norm_num : (0 : ℝ) ≤ 2)) hrr
  let δ := min δc (min (rt / 2) (min (rr / 2)
    (Finset.univ.inf' hI (fun v => r v / 2))))
  have hδ : 0 < δ := lt_min hδc (lt_min (half_pos hrt) (lt_min (half_pos hrr)
    ((Finset.lt_inf'_iff hI).mpr fun v _ => half_pos (hr v))))
  let D := (∑ v : I, Cf v * Bf v) + (∑ v : I, Bm v * Cc) +
    (∑ v : ↥P.D, Ct v * Bt) + Cr * Br
  have hD : 0 ≤ D := by
    dsimp only [D]
    exact add_nonneg (add_nonneg (add_nonneg
      (Finset.sum_nonneg fun v _ => mul_nonneg (hCf v).le (hBf v).le)
      (Finset.sum_nonneg fun v _ => mul_nonneg (hBm v).le hCc.le))
      (Finset.sum_nonneg fun v _ => mul_nonneg (hCt v).le hBt.le)) (mul_nonneg hCr.le hBr.le)
  let C := D + 1 / a + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  let ε₀ := min εa (min εc (min (Finset.univ.inf' hI εf) (Finset.univ.inf' hI εm)))
  have hε₀ : 0 < ε₀ := lt_min hεa (lt_min hεc (lt_min
    ((Finset.lt_inf'_iff hI).mpr fun v _ => hεf v)
    ((Finset.lt_inf'_iff hI).mpr fun v _ => hεm v)))
  refine ⟨C, δ, ε₀, hC, hδ, hε₀, fun ε hε => ?_⟩
  have hsmallc : (ε : ℝ) ≤ εc := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsmallf (v : I) : (ε : ℝ) ≤ εf v := hε.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_left _ _).trans (Finset.inf'_le εf (Finset.mem_univ v)))))
  have hsmallm (v : I) : (ε : ℝ) ≤ εm v := hε.trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (Finset.inf'_le εm (Finset.mem_univ v)))))
  have hdecay {s : ℝ} (hs : δ ≤ s) : Real.exp (-s / (ε : ℝ)) ≤ Real.exp (-δ / ε) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hs) ε.property.1.le)
  have hδc' : δ ≤ δc := min_le_left _ _
  have hδt : δ ≤ rt / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδr : δ ≤ rr / 2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hδf (v : I) : δ ≤ r v / 2 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans
      (Finset.inf'_le (fun v => r v / 2) (Finset.mem_univ v))))
  let Z := M ε * Real.exp (-δ / ε)
  have hZ : 0 ≤ Z := mul_nonneg (hM ε).le (Real.exp_pos _).le
  have hfb (v : I) :
      (∫ x in A.clusterBalls v.val.val, |q ε x - referenceMean (Q v.val).cube.set (q ε)|
        ∂gibbs U.U ε) ≤ (Cf v * Bf v) * Z := by
    have hf := hfree v ε (hsmallf v)
    have heq : -(L.H - P.h - referenceClimb v.val (ref v.val) - η) /
        (2 * (ε : ℝ)) = -r v / ε := by dsimp only [r]; ring
    rw [heq] at hf
    calc
      _ ≤ Cf v * ((ε : ℝ) ^ ((d : ℝ) / 4 - 1 / 2) * Real.exp (-P.h / ε) *
          Real.exp (-r v / ε)) := by simpa only [mul_assoc] using hf
      _ ≤ Cf v * (Bf v * M ε * Real.exp (-(r v / 2) / ε)) :=
        mul_le_mul_of_nonneg_left (habsorbF v ε) (hCf v).le
      _ ≤ (Cf v * Bf v) * Z := by
        dsimp only [Z]
        calc
          _ = (Cf v * Bf v) * M ε * Real.exp (-(r v / 2) / ε) := by ring
          _ ≤ _ := by
            simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hdecay (hδf v))
              (mul_nonneg (mul_nonneg (hCf v).le (hBf v).le) (hM ε).le)
  have htarg (v : ↥P.D) :
      (∫ x in perforatedTarget A v.val t, q ε x ∂gibbs U.U ε) ≤ (Ct v * Bt) * Z := by
    have heq : Real.exp (-(b - β) / (ε : ℝ)) =
        Real.exp (-P.h / ε) * Real.exp (-rt / ε) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [rt]
      ring
    calc
      _ ≤ Ct v * Real.exp (-(b - β) / ε) := htarget v ε
      _ ≤ Ct v * (Bt * M ε * Real.exp (-(rt / 2) / ε)) := by
        rw [heq]
        exact mul_le_mul_of_nonneg_left (by
          simpa only [Real.rpow_zero, one_mul] using habsorbT ε) (hCt v).le
      _ ≤ (Ct v * Bt) * Z := by
        dsimp only [Z]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hdecay hδt)
          (mul_nonneg (mul_nonneg (hCt v).le hBt.le) (hM ε).le)
  have hremain : (∫ x in loadRemainder P t, q ε x ∂gibbs U.U ε) ≤ (Cr * Br) * Z := by
    have heq : Real.exp (-(P.h + rr) / (ε : ℝ)) =
        Real.exp (-P.h / ε) * Real.exp (-rr / ε) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ Cr * Real.exp (-(P.h + rr) / ε) := hrem ε
      _ ≤ Cr * (Br * M ε * Real.exp (-(rr / 2) / ε)) := by
        rw [heq]
        exact mul_le_mul_of_nonneg_left (by
          simpa only [Real.rpow_zero, one_mul] using habsorbR ε) hCr.le
      _ ≤ (Cr * Br) * Z := by
        dsimp only [Z]
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hdecay hδr)
          (mul_nonneg (mul_nonneg hCr.le hBr.le) (hM ε).le)
  let : IsFiniteMeasure (gibbs U.U ε) := Analytic.isFiniteMeasure_gibbs U ε
  have hi : Integrable (q ε) (gibbs U.U ε) := (hq ε).1.1.2.1.integrable (by norm_num)
  have hunit : ∀ᵐ x ∂gibbs U.U ε, q ε x ∈ Icc (0 : ℝ) 1 :=
    gibbs_absolutelyContinuous U.U ε
    (Analytic.committor_ae_mem_unit_interval U P.m.val (A.radius P.m) (A.radius_pos P.m)
      (absorbingSet P) (Geometry.absorbingSet_isMinimumBallTarget P)
      (Geometry.starting_ball_disjoint_absorbingSet P) ε (q ε) (gq ε) (hq ε))
  have hcover := load_cover_error P t ε (q ε)
    (fun v : I => referenceMean (Q v.val).cube.set (q ε)) hi
    (hunit.mono fun _ hx => hx.1)
    (gibbs_absolutelyContinuous U.U ε (hq ε).1.2.2) hclosed.measurableSet
    (fun v => (smooth_perforated_target_cut P N t hst htH v.val v.property).2.2.2.1.1.measurableSet)
  have hreplace : |(∑ v : I, mass ε v * referenceMean (Q v.val).cube.set (q ε)) -
      (∑ v : I, mass ε v * cstar ε v)| ≤ (∑ v : I, Bm v * Cc) * Z := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ v : I, |mass ε v * referenceMean (Q v.val).cube.set (q ε) -
          mass ε v * cstar ε v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ v : I, (Bm v * Cc) * Z := by
        apply Finset.sum_le_sum
        intro v _
        rw [← mul_sub, abs_mul, abs_of_nonneg (hm ε v)]
        have hc := (hmean ε hsmallc).2 v.val
        rw [extendGrounded, dite_eq_left v.property] at hc
        calc
          _ ≤ (Bm v * M ε) * (Cc * Real.exp (-δc / ε)) :=
            mul_le_mul (hmass v ε (hsmallm v)) hc (abs_nonneg _)
              (mul_nonneg (hBm v).le (hM ε).le)
          _ ≤ (Bm v * Cc) * Z := by
            dsimp only [Z]
            calc
              _ = (Bm v * Cc) * M ε * Real.exp (-δc / ε) := by ring
              _ ≤ _ := by
                simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hdecay hδc')
                  (mul_nonneg (mul_nonneg (hBm v).le hCc.le) (hM ε).le)
      _ = _ := (Finset.sum_mul _ _ _).symm
  constructor
  · have hb := add_le_add (add_le_add (Finset.sum_le_sum (s := Finset.univ) fun v _ => hfb v)
      (Finset.sum_le_sum (s := Finset.univ) fun v _ => htarg v)) hremain
    simp only [← Finset.sum_mul] at hb
    have htotal := (abs_sub_le (∫ x, q ε x ∂gibbs U.U ε)
      (∑ v : I, mass ε v * referenceMean (Q v.val).cube.set (q ε))
      (∑ v : I, mass ε v * cstar ε v)).trans (add_le_add (hcover.trans hb) hreplace)
    have hDC : D ≤ C := by
      dsimp only [C]
      have hp := (one_div_pos.mpr ha).le
      linarith only [hp]
    change |(∫ x, q ε x ∂gibbs U.U ε) - ∑ v : I, mass ε v * cstar ε v| ≤ C * M ε *
      Real.exp (-δ / ε)
    calc
      _ ≤ ((∑ v : I, Cf v * Bf v) * Z + (∑ v : ↥P.D, Ct v) * Bt * Z + Cr * Br * Z) +
          (∑ v : I, Bm v * Cc) * Z := htotal
      _ = D * Z := by dsimp only [D]; simp only [← Finset.sum_mul]; ring
      _ ≤ C * Z := mul_le_mul_of_nonneg_right hDC hZ
      _ = _ := by dsimp only [Z]; ring
  · have hl := ((hstartmass ε (hε.trans (min_le_left _ _))).1).trans (hstart ε)
    have hCa : 1 / a ≤ C := by dsimp only [C]; linarith only [hD]
    have hload : 0 ≤ ∑ v : I, mass ε v * cstar ε v :=
      Finset.sum_nonneg fun v _ => mul_nonneg (hm ε v) (hrange ε v).1
    calc
      M ε ≤ (1 / a) * (∑ v : I, mass ε v * cstar ε v) := by
        rw [one_div_mul_eq_div]
        exact (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hl)
      _ ≤ C * (∑ v : I, mass ε v * cstar ε v) :=
        mul_le_mul_of_nonneg_right hCa hload

end EyringKramer.Multiwell.Comparison

end
