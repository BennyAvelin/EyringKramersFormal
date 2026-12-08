/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.LoadObjects
import EyringKramer.Multiwell.Comparison.ClusterBalls
public import EyringKramer.Multiwell.Analytic.DirichletData
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Frozen.Defs.IsSmoothBoundedDomain
import EyringKramer.Multiwell.Geometry.ConnectingLevels
import EyringKramer.Multiwell.Geometry.RegularLevels
import EyringKramer.Multiwell.Geometry.Sublevels
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Topology.Frontier

/-! # Smooth target cuts and their perforations -/

public noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Comparison

private theorem target_cut_geometry {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} {h : ℝ} (N : SaddleNeighborhoods A h)
    (t : ℝ) (hst : N.s < t) (htH : t < L.H)
    (v : Set (EuclideanSpace ℝ (Fin d))) (hv : IsCluster L v) :
    IsSmoothBoundedDomain (targetCut U v t) ∧
      frontier (targetCut U v t) ⊆ {x | U.U x = t} ∧
      A.clusterBalls v ⊆ targetCut U v t := by
  have hconn := (Geometry.connecting_level_of_neighborhoods N v hv).1 t ⟨hst.le, htH⟩
  obtain ⟨x, hx⟩ := hconn.nonempty
  obtain ⟨a, ha, hva⟩ := hv
  have hvH : v ⊆ {y | U.U y < L.H} :=
    hva ▸ connectedComponentIn_subset _ _
  have heq : targetCut U v t = connectedComponentIn {y | U.U y < t} x := by
    apply Subset.antisymm
    · exact hconn.isPreconnected.subset_connectedComponentIn hx inter_subset_right
    · refine subset_inter ?_ (connectedComponentIn_subset _ _)
      rw [hva] at hx ⊢
      rw [connectedComponentIn_eq hx.1]
      exact connectedComponentIn_mono x (fun y hy => lt_trans hy htH)
  have hb : Bornology.IsBounded (connectedComponentIn {y | U.U y < t} x) :=
    (Geometry.isCompact_sublevel U t).isBounded.subset
      (fun y hy => (show U.U y < t from connectedComponentIn_subset _ _ hy).le)
  have hfront :=
    (Geometry.sublevel_component_geometry U.U U.smooth
      (Geometry.isCompact_sublevel U) t x hx.2).2.1
  have hreg : ∀ y ∈ frontier (connectedComponentIn {y | U.U y < t} x),
      fderiv ℝ U.U y ≠ 0 := by
    intro y hy hzero
    have hyt := hfront y hy
    have := N.above_critical y hzero (hyt.trans_lt htH)
    exact (not_lt_of_ge hst.le) (hyt ▸ this)
  obtain ⟨hsmooth, hlevel⟩ :=
    (Geometry.regular_point_and_component_geometry U.U U.smooth).2 t x hx.2 hb hreg
  refine ⟨heq ▸ hsmooth, heq ▸ hlevel, ?_⟩
  intro y hy
  obtain ⟨m, hm, hym⟩ := A.mem_clusterBalls.mp hy
  have hmH : U.U m.val < L.H := hvH hm
  refine ⟨?_, lt_trans (N.above_balls m hmH hym) hst⟩
  have hmv : v = connectedComponentIn {y | U.U y < L.H} m.val := by
    rw [hva] at hm ⊢
    exact connectedComponentIn_eq hm
  rw [hmv]
  exact A.below m hmH hym

private theorem smooth_cut_remove_balls {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (A : MinimumBalls L)
    (v Q : Set (EuclideanSpace ℝ (Fin d))) (hQ : IsSmoothBoundedDomain Q)
    (hballs : A.clusterBalls v ⊆ Q) : Analytic.IsSmoothBoundedOpen (Q \ A.clusterBalls v) := by
  classical
  have hopen := hQ.1.sdiff (A.isClosed_clusterBalls v)
  refine ⟨hopen, hQ.2.2.1.subset sdiff_subset, ?_⟩
  intro x hx
  rw [hQ.1.frontier_sdiff_of_isClosed (A.isClosed_clusterBalls v) hballs] at hx
  rcases hx with hxQ | hxF
  · have hxF : x ∉ A.clusterBalls v := by
      intro hxBalls
      exact hxQ.2 (mem_interior_iff_mem_nhds.mpr (hQ.1.mem_nhds (hballs hxBalls)))
    obtain ⟨W, hW, φ, hφ, hderiv, hlocal⟩ := hQ.2.2.2 x hxQ
    let O := interior W \ A.clusterBalls v
    refine ⟨O, isOpen_interior.sdiff (A.isClosed_clusterBalls v),
      ⟨mem_interior_iff_mem_nhds.mpr hW, hxF⟩, φ, hφ, ?_, ?_⟩
    · intro y hy hz
      apply hderiv y (interior_subset hy.1)
      rw [← toDual_gradient, hz, map_zero]
    · intro y hy
      exact ⟨fun h => (hlocal y (interior_subset hy.1)).mp h.1,
        fun h => ⟨(hlocal y (interior_subset hy.1)).mpr h, hy.2⟩⟩
  · have hxBalls : x ∈ A.clusterBalls v :=
      (A.isClosed_clusterBalls v).closure_eq ▸ hxF.1
    obtain ⟨m, hm, hxm⟩ := A.mem_clusterBalls.mp hxBalls
    let F := closedBallUnion (fun n : ↥A.minima => n.val) A.radius
      {n | n.val ∈ v ∧ n ≠ m}
    have hFc : IsClosed F := (isCompact_closedBallUnion _ _ _).isClosed
    have hxF' : x ∉ F := by
      rintro hxF'
      obtain ⟨n, hn, hxn⟩ := mem_closedBallUnion.mp hxF'
      exact disjoint_left.mp (A.disjoint hn.2) hxn hxm
    have hxc : x ≠ m.val := by
      intro h
      have hsub : Metric.ball m.val (A.radius m) ⊆ A.clusterBalls v :=
        fun _ hy => A.mem_clusterBalls.mpr ⟨m, hm, Metric.ball_subset_closedBall hy⟩
      exact hxF.2 (interior_maximal hsub Metric.isOpen_ball
        (h ▸ Metric.mem_ball_self (A.radius_pos m)))
    let O := (Q \ F) ∩ {m.val}ᶜ
    have hO : IsOpen O := (hQ.1.sdiff hFc).inter isOpen_compl_singleton
    refine ⟨O, hO, ⟨⟨hballs (A.mem_clusterBalls.mpr ⟨m, hm, hxm⟩), hxF'⟩, hxc⟩,
      (fun y => A.radius m ^ 2 - ‖y - m.val‖ ^ 2),
      contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ), ?_, ?_⟩
    · intro y hy
      change gradient (fun z => A.radius m ^ 2 + -(fun w => ‖w - m.val‖ ^ 2) z) y ≠ 0
      rw [TauCeti.gradient_const_add]
      change gradient (-(fun z => ‖z - m.val‖ ^ 2)) y ≠ 0
      rw [TauCeti.gradient_neg, TauCeti.gradient_norm_sq_sub]
      exact neg_ne_zero.mpr (smul_ne_zero two_ne_zero (sub_ne_zero.mpr hy.2))
    · intro y hy
      have hmem : y ∈ A.clusterBalls v ↔ y ∈ A.ball m := by
        constructor
        · intro hyF
          obtain ⟨n, hn, hyn⟩ := A.mem_clusterBalls.mp hyF
          by_cases hnm : n = m
          · simpa only [hnm] using hyn
          · exact (hy.1.2 (mem_closedBallUnion.mpr ⟨n, ⟨hn, hnm⟩, hyn⟩)).elim
        · intro hym
          exact A.mem_clusterBalls.mpr ⟨m, hm, hym⟩
      change (y ∈ Q ∧ y ∉ A.clusterBalls v) ↔ _
      rw [and_iff_right hy.1.1, hmem]
      change (¬dist y m.val ≤ A.radius m) ↔ _
      rw [not_le, dist_eq_norm, sub_neg,
        sq_lt_sq₀ (A.radius_pos m).le (norm_nonneg _)]

/-- A regular target cut is connected and contains its minimum balls. Removing the full
closed ball union gives a smooth bounded open set disjoint from the absorbing set;
the perforation itself is allowed to be disconnected. -/
theorem smooth_perforated_target_cut {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (N : SaddleNeighborhoods A P.h) (t : ℝ) (hst : N.s < t) (htH : t < L.H)
    (v : Set (EuclideanSpace ℝ (Fin d))) (hv : v ∈ P.D) :
    IsSmoothBoundedDomain (targetCut U v t) ∧
      frontier (targetCut U v t) ⊆ {x | U.U x = t} ∧
      A.clusterBalls v ⊆ targetCut U v t ∧
      Analytic.IsSmoothBoundedOpen (perforatedTarget A v t) ∧
      Disjoint (perforatedTarget A v t) (absorbingSet P) := by
  have hvC := G.vertex_cluster v (P.targets_subset hv)
  obtain ⟨hQ, hlevel, hballs⟩ := target_cut_geometry N t hst htH v hvC
  refine ⟨hQ, hlevel, hballs, smooth_cut_remove_balls A v _ hQ hballs, ?_⟩
  apply disjoint_left.mpr
  intro x hx hxB
  rw [absorbingSet_eq_closedBallUnion] at hxB
  obtain ⟨m, ⟨w, hw, hmw⟩, hxm⟩ := mem_closedBallUnion.mp hxB
  obtain ⟨b, _, hwb⟩ := G.vertex_cluster w (P.targets_subset hw)
  have hmH : U.U m.val < L.H := by
    rw [hwb] at hmw
    exact connectedComponentIn_subset _ _ hmw
  exact hx.2 (mem_clusterBalls_of_mem_ball_of_lt_height hvC hmH hx.1.1 hxm)

end EyringKramer.Multiwell.Comparison

end
