/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Multiwell.Foundations.BallUnions
import EyringKramer.Multiwell.Geometry.Landscape
import EyringKramer.Multiwell.Geometry.Sublevels
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.Module.LocallyConvex
import TauCeti.Topology.ConnectedComponents

/-! # Connecting levels for the sublevel clusters -/

public section

open Filter Set Topology

namespace EyringKramer.Multiwell.Geometry

/-- One level below the common saddle height bounds the lower critical values and minimum balls.
Paths below this level join the minima in each cluster and keep all the higher cuts connected. -/
theorem exists_connecting_level {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (h : ℝ) (hh : h < L.H) :
    ∃ s : ℝ, h < s ∧ s < L.H ∧
      (∀ x, fderiv ℝ U.U x = 0 → U.U x < L.H → U.U x < s) ∧
      (∀ m : ↥A.minima, U.U m.val < L.H → A.ball m ⊆ {x | U.U x < s}) ∧
      (∀ v, IsCluster L v → ∀ t ∈ Ico s L.H,
        IsConnected (v ∩ {x | U.U x < t}) ∧ IsPathConnected (v ∩ {x | U.U x < t})) ∧
      ∀ v, IsCluster L v → ∀ m : ↥A.minima, m.val ∈ v →
        ∀ n : ↥A.minima, n.val ∈ v → ∃ γ : Path m.val n.val, range γ ⊆ v ∩ {x | U.U x < s} := by
  let S (t : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {x | U.U x < t}
  have hS (t : ℝ) : IsOpen (S t) := isOpen_lt U.smooth.continuous continuous_const
  have hminimum (t : ℝ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S t) :
      ∃ m : ↥A.minima, m.val ∈ connectedComponentIn (S t) x := by
    obtain ⟨m, hm, hmin, -⟩ :=
      (sublevel_component_geometry U.U U.smooth (isCompact_sublevel U) t x hx).2.2.1
    exact ⟨⟨m, (A.mem_minima m).mpr hmin⟩, hm⟩
  -- Each of the finitely many bounds holds for all levels sufficiently close to H from below.
  have hcritical : ∀ᶠ s in 𝓝[<] L.H,
      ∀ x, fderiv ℝ U.U x = 0 → U.U x < L.H → U.U x < s := by
    have hfinite : {x | fderiv ℝ U.U x = 0 ∧ U.U x < L.H}.Finite :=
      (finite_critical_sublevel U L.H).subset fun _ hx => ⟨hx.1, hx.2.le⟩
    have hevent : ∀ᶠ s in 𝓝[<] L.H, ∀ x ∈ {x | fderiv ℝ U.U x = 0 ∧ U.U x < L.H},
        U.U x < s := by
      apply hfinite.eventually_all.mpr
      intro x hx
      filter_upwards [Ioo_mem_nhdsLT hx.2] with s hs using hs.1
    exact hevent.mono fun _ hs x hx hxH => hs x ⟨hx, hxH⟩
  obtain ⟨hradius, -, hballBelow, -⟩ := minimum_ball_assumptions A
  have hballs : ∀ᶠ s in 𝓝[<] L.H,
      ∀ m : ↥A.minima, U.U m.val < L.H → A.ball m ⊆ S s := by
    apply eventually_all.mpr
    intro m
    by_cases hm : U.U m.val < L.H
    · have hcompact : IsCompact (A.ball m) := isCompact_closedBall _ _
      have hnonempty : (A.ball m).Nonempty := ⟨m.val, Metric.mem_closedBall_self (hradius m).le⟩
      obtain ⟨x, hx, hmax⟩ :=
        hcompact.exists_isMaxOn hnonempty U.smooth.continuous.continuousOn
      have hxH : x ∈ S L.H :=
        connectedComponentIn_subset _ _ (hballBelow m hm hx)
      filter_upwards [Ioo_mem_nhdsLT (show U.U x < L.H from hxH)] with s hs _ y hy
      exact (hmax hy).trans_lt hs.1
    · exact Eventually.of_forall fun _ h => (hm h).elim
  have hpaths : ∀ᶠ s in 𝓝[<] L.H, ∀ m n : ↥A.minima, ∀ v, IsCluster L v →
      m.val ∈ v → n.val ∈ v → ∃ γ : Path m.val n.val, range γ ⊆ v ∩ S s := by
    apply eventually_all.mpr
    intro m
    apply eventually_all.mpr
    intro n
    let C := connectedComponentIn (S L.H) m.val
    have hcluster {v : Set (EuclideanSpace ℝ (Fin d))} (hv : IsCluster L v)
        (hm : m.val ∈ v) : v = C := by
      obtain ⟨x, -, rfl⟩ := hv
      exact connectedComponentIn_eq hm
    by_cases hn : n.val ∈ C
    · obtain ⟨γ, hγ⟩ := (hS L.H).joinedIn_of_mem_connectedComponentIn hn
      have hγC : range γ ⊆ C := range_subset_iff.mpr hγ
      obtain ⟨x, hx, hmax⟩ := (isCompact_range γ.continuous).exists_isMaxOn
        (range_nonempty γ) U.smooth.continuous.continuousOn
      have hxH : x ∈ S L.H := connectedComponentIn_subset _ _ (hγC hx)
      filter_upwards [Ioo_mem_nhdsLT (show U.U x < L.H from hxH)] with s hs v hv hm _
      refine ⟨γ, ?_⟩
      rw [hcluster hv hm]
      exact fun _ hy => ⟨hγC hy, (hmax hy).trans_lt hs.1⟩
    · exact Eventually.of_forall fun _ _ hv hm hn' => (hn (hcluster hv hm ▸ hn')).elim
  have hheight : ∀ᶠ s in 𝓝[<] L.H, s ∈ Ioo h L.H := Ioo_mem_nhdsLT hh
  obtain ⟨s, hs, hsCritical, hsBalls, hsPaths⟩ :=
    (hheight.and (hcritical.and (hballs.and hpaths))).exists
  refine ⟨s, hs.1, hs.2, hsCritical, hsBalls, ?_, ?_⟩
  · intro v hv t ht
    have hvPaths := fun m n hm hn => hsPaths m n v hv hm hn
    obtain ⟨a, ha, rfl⟩ := hv
    let C := connectedComponentIn (S L.H) a
    obtain ⟨b, hb⟩ := hminimum L.H ha
    have hsub : S s ⊆ S t := fun _ hx => lt_of_lt_of_le hx ht.1
    have hbMin : IsLocalMin U.U b.val := (A.mem_minima _).mp b.property
    have hbT : b.val ∈ S t :=
      hsub (hsCritical _ hbMin.fderiv_eq_zero (connectedComponentIn_subset _ _ hb))
    have hcomponent {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ C) :
        connectedComponentIn (S t) x ⊆ C ∩ S t := by
      refine subset_inter ?_ (connectedComponentIn_subset _ _)
      change x ∈ connectedComponentIn (S L.H) a at hx
      change connectedComponentIn (S t) x ⊆ connectedComponentIn (S L.H) a
      rw [connectedComponentIn_eq hx]
      exact connectedComponentIn_mono x (fun _ hy => lt_trans hy ht.2)
    -- A minimum in the component of x is joined to b by one of the chosen paths.
    have heq : C ∩ S t = connectedComponentIn (S t) b.val := by
      refine Subset.antisymm ?_ (hcomponent hb)
      intro x hx
      obtain ⟨m, hm⟩ := hminimum t hx.2
      obtain ⟨γ, hγ⟩ := hvPaths b m hb (hcomponent hx.1 hm).1
      have hmB : m.val ∈ connectedComponentIn (S t) b.val :=
        (isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn
          γ.source_mem_range (fun _ hy => hsub (hγ hy).2) γ.target_mem_range
      rw [connectedComponentIn_eq hmB, ← connectedComponentIn_eq hm]
      exact mem_connectedComponentIn hx.2
    change IsConnected (C ∩ S t) ∧ IsPathConnected (C ∩ S t)
    have hconn : IsConnected (C ∩ S t) :=
      heq ▸ isConnected_connectedComponentIn_iff.mpr hbT
    have hopen : IsOpen (C ∩ S t) := (hS L.H).connectedComponentIn.inter (hS t)
    exact ⟨hconn, hopen.isConnected_iff_isPathConnected.mp hconn⟩
  · intro v hv m hm n hn
    exact hsPaths m n v hv hm hn

/-- The supplied connecting level joins the minima and gives connected cuts up to the
common saddle height. -/
theorem connecting_level_of_neighborhoods {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {A : MinimumBalls L} {h : ℝ} (N : SaddleNeighborhoods A h)
    (v : Set (EuclideanSpace ℝ (Fin d))) (hv : IsCluster L v) :
    (∀ t ∈ Ico N.s L.H, IsConnected (v ∩ {x | U.U x < t})) ∧
      ∀ m : ↥A.minima, m.val ∈ v → ∀ n : ↥A.minima, n.val ∈ v →
        ∃ γ : Path m.val n.val, range γ ⊆ v ∩ {x | U.U x < N.s} := by
  let S (t : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {x | U.U x < t}
  have hlower : IsPathConnected (v ∩ S N.s) := N.connected_below v hv
  obtain ⟨a, -, hcluster⟩ := hv
  change v = connectedComponentIn (S L.H) a at hcluster
  have hvH : v ⊆ S L.H := hcluster ▸ connectedComponentIn_subset _ _
  have hminimum {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ v) (hm : IsLocalMin U.U x) :
      x ∈ v ∩ S N.s :=
    ⟨hx, N.above_critical x hm.fderiv_eq_zero (hvH hx)⟩
  refine ⟨?_, ?_⟩
  · intro t ht
    change IsConnected (v ∩ S t)
    obtain ⟨b, hb⟩ := hlower.isConnected.nonempty
    have hst : v ∩ S N.s ⊆ S t := fun _ hx => lt_of_lt_of_le hx.2 ht.1
    have hcomponent {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ v) :
        connectedComponentIn (S t) x ⊆ v ∩ S t := by
      rw [hcluster] at hx ⊢
      rw [connectedComponentIn_eq hx]
      exact subset_inter (connectedComponentIn_mono x (fun _ hy => lt_trans hy ht.2))
        (connectedComponentIn_subset _ _)
    -- Each component of the higher cut meets the lower cut at an interior minimum.
    have heq : v ∩ S t = connectedComponentIn (S t) b := by
      refine Subset.antisymm ?_ (hcomponent hb.1)
      intro x hx
      obtain ⟨m, hm, hmin, -⟩ :=
        (sublevel_component_geometry U.U U.smooth (isCompact_sublevel U) t x hx.2).2.2.1
      have hmLower := hminimum ((hcomponent hx.1 hm).1) hmin
      have hmb := hlower.isConnected.isPreconnected.subset_connectedComponentIn hb hst hmLower
      rw [connectedComponentIn_eq hmb, ← connectedComponentIn_eq hm]
      exact mem_connectedComponentIn hx.2
    rw [heq]
    exact isConnected_connectedComponentIn_iff.mpr (hst hb)
  · intro m hm n hn
    obtain ⟨γ, hγ⟩ := hlower.joinedIn m.val
      (hminimum hm ((A.mem_minima m.val).mp m.property)) n.val
      (hminimum hn ((A.mem_minima n.val).mp n.property))
    exact ⟨γ, range_subset_iff.mpr hγ⟩

end EyringKramer.Multiwell.Geometry

end
