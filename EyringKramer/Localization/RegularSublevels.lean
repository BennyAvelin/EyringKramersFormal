/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.IsC1Hypersurface
public import EyringKramer.Frozen.Defs.IsSmoothBoundedDomain

import EyringKramer.Lib.Calculus.RegularValue
import TauCeti.Topology.ConnectedComponents

/-! # Regular levels and bounded sublevel components
-/

public noncomputable section

open Filter Topology Set

namespace EyringKramer.Localization

private theorem smooth_submersion_chart {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (x : EuclideanSpace ℝ (Fin d)) (hx : fderiv ℝ U x ≠ 0) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin d))
        (ℝ × LinearMap.ker (fderiv ℝ U x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)),
      x ∈ e.source ∧ (∀ y ∈ e.source, (e y).1 = U y) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) e e.source ∧
      ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target := by
  have hr : (fderiv ℝ U x).range = ⊤ :=
    Module.Dual.range_eq_top_of_ne_zero (by exact_mod_cast hx)
  exact exists_levelSet_chart (by simp) ⟨univ, univ_mem, hU.contDiffOn⟩
    (LinearMap.range_eq_top.mp hr)

private theorem component_frontier_level {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : Continuous U) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    frontier (connectedComponentIn {y | U y < t} x) ⊆ {y | U y = t} := by
  let A := {y | U y < t}
  let C := connectedComponentIn A x
  have hA : IsOpen A := isOpen_lt hU continuous_const
  intro z hz
  have hle : U z ≤ t := by
    have hc : closure C ⊆ {y | U y ≤ t} :=
      closure_minimal (fun y hy =>
        show U y ≤ t from le_of_lt (connectedComponentIn_subset A x hy))
        (isClosed_le hU continuous_const)
    exact hc hz.1
  have hn : ¬ U z < t := TauCeti.frontier_connectedComponentIn_subset_compl hA x hz
  exact le_antisymm hle (le_of_not_gt hn)

private theorem chart_sublevel_neighborhood {E G : Type*}
    [NormedAddCommGroup E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (U : E → ℝ) (t : ℝ) (e : OpenPartialHomeomorph E (ℝ × G))
    (he : ∀ y ∈ e.source, (e y).1 = U y) (z : E) (hz : z ∈ e.source) :
    ∃ W ∈ 𝓝 z, IsOpen W ∧ IsPreconnected (W ∩ {y | U y < t}) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e z) (e.map_source hz)
  let B := Metric.ball (e z) r
  let Q := B ∩ {p : ℝ × G | p.1 < t}
  let W := e.source ∩ e ⁻¹' B
  have hW : IsOpen W := e.isOpen_inter_preimage Metric.isOpen_ball
  have hQ : IsPreconnected Q :=
    ((convex_ball (e z) r).inter
      (convex_halfSpace_lt (LinearMap.fst ℝ ℝ G).isLinear t)).isPreconnected
  have himg : e.symm '' Q = W ∩ {y | U y < t} := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hpT := hball hp.1
      refine ⟨⟨e.map_target hpT, ?_⟩, ?_⟩
      · change e (e.symm p) ∈ B
        rw [e.right_inv hpT]
        exact hp.1
      · change U (e.symm p) < t
        rw [← he _ (e.map_target hpT), e.right_inv hpT]
        exact hp.2
    · rintro ⟨⟨hyS, hyB⟩, hyt⟩
      refine ⟨e y, ⟨hyB, ?_⟩, e.left_inv hyS⟩
      change (e y).1 < t
      rwa [he y hyS]
  refine ⟨W, hW.mem_nhds ⟨hz, Metric.mem_ball_self hr⟩, hW, ?_⟩
  rw [← himg]
  exact hQ.image e.symm (e.symm.continuousOn.mono (fun p hp => hball hp.1))

private theorem component_eq_sublevel_near_frontier {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (x z : EuclideanSpace ℝ (Fin d))
    (hz : z ∈ frontier (connectedComponentIn {y | U y < t} x))
    (W : Set (EuclideanSpace ℝ (Fin d))) (hW : W ∈ 𝓝 z)
    (hconn : IsPreconnected (W ∩ {y | U y < t})) :
    ∀ y ∈ W, (y ∈ connectedComponentIn {y | U y < t} x ↔ U y < t) := by
  let A := {y | U y < t}
  let C := connectedComponentIn A x
  obtain ⟨q, hqW, hqC⟩ := mem_closure_iff_nhds.mp hz.1 W hW
  have hsub : W ∩ A ⊆ C := by
    have h := hconn.subset_connectedComponentIn
      ⟨hqW, connectedComponentIn_subset A x hqC⟩ inter_subset_right
    rwa [← connectedComponentIn_eq hqC] at h
  intro y hy
  exact ⟨fun h => connectedComponentIn_subset A x h, fun h => hsub ⟨hy, h⟩⟩

/-- Regular levels admit smooth submersion charts. Every bounded connected component of a strict
regular sublevel is a smooth bounded domain, with boundary on the level. -/
theorem regular_sublevel_component_domain {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U) (t : ℝ)
    (hreg : ∀ x : EuclideanSpace ℝ (Fin d), U x = t → fderiv ℝ U x ≠ 0) :
    (∀ x : EuclideanSpace ℝ (Fin d), U x = t →
      ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin d))
          (ℝ × LinearMap.ker (fderiv ℝ U x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)),
        x ∈ e.source ∧ (∀ y ∈ e.source, (e y).1 = U y) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) e e.source ∧
        ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target) ∧
    IsC1Hypersurface {x | U x = t} ∧
    ∀ x : EuclideanSpace ℝ (Fin d), U x < t →
      Bornology.IsBounded (connectedComponentIn {y | U y < t} x) →
        IsSmoothBoundedDomain (connectedComponentIn {y | U y < t} x) ∧
        frontier (connectedComponentIn {y | U y < t} x) ⊆ {y | U y = t} := by
  have hcharts := fun x hx => smooth_submersion_chart U hU x (hreg x hx)
  have hN : IsOpen {y | fderiv ℝ U y ≠ 0} :=
    isOpen_ne.preimage (hU.continuous_fderiv (by simp))
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (fun y => U y - t) := hU.sub contDiff_const
  refine ⟨hcharts, ⟨isClosed_eq hU.continuous continuous_const, ?_⟩, ?_⟩
  · intro x hx
    refine ⟨{y | fderiv ℝ U y ≠ 0}, hN.mem_nhds (hreg x hx),
      (fun y => U y - t), hφ.of_le (by simp), ?_, ?_⟩
    · intro y hy
      rwa [fderiv_sub_const]
    · intro y _
      exact sub_eq_zero.symm
  · intro x hx hb
    have hfront := component_frontier_level U hU.continuous t x
    refine ⟨⟨(isOpen_lt hU.continuous continuous_const).connectedComponentIn,
      isConnected_connectedComponentIn_iff.mpr hx, hb, ?_⟩, hfront⟩
    intro z hz
    have hzlevel := hfront hz
    obtain ⟨e, hez, he, _, _⟩ := hcharts z hzlevel
    obtain ⟨W, hW, _, hconn⟩ := chart_sublevel_neighborhood U t e he z hez
    have hloc := component_eq_sublevel_near_frontier U t x z hz W hW hconn
    refine ⟨W ∩ {y | fderiv ℝ U y ≠ 0},
      inter_mem hW (hN.mem_nhds (hreg z hzlevel)), (fun y => U y - t), hφ, ?_, ?_⟩
    · intro y hy
      rw [fderiv_sub_const]
      exact hy.2
    · intro y hy
      exact (hloc y hy.1).trans sub_neg.symm

end EyringKramer.Localization

end
