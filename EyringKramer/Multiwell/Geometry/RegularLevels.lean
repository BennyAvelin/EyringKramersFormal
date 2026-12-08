/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.IsSmoothBoundedDomain

import EyringKramer.Lib.Calculus.RegularValue
import TauCeti.Topology.ConnectedComponents

/-! # Regular points and sublevel components

The neighborhood and boundary arguments adapt the private calculations in
`EyringKramer.Localization.RegularSublevels`, retaining their Apache-2.0 attribution above.
Here both sides of the chart are nonempty and connected, and component regularity is
required only on its frontier.
-/

public noncomputable section

open Filter Topology Set

namespace EyringKramer.Multiwell.Geometry

private theorem chart_connected_sides {E G : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : E → ℝ) (t : ℝ) (e : OpenPartialHomeomorph E (ℝ × G))
    (he : ∀ y ∈ e.source, (e y).1 = f y) (x : E) (hx : x ∈ e.source)
    (hxt : f x = t) :
    ∃ W ∈ 𝓝 x, IsOpen W ∧ W ⊆ e.source ∧
      IsConnected (W ∩ {y | f y < t}) ∧ IsConnected (W ∩ {y | t < f y}) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
  let B := Metric.ball (e x) r
  let W := e.source ∩ e ⁻¹' B
  have hW : IsOpen W := e.isOpen_inter_preimage Metric.isOpen_ball
  have himg (P : ℝ → Prop) :
      e.symm '' (B ∩ {p : ℝ × G | P p.1}) = W ∩ {y | P (f y)} := by
    rw [e.symm_image_eq_source_inter_preimage
      (s := B ∩ {p : ℝ × G | P p.1}) (fun _ hp => hball hp.1)]
    ext y
    simp only [W, mem_inter_iff, mem_preimage, mem_ofPred_eq, and_assoc]
    exact and_congr_right (fun hyS => by rw [he y hyS])
  have hext : e x = (t, (e x).2) := Prod.ext ((he x hx).trans hxt) rfl
  have hminus : (t - r / 2, (e x).2) ∈ B := by
    change dist (t - r / 2, (e x).2) (e x) < r
    rw [hext, dist_prod_same_right, Real.dist_eq, sub_sub_cancel_left,
      abs_neg, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hplus : (t + r / 2, (e x).2) ∈ B := by
    change dist (t + r / 2, (e x).2) (e x) < r
    rw [hext, dist_prod_same_right, Real.dist_eq, add_sub_cancel_left,
      abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hcont (P : ℝ → Prop) :
      ContinuousOn e.symm (B ∩ {p : ℝ × G | P p.1}) :=
    e.symm.continuousOn.mono (fun _ hp => hball hp.1)
  refine ⟨W, hW.mem_nhds ⟨hx, Metric.mem_ball_self hr⟩, hW, inter_subset_left, ?_, ?_⟩
  · rw [← himg (fun s => s < t)]
    refine IsConnected.image ?_ e.symm (hcont (fun s => s < t))
    exact ((convex_ball (e x) r).inter
      (convex_halfSpace_lt (LinearMap.fst ℝ ℝ G).isLinear t)).isConnected
        ⟨(t - r / 2, (e x).2), hminus, sub_lt_self t (half_pos hr)⟩
  · rw [← himg (fun s => t < s)]
    refine IsConnected.image ?_ e.symm (hcont (fun s => t < s))
    exact ((convex_ball (e x) r).inter
      (convex_halfSpace_gt (LinearMap.fst ℝ ℝ G).isLinear t)).isConnected
        ⟨(t + r / 2, (e x).2), hplus, lt_add_of_pos_right t (half_pos hr)⟩

/-- A regular point has smooth coordinates with connected lower and upper sides.
A bounded sublevel component with regular frontier is a smooth bounded domain. -/
theorem regular_point_and_component_geometry {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)), f x = t → fderiv ℝ f x ≠ 0 →
      ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin d))
          (ℝ × LinearMap.ker (fderiv ℝ f x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)),
        x ∈ e.source ∧ (∀ y ∈ e.source, (e y).1 = f y) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) e e.source ∧
        ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target ∧
        ∃ W ∈ 𝓝 x, IsOpen W ∧ W ⊆ e.source ∧
          IsConnected (W ∩ {y | f y < t}) ∧ IsConnected (W ∩ {y | t < f y})) ∧
    ∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin d)), f x < t →
      Bornology.IsBounded (connectedComponentIn {y | f y < t} x) →
      (∀ y ∈ frontier (connectedComponentIn {y | f y < t} x), fderiv ℝ f y ≠ 0) →
      IsSmoothBoundedDomain (connectedComponentIn {y | f y < t} x) ∧
      frontier (connectedComponentIn {y | f y < t} x) ⊆ {y | f y = t} := by
  have hcharts (t : ℝ) (x : EuclideanSpace ℝ (Fin d))
      (hxt : f x = t) (hx : fderiv ℝ f x ≠ 0) :
      ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin d))
          (ℝ × LinearMap.ker (fderiv ℝ f x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ)),
        x ∈ e.source ∧ (∀ y ∈ e.source, (e y).1 = f y) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) e e.source ∧
        ContDiffOn ℝ (⊤ : ℕ∞) e.symm e.target ∧
        ∃ W ∈ 𝓝 x, IsOpen W ∧ W ⊆ e.source ∧
          IsConnected (W ∩ {y | f y < t}) ∧ IsConnected (W ∩ {y | t < f y}) := by
    have hr : (fderiv ℝ f x).range = ⊤ :=
      Module.Dual.range_eq_top_of_ne_zero (by exact_mod_cast hx)
    obtain ⟨e, he, hef, hes, het⟩ := exists_levelSet_chart (by simp)
      ⟨univ, univ_mem, hf.contDiffOn⟩ (LinearMap.range_eq_top.mp hr)
    exact ⟨e, he, hef, hes, het, chart_connected_sides f t e hef x he hxt⟩
  refine ⟨hcharts, ?_⟩
  intro t x hx hb hreg
  let A := {y | f y < t}
  let C := connectedComponentIn A x
  have hA : IsOpen A := isOpen_lt hf.continuous continuous_const
  have hfront : frontier C ⊆ {y | f y = t} := by
    intro z hz
    have hc : closure C ⊆ {y | f y ≤ t} :=
      closure_minimal (fun y hy =>
        show f y ≤ t from le_of_lt (connectedComponentIn_subset A x hy))
        (isClosed_le hf.continuous continuous_const)
    exact le_antisymm (hc hz.1)
      (le_of_not_gt (TauCeti.frontier_connectedComponentIn_subset_compl hA x hz))
  have hN : IsOpen {y | fderiv ℝ f y ≠ 0} :=
    isOpen_ne.preimage (hf.continuous_fderiv (by simp))
  refine ⟨⟨hA.connectedComponentIn, isConnected_connectedComponentIn_iff.mpr hx, hb, ?_⟩,
    hfront⟩
  intro z hz
  obtain ⟨e, _, _, _, _, W, hW, _, _, hconn, _⟩ := hcharts t z (hfront hz) (hreg z hz)
  obtain ⟨q, hqW, hqC⟩ := mem_closure_iff_nhds.mp hz.1 W hW
  have hsub : W ∩ A ⊆ C := by
    have h := hconn.isPreconnected.subset_connectedComponentIn
      ⟨hqW, connectedComponentIn_subset A x hqC⟩ inter_subset_right
    rwa [← connectedComponentIn_eq hqC] at h
  refine ⟨W ∩ {y | fderiv ℝ f y ≠ 0}, inter_mem hW (hN.mem_nhds (hreg z hz)),
    (fun y => f y - t), hf.sub contDiff_const, ?_, ?_⟩
  · intro y hy
    rw [fderiv_sub_const]
    exact hy.2
  · intro y hy
    exact (show y ∈ C ↔ f y < t from
      ⟨fun h => connectedComponentIn_subset A x h, fun h => hsub ⟨hy.1, h⟩⟩).trans
        sub_neg.symm

end EyringKramer.Multiwell.Geometry

end
