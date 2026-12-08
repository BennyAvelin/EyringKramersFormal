/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
import EyringKramer.Multiwell.Foundations.BallUnions
import EyringKramer.Multiwell.Geometry.BoxGeometry
import EyringKramer.Multiwell.Geometry.ConnectingLevels
import EyringKramer.Multiwell.Geometry.Minima
import EyringKramer.Multiwell.Geometry.Profiles
import EyringKramer.Multiwell.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.Geometry.Sublevels

/-! # Simultaneous neighborhoods of all saddles at the common height -/

public noncomputable section

open Filter Set Matrix Topology
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Geometry

/-- Positive stable and unstable quadratics allow an admissible box to fit in any
prescribed neighborhood of its saddle. -/
private theorem exists_saddle_box_subset_nhds {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (z : HeightSaddle L)
    (W : Set (EuclideanSpace ℝ (Fin d))) (hW : W ∈ 𝓝 z.val) :
    ∃ N : SaddleBox z, closure N.domain ⊆ W := by
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hW
  obtain ⟨c, hc, hcoerc⟩ := exists_pos_mul_norm_sq_le_saddleQuadratics z
  obtain ⟨r₀, hr₀, htaylor⟩ := exists_box_taylor_radius z
  let r := min r₀ (c * (ε / 2) ^ 2 / 5)
  have hr : 0 < r := lt_min hr₀ (by positivity)
  obtain ⟨p, hp, hmono, hb, hstep⟩ := exists_saddle_trace_profile z r hr
  obtain ⟨ht, hd⟩ := htaylor r ⟨hr, min_le_left _ _⟩
  let N : SaddleBox z := ⟨r, hr, p, hp, hmono, hb, hstep, ht, hd⟩
  have hsub : N.domain ⊆ Metric.closedBall z.val (ε / 2) := by
    intro x hx
    have hrbound : r ≤ c * (ε / 2) ^ 2 / 5 := min_le_right _ _
    have hg : (saddleQuadratics z x).1 < 4 * r := hx.1
    have hj : (saddleQuadratics z x).2 < r := hx.2
    have hsq : c * ‖x - z.val‖ ^ 2 ≤ c * (ε / 2) ^ 2 := by
      linarith only [hcoerc x, hrbound, hg, hj]
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      ((mul_le_mul_iff_right₀ hc).mp hsq)
  exact ⟨N, (closure_minimal hsub Metric.isClosed_closedBall).trans
    ((Metric.closedBall_subset_ball (by linarith only [hε])).trans hεW)⟩

/-- Every height saddle lies outside every fixed closed minimum ball. -/
private theorem height_saddle_not_mem_minimum_ball {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (A : MinimumBalls L) (z : HeightSaddle L) (m : ↥A.minima) :
    z.val ∉ A.ball m := by
  have hm := (A.mem_minima m.val).mp m.property
  have hne : U.U m.val ≠ L.H := by
    intro heq
    let w : HeightSaddle L := ⟨m.val, hm.fderiv_eq_zero, heq⟩
    obtain ⟨hlam, hunit, heig, _⟩ := height_saddle_axis_spec w
    have hpd := hessian_posDef_of_isLocalMin U m.val hm
    have he0 : WithLp.ofLp w.axis ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).not.mpr (norm_ne_zero_iff.mp (hunit.trans_ne one_ne_zero))
    have hpositive := hpd.dotProduct_mulVec_pos he0
    rw [heig, dotProduct_smul, smul_eq_mul, star_trivial] at hpositive
    have hee : WithLp.ofLp w.axis ⬝ᵥ WithLp.ofLp w.axis = 1 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hunit, one_pow]
        using real_inner_self_eq_norm_sq w.axis
    rw [hee, mul_one] at hpositive
    exact (not_lt_of_ge hlam.le) (neg_pos.mp hpositive)
  intro hx
  rcases lt_or_gt_of_ne hne with hbelow | habove
  · have h := connectedComponentIn_subset _ _ (A.below m hbelow hx)
    exact (ne_of_lt h) z.property.2
  · have h := A.above m habove hx
    exact (ne_of_gt h) z.property.2

/-- Choose compatible local boxes at every height saddle and one internal connecting level. -/
theorem exists_saddle_neighborhoods {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (h : ℝ) (hh : h < L.H) : Nonempty (SaddleNeighborhoods A h) := by
  classical
  obtain ⟨s, hs, hsH, hcrit, hballs, hconn, _⟩ := exists_connecting_level A h hh
  have hfinite : {x | fderiv ℝ U.U x = 0 ∧ U.U x = L.H}.Finite :=
    (finite_critical_sublevel U L.H).subset fun _ hx => ⟨hx.1, hx.2.le⟩
  obtain ⟨V, hV, hdisj⟩ := hfinite.t2_separation
  have hlocal (z : HeightSaddle L) :
      ∃ N : SaddleBox z, closure N.domain ⊆
        (V z.val ∩ {x | s < U.U x}) ∩ A.allBallsᶜ := by
    apply exists_saddle_box_subset_nhds
    refine inter_mem (inter_mem ((hV z.val).2.mem_nhds (hV z.val).1) ?_) ?_
    · exact (isOpen_lt continuous_const U.smooth.continuous).mem_nhds
        (show s < U.U z.val by rw [z.property.2]; exact hsH)
    · apply A.isClosed_allBalls.isOpen_compl.mem_nhds
      intro hz
      obtain ⟨m, hm⟩ := MinimumBalls.mem_allBalls.mp hz
      exact height_saddle_not_mem_minimum_ball A z m hm
  choose box hbox using hlocal
  refine ⟨{
    s := s
    above_h := hs
    below_H := hsH
    above_critical := hcrit
    connected_below := fun v hv => (hconn v hv s ⟨le_rfl, hsH⟩).2
    above_balls := hballs
    box := box
    above_level := fun z x hx => (hbox z hx).1.2
    disjoint := ?_
    avoids_balls := ?_ }⟩
  · intro z w hzw
    exact (hdisj z.property w.property (Subtype.coe_ne_coe.mpr hzw)).mono
      (fun x hx => (hbox z hx).1.1) (fun x hx => (hbox w hx).1.1)
  · intro z m
    exact disjoint_left.mpr fun x hx hm => (hbox z hx).2
      (MinimumBalls.mem_allBalls.mpr ⟨m, hm⟩)

end EyringKramer.Multiwell.Geometry

end
