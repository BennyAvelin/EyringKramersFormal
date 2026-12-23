/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MinimumBallFamily
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MergerTree
import EyringKramer.Multiwell.Hierarchy.Analytic.SquareBounds
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels

/-! # Simultaneous minimum balls at the separating heights -/

set_option autoImplicit false

public section

open Filter Set
open scoped Matrix Topology

namespace EyringKramer.Multiwell.Hierarchy

/-- Choose disjoint minimum balls with positive curvature that respect every separating height. -/
theorem _root_.EyringKramer.Multiwell.Hierarchy.exists_minimumBallFamily {d : ℕ}
    (U : MorsePotential d) : Nonempty (MinimumBallFamily U) := by
  classical
  let levels : Set ℝ := {H | ∃ z, IsSeparatingSaddle U z ∧ U.U z = H}
  obtain ⟨hfinite, _, _, hmerger, _⟩ := mergerTree U
  let _ : Finite (Merger U) := hfinite
  have hlevels : levels.Finite := by
    refine (Set.finite_range fun P : Merger U => P.val.1).subset ?_
    rintro H ⟨z, ⟨v, w, hedge⟩, rfl⟩
    obtain ⟨P, ⟨_, hP, _⟩, _⟩ := hmerger ⟨z, ⟨v, w, hedge⟩⟩ v w hedge
    exact ⟨P, hP⟩
  obtain ⟨V, hV, hdisj⟩ := (minima U).finite_toSet.t2_separation
  have hballs (m : ↥(minima U)) :
      ∃ r > 0, Metric.closedBall m.val r ⊆ V m.val ∧
        (∃ c > (0 : ℝ), ∀ x ∈ Metric.closedBall m.val r, ∀ v : Fin d → ℝ,
          c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrix U.U U.smooth x *ᵥ v)) ∧
        (∀ x ∈ Metric.closedBall m.val r, x ≠ m.val → U.U m.val < U.U x) ∧
        ∀ x ∈ Metric.closedBall m.val r, ∀ H ∈ levels,
          (U.U m.val < H → U.U x < H) ∧ (H < U.U m.val → H < U.U x) := by
    obtain ⟨hpos, c, hc, ρ, hρ, hcurv⟩ := minimum_curvature_and_local_bound m
    have hm : IsLocalMin U.U m.val := by
      simpa only [minima, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using m.property
    obtain ⟨σ, hσ, hstrict⟩ := critical_posDef_strict_minimum U m.val hm.fderiv_eq_zero hpos
    have hside : ∀ᶠ x in 𝓝 m.val, ∀ H ∈ levels,
        (U.U m.val < H → U.U x < H) ∧ (H < U.U m.val → H < U.U x) := by
      apply hlevels.eventually_all.mpr
      intro H _
      rw [Filter.eventually_and, Filter.eventually_imp_distrib_left,
        Filter.eventually_imp_distrib_left]
      exact ⟨fun h => (isOpen_lt U.smooth.continuous continuous_const).mem_nhds h,
        fun h => (isOpen_lt continuous_const U.smooth.continuous).mem_nhds h⟩
    have hopen := (hV m.val).2.mem_nhds (hV m.val).1
    have hnear := Filter.inter_mem hopen
      (Filter.inter_mem (Metric.closedBall_mem_nhds m.val hρ)
        (Filter.inter_mem (Metric.ball_mem_nhds m.val hσ) hside))
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
    exact ⟨r, hr, fun _ hx => (hsub hx).1, ⟨c, hc, fun x hx => hcurv x (hsub hx).2.1⟩,
      fun x hx => hstrict x (hsub hx).2.2.1, fun _ hx => (hsub hx).2.2.2⟩
  choose r hr hsub hcurv hstrict hside using hballs
  refine ⟨{ radius := r
            radius_pos := hr
            disjoint := ?_
            convex := hcurv
            below := ?_
            above := ?_
            at_height := ?_ }⟩
  · intro m n hmn
    exact (hdisj m.property n.property (fun h => hmn (Subtype.ext h))).mono (hsub m) (hsub n)
  · intro z hz m hm x hx
    exact (hside m x hx (U.U z) ⟨z, hz, rfl⟩).1 hm
  · intro z hz m hm x hx
    exact (hside m x hx (U.U z) ⟨z, hz, rfl⟩).2 hm
  · intro z _ m hm
    refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr
      ⟨Metric.mem_closedBall_self (hr m).le, hm.le⟩)
    intro x hx
    refine Set.mem_singleton_iff.mpr (by_contra fun hne => ?_)
    have hle : U.U x ≤ U.U z := hx.2
    exact (hstrict m x hx.1 hne).not_ge (hle.trans_eq hm.symm)

end EyringKramer.Multiwell.Hierarchy
