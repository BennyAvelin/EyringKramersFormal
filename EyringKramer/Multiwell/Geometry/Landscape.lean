/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.MorsePotential
public import EyringKramer.Frozen.Defs.Multiwell.CommonHeight
public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
public import EyringKramer.Multiwell.Foundations.BallUnions

/-!
# Standing assumptions for the multiwell landscape
-/

public section

open Filter Topology Set
open scoped Laplacian

namespace EyringKramer.Multiwell.Geometry

/-- The standing potential assumptions carried by a smooth Morse landscape. -/
theorem potential_assumptions {d : ℕ} (U : MorsePotential d) :
    0 < d ∧ ContDiff ℝ (⊤ : ℕ∞) U.U ∧
      (∃ a > (0 : ℝ), ∃ b : ℝ, ∀ x, a * ‖x‖ ^ 2 - b ≤ U.U x) ∧
      (∃ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K ∧
        ∀ x ∉ K, 1 ≤ ‖gradient U.U x‖ ^ 2 / 4 - Δ U.U x / 2) ∧
      ∀ x, fderiv ℝ U.U x = 0 → (hessianMatrix U.U U.smooth x).det ≠ 0 :=
  ⟨U.dim_pos, U.smooth, U.quadratic_lower, U.confinement, U.morse⟩

/-- Every critical point at the common height has Morse index one. -/
theorem common_height_index_one {d : ℕ} {U : MorsePotential d} (L : CommonHeight U) :
    ∀ x, fderiv ℝ U.U x = 0 → U.U x = L.H →
      ((hessianMatrix U.U U.smooth x).charpoly.roots.filter (fun r => r < 0)).card = 1 :=
  L.index_one

/-- The starting minimum, target clusters and depth conditions carried by `ClusterStart`. -/
theorem cluster_start_assumptions {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) :
    P.h < L.H ∧ P.D ⊆ G.V ∧ P.D.Nonempty ∧ P.u.val.val ∉ P.D ∧
      P.m.val ∈ P.u.val.val ∧ U.U P.m.val = P.h ∧
      (∀ a : ↥A.minima, (∀ v ∈ P.D, a.val ∉ v) → P.h ≤ U.U a.val) ∧
      ∀ a : ↥A.minima, (∀ v ∈ P.D, a.val ∉ v) →
        U.U a.val = P.h → ∃ v ∈ G.V, a.val ∈ v :=
  ⟨P.h_lt_H, P.targets_subset, P.targets_nonempty, P.u.property,
    P.m_mem, P.m_height, P.nontarget_depth, P.depth_in_component⟩

/-- The supplied minimum balls are disjoint, correctly placed, invariant and attracting. -/
theorem minimum_ball_assumptions {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) :
    (∀ m : ↥A.minima, 0 < A.radius m) ∧
      (Pairwise fun m n : ↥A.minima => Disjoint (A.ball m) (A.ball n)) ∧
      (∀ m : ↥A.minima, U.U m.val < L.H →
        A.ball m ⊆ connectedComponentIn {x | U.U x < L.H} m.val) ∧
      (∀ m : ↥A.minima, L.H < U.U m.val → A.ball m ⊆ {x | L.H < U.U x}) ∧
      (∀ m : ↥A.minima, ∀ x ∈ A.ball m, ∀ t ≥ (0 : ℝ),
        TauCeti.forwardSemiflow (fun y => -gradient U.U y) univ t x ∈ A.ball m) ∧
      ∀ m : ↥A.minima, ∀ x ∈ A.ball m,
        Tendsto (fun t => TauCeti.forwardSemiflow (fun y => -gradient U.U y) univ t x)
          atTop (𝓝 m.val) :=
  ⟨A.radius_pos, A.disjoint, A.below, A.above, A.invariant, A.attracts⟩

end EyringKramer.Multiwell.Geometry

end
