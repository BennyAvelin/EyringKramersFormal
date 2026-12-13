/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Spectral.Foundations.Forms

/-! # The supplied spectral setting and target sets

The standing assumptions are fields of the supplied landscape, graph and minimum-ball records.
The target is the union of the minimum balls in the selected clusters.
-/

public section

open scoped Laplacian

namespace EyringKramer.Multiwell.Spectral.Interfaces

/-- Extract the standing setting from the supplied records and target data. -/
theorem setting_fields {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L) (D : Finset (Set (Point d)))
    (hD : D ⊆ G.V) (hne : D.Nonempty) (h : ℝ) (hh : h < L.H) :
    0 < d ∧ ContDiff ℝ (⊤ : ℕ∞) U.U ∧
      (∃ a > (0 : ℝ), ∃ b : ℝ, ∀ x, a * ‖x‖ ^ 2 - b ≤ U.U x) ∧
      (∃ K : Set (Point d), IsCompact K ∧
        ∀ x ∉ K, 1 ≤ ‖gradient U.U x‖ ^ 2 / 4 - Δ U.U x / 2) ∧
      (∀ x, fderiv ℝ U.U x = 0 → (hessianMatrix U.U U.smooth x).det ≠ 0) ∧
      (∀ x, fderiv ℝ U.U x = 0 → U.U x = L.H →
        ((hessianMatrix U.U U.smooth x).charpoly.roots.filter (fun r => r < 0)).card = 1) ∧
      (∀ v ∈ G.V, IsCluster L v) ∧
      (∀ v ∈ G.V, ∀ w ∈ G.V,
        Relation.ReflTransGen (fun a b =>
          ∃ z ∈ G.E, (G.tail z = a ∧ G.head z = b) ∨ (G.tail z = b ∧ G.head z = a)) v w) ∧
      (∀ m, m ∈ A.minima ↔ IsLocalMin U.U m) ∧
      (∀ m, 0 < A.radius m) ∧ D ⊆ G.V ∧ D.Nonempty ∧ h < L.H :=
  ⟨U.dim_pos, U.smooth, U.quadratic_lower, U.confinement, U.morse, L.index_one,
    G.vertex_cluster, G.connected, A.mem_minima, A.radius_pos, hD, hne, hh⟩

/-- The target is a compact closed union of cluster balls, and its exterior is open. -/
theorem targetSet_eq_clusterBalls {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (D : Finset (Set (Point d))) :
    targetSet A D = ⋃ v ∈ D, A.clusterBalls v ∧
      exteriorSet A D = (⋃ v ∈ D, A.clusterBalls v)ᶜ ∧
      IsCompact (targetSet A D) ∧ IsClosed (targetSet A D) ∧ IsOpen (exteriorSet A D) := by
  have hTarget : targetSet A D = ⋃ v ∈ D, A.clusterBalls v := by
    apply Set.ext
    intro x
    simp only [mem_targetSet, Set.mem_iUnion, exists_prop, MinimumBalls.mem_clusterBalls]
    constructor
    · rintro ⟨m, ⟨v, hv, hmv⟩, hx⟩
      exact ⟨v, hv, m, hmv, hx⟩
    · rintro ⟨v, hv, m, hmv, hx⟩
      exact ⟨m, ⟨v, hv, hmv⟩, hx⟩
  have hExterior : exteriorSet A D = (⋃ v ∈ D, A.clusterBalls v)ᶜ := by
    rw [exteriorSet, hTarget]
  have hCompact : IsCompact (targetSet A D) := by
    rw [targetSet_eq_closedBallUnion]
    exact isCompact_closedBallUnion Subtype.val A.radius _
  have hClosed := hCompact.isClosed
  exact ⟨hTarget, hExterior, hCompact, hClosed, hClosed.isOpen_compl⟩

end EyringKramer.Multiwell.Spectral.Interfaces
