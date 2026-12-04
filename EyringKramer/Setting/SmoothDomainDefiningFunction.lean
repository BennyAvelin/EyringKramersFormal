/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.IsSmoothBoundedDomain

/-!
# Local defining functions near a smooth boundary

Near each frontier point, a smooth bounded domain is described by the strict sublevel
of a smooth defining function that vanishes at that point and has nonzero derivative
throughout the neighborhood.
-/

public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace

namespace EyringKramer

private theorem defining_nonpos_on_closure {d : ℕ}
    {D V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    (hdef : ∀ y ∈ V, y ∈ D ↔ φ y < 0) :
    ∀ y ∈ V ∩ closure D, φ y ≤ 0 := by
  have hsub : V ∩ D ⊆ {y | φ y ≤ 0} := by
    intro y hy
    exact ((hdef y hy.1).1 hy.2).le
  have hcl := closure_minimal hsub (isClosed_le hφ continuous_const)
  intro y hy
  exact hcl (hV.inter_closure hy)

/-- At a boundary point one may take an open defining-function neighborhood, and its
defining function vanishes at that point. -/
theorem IsSmoothBoundedDomain.exists_open_definingFunction {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsSmoothBoundedDomain D)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ frontier D) :
    ∃ V : Set (EuclideanSpace ℝ (Fin d)), IsOpen V ∧ x ∈ V ∧
      ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) φ ∧ φ x = 0 ∧
        (∀ y ∈ V, fderiv ℝ φ y ≠ 0) ∧ ∀ y ∈ V, (y ∈ D ↔ φ y < 0) := by
  obtain ⟨W, hW, φ, hφ, hder, hdef⟩ := hD.2.2.2 x hx
  obtain ⟨V, hVW, hV, hxV⟩ := mem_nhds_iff.1 hW
  have hnonpos := defining_nonpos_on_closure hV hφ.continuous
    (fun y hy => hdef y (hVW hy))
  have hxD : x ∉ D := by
    rw [hD.1.frontier_eq] at hx
    exact hx.2
  have hzero : φ x = 0 := by
    apply le_antisymm (hnonpos x ⟨hxV, frontier_subset_closure hx⟩)
    exact le_of_not_gt (fun h => hxD ((hdef x (hVW hxV)).2 h))
  exact ⟨V, hV, hxV, φ, hφ, hzero, fun y hy => hder y (hVW hy),
    fun y hy => hdef y (hVW hy)⟩

end EyringKramer

end
