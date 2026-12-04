/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Setting.SmoothDomainCharts
public import EyringKramer.Setting.BoundaryTrace

/-!
# The frontier of the exterior of a smooth domain

A smooth bounded domain is regular open, and its exterior has the same frontier.
In positive dimension this follows from Lipschitz charts. Dimension zero is discrete.
Local `H¹` membership near the frontier transfers from the domain to its exterior.
-/

public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace

namespace EyringKramer

/-- A smooth bounded domain is regular open. -/
theorem IsSmoothBoundedDomain.interior_closure {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsSmoothBoundedDomain D) :
    interior (closure D) = D := by
  cases d with
  | zero => rw [(isClopen_discrete D).isClosed.closure_eq, hD.1.interior_eq]
  | succ n => exact hD.isLipschitzDomain.interior_closure

/-- The exterior of a smooth bounded domain has exactly the same frontier. -/
theorem IsSmoothBoundedDomain.frontier_exterior {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsSmoothBoundedDomain D) :
    frontier (closure D)ᶜ = frontier D := by
  cases d with
  | zero =>
    rw [(isClopen_discrete D).frontier_eq, (isClopen_discrete (closure D)ᶜ).frontier_eq]
  | succ n => rw [frontier_compl, hD.isLipschitzDomain.frontier_closure]

/-- Local Sobolev membership across a smooth boundary also holds for the exterior. -/
theorem MemH1NearBoundary.exterior {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsSmoothBoundedDomain D)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : MemH1NearBoundary D u) :
    MemH1NearBoundary (closure D)ᶜ u := by
  simpa only [MemH1NearBoundary, hD.frontier_exterior] using hu

end EyringKramer

end
