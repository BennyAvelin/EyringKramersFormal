/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Setting.BoundaryTraceProperties
public import EyringKramer.Setting.SobolevBoundaryLocalization
public import EyringKramer.Setting.SmoothDomainTraceMean

/-!
# Sobolev traces across a smooth boundary

Whole-space localization and the two one-sided mean limits give a common `L²`
trace from both sides of a smooth bounded domain. If the function is constant almost
everywhere in the domain, the common trace has that value surface-almost everywhere.
-/

public noncomputable section

open MeasureTheory Filter Topology Set

namespace EyringKramer

/-- A function locally in `H¹` across a smooth bounded boundary has a common `L²`
trace from both sides, and interior constants give the same boundary constants. -/
theorem sobolev_traces_match {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (hD : IsSmoothBoundedDomain D) (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : MemH1NearBoundary D u) :
    ∃ t : EuclideanSpace ℝ (Fin d) → ℝ,
      MemLp t 2 ((μHE[d - 1]).restrict (frontier D)) ∧
      HasBoundaryTrace D u t ∧ HasBoundaryTrace (closure D)ᶜ u t ∧
      ∀ c : ℝ, (∀ᵐ x ∂volume.restrict D, u x = c) →
        t =ᵐ[(μHE[d - 1]).restrict (frontier D)] (fun _ => c) := by
  cases d with
  | zero =>
    exact sobolev_traces_match_of_frontier_eq_empty D (isClopen_discrete D).frontier_eq u
  | succ n =>
    obtain ⟨V, hDV, w, hw⟩ := hu.exists_wholeSpace_near_frontier
      (Metric.isCompact_of_isClosed_isBounded isClosed_frontier
        (hD.2.2.1.closure.subset frontier_subset_closure))
    let t : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := hD.wholeSpaceTrace w
    obtain ⟨hin, hout⟩ := hD.wholeSpaceTrace_joint w
    have hinu : HasBoundaryTrace D u t :=
      hin.congr_left_of_nhds_frontier V.isOpen hDV hw.symm
    have houtu : HasBoundaryTrace (closure D)ᶜ u t :=
      hout.congr_left_of_nhds_frontier V.isOpen (hD.frontier_exterior ▸ hDV) hw.symm
    refine ⟨t, ?_, hinu, houtu,
      fun c hc => HasBoundaryTrace.ae_eq_const_of_ae_eq_const hD.1 hinu hc⟩
    simpa only [Nat.add_sub_cancel] using hD.wholeSpaceTrace_memLp_surface w

end EyringKramer

end
