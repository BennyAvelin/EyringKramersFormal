/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Local Sobolev membership and one-sided boundary traces

`MemH1NearBoundary` expresses local `H¹` membership on open neighborhoods crossing the
frontier. `HasBoundaryTrace D u t` means that the mean absolute deviation from `t x`
over `D ∩ ball x r` tends to zero at surface-almost every boundary point. The exterior
trace uses the side `(closure D)ᶜ`. Surface measure is `μHE[d - 1]`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace

namespace EyringKramer

/-- Local `H¹` membership on open neighborhoods crossing the boundary of `D`. -/
def MemH1NearBoundary {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ x ∈ frontier D, ∃ Ω : Opens (EuclideanSpace ℝ (Fin d)), x ∈ Ω ∧
    ∃ w : TauCeti.W1p volume Ω 2,
      (fun y => TauCeti.W1p.value w y) =ᵐ[volume.restrict Ω] u

/-- The one-sided boundary trace, expressed by local mean absolute deviation. -/
def HasBoundaryTrace {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (u t : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ᵐ x ∂(μHE[d - 1]).restrict (frontier D),
    Tendsto (fun r : ℝ =>
      (volume (D ∩ Metric.ball x r)).toReal⁻¹ *
        ∫ y in D ∩ Metric.ball x r, |u y - t x|) (𝓝[>] 0) (𝓝 0)

end EyringKramer

end
