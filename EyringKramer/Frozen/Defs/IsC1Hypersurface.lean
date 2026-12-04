/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib

/-!
# `EyringKramer.IsC1Hypersurface`

Closed embedded hypersurfaces described locally as regular level sets of `C¹` functions.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- `S` is a closed embedded `C¹` hypersurface (closed as a subset, not necessarily compact): near
each of its points it is the zero set of a `C¹` function with nonvanishing derivative. -/
def IsC1Hypersurface {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsClosed S ∧ ∀ x ∈ S, ∃ W ∈ 𝓝 x, ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ 1 φ ∧
    (∀ y ∈ W, fderiv ℝ φ y ≠ 0) ∧ ∀ y ∈ W, (y ∈ S ↔ φ y = 0)

end EyringKramer

end
