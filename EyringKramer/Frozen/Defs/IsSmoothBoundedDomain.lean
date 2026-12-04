/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib

/-!
# `EyringKramer.IsSmoothBoundedDomain`

Open, connected, bounded sets with smooth local defining functions at their boundary.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- `D` is a bounded smooth domain: open, connected and bounded, and near each boundary point
`D` is the negative set of a smooth defining function with nonvanishing derivative. -/
def IsSmoothBoundedDomain {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen D ∧ IsConnected D ∧ Bornology.IsBounded D ∧
    ∀ x ∈ frontier D, ∃ W ∈ 𝓝 x, ∃ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧
      (∀ y ∈ W, fderiv ℝ φ y ≠ 0) ∧ ∀ y ∈ W, (y ∈ D ↔ φ y < 0)

end EyringKramer

end
