/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.HarmonicExtension
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilPolynomial

/-! # `EyringKramer.Multiwell.Hierarchy.firstSplitting` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The splitting matrix on columns of an M₀-orthonormal leading eigenspace basis. -/
def firstSplitting {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (T : Matrix I J ℝ) (C₁ : Matrix I I ℝ) (M₁ : J → ℝ) (μ : ℝ)
    (V : Matrix J K ℝ) : Matrix K K ℝ :=
  (T * V)ᵀ * C₁ * (T * V) - μ • (Vᵀ * Matrix.diagonal M₁ * V)

end EyringKramer.Multiwell.Hierarchy

end
