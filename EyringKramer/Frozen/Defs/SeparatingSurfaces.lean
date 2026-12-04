/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.IsPiecewiseC1
public import EyringKramer.Frozen.Defs.IsC1Hypersurface

/-!
# `EyringKramer.separatingSurfaces`

Closed embedded `C¹` hypersurfaces disjoint from two sets that meet every piecewise `C¹` path
joining those sets.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- `𝒮(A,B)`: closed embedded `C¹` hypersurfaces disjoint from `A ∪ B` that meet every piecewise
`C¹` path joining `A` to `B`. -/
def separatingSurfaces {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) :
    Set (Set (EuclideanSpace ℝ (Fin d))) :=
  {S | IsC1Hypersurface S ∧ Disjoint S (A ∪ B) ∧
    ∀ γ : ℝ → EuclideanSpace ℝ (Fin d), IsPiecewiseC1 γ → γ 0 ∈ A → γ 1 ∈ B →
      ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ S}

end EyringKramer

end
