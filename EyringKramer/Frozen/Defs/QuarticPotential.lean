/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib

/-!
# `EyringKramer.quarticPotential`

The quartic double-well potential `(s² - 1)² / 4 + y² / 2` on `ℝ²`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The quartic double well `U(s, y) = (s² - 1)² / 4 + y² / 2` on `ℝ²`. -/
def quarticPotential (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 ^ 2 - 1) ^ 2 / 4 + x 1 ^ 2 / 2

end EyringKramer

end
