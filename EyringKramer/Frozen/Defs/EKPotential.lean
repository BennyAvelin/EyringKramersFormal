/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.IsEKPotential

/-!
# `EyringKramer.EKPotential`

A smooth confining potential with two nondegenerate minima and one nondegenerate saddle of index
one, together with these three critical points.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- A smooth confining potential `U` with two nondegenerate minima `mA`, `mB` and one saddle `z`
of index one, satisfying `IsEKPotential U mA mB z`. -/
structure EKPotential (d : ℕ) where
  U : EuclideanSpace ℝ (Fin d) → ℝ
  mA : EuclideanSpace ℝ (Fin d)
  mB : EuclideanSpace ℝ (Fin d)
  z : EuclideanSpace ℝ (Fin d)
  isEKPotential : IsEKPotential U mA mB z

end EyringKramer

end
