/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.WellA

/-!
# `EyringKramer.MassBall`

A positive-radius ball centered at the first minimum whose closed ball lies in the corresponding
well.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- A mass ball `B_a = B(mA, r)`: a ball centered at `mA` with closure in `Ω_a`. -/
structure MassBall {d : ℕ} (V : EKPotential d) where
  r : ℝ
  r_pos : 0 < r
  closedBall_subset : Metric.closedBall V.mA r ⊆ wellA V

end EyringKramer

end
