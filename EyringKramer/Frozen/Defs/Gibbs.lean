/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.EKPotential

/-!
# `EyringKramer.gibbs`

The unnormalized Gibbs measure with density `exp (-U / ε)` relative to Lebesgue measure.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The unnormalized Gibbs measure `dμ_ε = e^{-U/ε} dx`, `0 < ε ≤ 1`. -/
def gibbs {d : ℕ} (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x => ENNReal.ofReal (Real.exp (-V.U x / ε))

end EyringKramer

end
