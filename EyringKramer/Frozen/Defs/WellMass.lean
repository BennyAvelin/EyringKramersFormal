/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.MassBall

/-!
# `EyringKramer.wellMass`

The local Gibbs mass of a ball centered at the first minimum.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The local Gibbs mass `M_{a,ε} = ∫_{B_a} e^{-U/ε} dx`. -/
def wellMass {d : ℕ} {V : EKPotential d} (Ba : MassBall V) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  ∫ x in Metric.ball V.mA Ba.r, Real.exp (-V.U x / ε)

end EyringKramer

end
