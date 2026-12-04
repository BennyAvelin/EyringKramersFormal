/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.SaddleI
public import EyringKramer.Frozen.Defs.SaddleZ

/-!
# `EyringKramer.saddleK`

The leading capacity prefactor assembled from the saddle height and longitudinal and transverse
Gaussian integrals.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The capacity prefactor `K_ε = ε e^{-H/ε} Z_ε / I_ε`, `H = U z`. -/
def saddleK {d : ℕ} (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  ε * Real.exp (-V.U V.z / ε) * saddleZ V ε / saddleI V ε

end EyringKramer

end
