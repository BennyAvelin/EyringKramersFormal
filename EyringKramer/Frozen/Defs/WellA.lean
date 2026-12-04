/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.EKPotential

/-!
# `EyringKramer.wellA`

The connected component below the saddle height containing the first minimum.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- `Ω_a`: the connected component of `{U < H}`, `H = U z`, containing `mA`. -/
def wellA {d : ℕ} (V : EKPotential d) : Set (EuclideanSpace ℝ (Fin d)) :=
  connectedComponentIn {x | V.U x < V.U V.z} V.mA

end EyringKramer

end
