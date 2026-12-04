/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.EKPotential

/-!
# `EyringKramer.wellB`

The connected component below the saddle height containing the second minimum.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- `Ω_b`: the connected component of `{U < H}`, `H = U z`, containing `mB`. -/
def wellB {d : ℕ} (V : EKPotential d) : Set (EuclideanSpace ℝ (Fin d)) :=
  connectedComponentIn {x | V.U x < V.U V.z} V.mB

end EyringKramer

end
