/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.CommonHeight
/-!
# `EyringKramer.Multiwell.IsCluster`

A connected component of the strict sublevel of the common height.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- A connected component of the strict sublevel of the common height. -/
def IsCluster {d : ℕ} {U : MorsePotential d} (L : CommonHeight U)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ x, U.U x < L.H ∧ Ω = connectedComponentIn {y | U.U y < L.H} x

end EyringKramer.Multiwell

end
