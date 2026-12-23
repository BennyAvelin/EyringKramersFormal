/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.LocalSaddleBox

/-! # `EyringKramer.Multiwell.Hierarchy.LocalSaddleBox.domain` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The open physical product box N_z of the original potential. -/
def LocalSaddleBox.domain {d : ℕ} {U : MorsePotential d} {z : IndexOnePoint U}
    (N : LocalSaddleBox z) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (localSaddleQuadratics z x).1 < 4 * N.r ∧ (localSaddleQuadratics z x).2 < N.r}


end EyringKramer.Multiwell.Hierarchy

end
