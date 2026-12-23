/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.MorsePotential

import EyringKramer.Multiwell.Spectral.Interfaces.Sublevels

/-! # `EyringKramer.Multiwell.Hierarchy.minima` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The full finite set of local minima of the original potential. -/
def minima {d : ℕ} (U : MorsePotential d) : Finset (EuclideanSpace ℝ (Fin d)) :=
  Set.Finite.toFinset (s := {x | IsLocalMin U.U x}) (by
    exact Spectral.Interfaces.finite_local_minima U)

end EyringKramer.Multiwell.Hierarchy

end
