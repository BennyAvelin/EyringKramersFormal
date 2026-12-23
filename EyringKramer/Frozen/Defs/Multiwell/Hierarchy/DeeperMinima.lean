/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.Depth

/-! # `EyringKramer.Multiwell.Hierarchy.deeperMinima` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The absorbing minima with label depth strictly greater than s. -/
def deeperMinima {d : ℕ} {U : MorsePotential d}
    (M : MergerLabelling U) (s : ℝ) : Finset ↥(minima U) :=
  Finset.univ.filter fun m => (s : WithTop ℝ) < depth M m

end EyringKramer.Multiwell.Hierarchy

end
