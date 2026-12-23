/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerLabelling

/-! # `EyringKramer.Multiwell.Hierarchy.depth` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The label height minus the potential at the labelled minimum. -/
def depth {d : ℕ} {U : MorsePotential d}
    (M : MergerLabelling U) (m : ↥(minima U)) : WithTop ℝ :=
  M.val.label m + (↑(-U.U m.val) : WithTop ℝ)

end EyringKramer.Multiwell.Hierarchy

end
