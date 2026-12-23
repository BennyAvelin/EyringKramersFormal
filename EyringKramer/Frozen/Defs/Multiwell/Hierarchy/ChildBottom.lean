/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerChildren

/-! # `EyringKramer.Multiwell.Hierarchy.childBottom` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The least potential among the local minima of this child. -/
def childBottom {d : ℕ} {U : MorsePotential d} (P : Merger U) (v : ↥P.children) : ℝ :=
  sInf (U.U '' (v.val ∩ {m | IsLocalMin U.U m}))

end EyringKramer.Multiwell.Hierarchy

end
