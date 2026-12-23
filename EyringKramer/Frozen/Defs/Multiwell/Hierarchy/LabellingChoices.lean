/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerChildren
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.Minima

/-! # `EyringKramer.Multiwell.Hierarchy.LabellingChoices` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- Data selected by the descent: the initial minimum, representatives and assigned heights. -/
structure LabellingChoices {d : ℕ} (U : MorsePotential d) where
  initial : ↥(minima U)
  inherited : Merger U → ↥(minima U)
  representative : (P : Merger U) → ↥P.children → ↥(minima U)
  label : ↥(minima U) → WithTop ℝ

end EyringKramer.Multiwell.Hierarchy

end
