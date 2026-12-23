/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ChildBottom
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.Minima

/-! # `EyringKramer.Multiwell.Hierarchy.availableBottoms` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The distinct bottoms among children containing no pinned minimum. -/
def availableBottoms {d : ℕ} {U : MorsePotential d}
    (D : Finset ↥(minima U)) (P : Merger U) : Finset ℝ :=
  ((Finset.univ : Finset ↥P.children).filter fun v => ∀ m ∈ D, m.val ∉ v.val).image
    (childBottom P)

end EyringKramer.Multiwell.Hierarchy

end
