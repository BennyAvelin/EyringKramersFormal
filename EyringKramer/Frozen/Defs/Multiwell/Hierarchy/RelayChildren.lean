/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.AvailableBottoms

/-! # `EyringKramer.Multiwell.Hierarchy.relayChildren` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The unpinned children of bottom strictly higher than b. -/
def relayChildren {d : ℕ} {U : MorsePotential d}
    (D : Finset ↥(minima U)) (P : Merger U) (b : ↥(availableBottoms D P)) :
    Finset ↥P.children :=
  Finset.univ.filter fun v => b.val < childBottom P v ∧ ∀ m ∈ D, m.val ∉ v.val

end EyringKramer.Multiwell.Hierarchy

end
