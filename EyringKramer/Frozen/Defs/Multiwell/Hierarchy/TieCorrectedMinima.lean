/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.DeeperMinima
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerTie

/-! # `EyringKramer.Multiwell.Hierarchy.tieCorrectedMinima` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- Remove the inherited minimum of every merger with a tie at the given depth. -/
def tieCorrectedMinima {d : ℕ} {U : MorsePotential d}
    (M : MergerLabelling U) (s : ℝ) : Finset ↥(minima U) :=
  (deeperMinima M s).filter fun m => ¬ ∃ P, MergerTie M s P ∧ M.val.inherited P = m

end EyringKramer.Multiwell.Hierarchy

end
