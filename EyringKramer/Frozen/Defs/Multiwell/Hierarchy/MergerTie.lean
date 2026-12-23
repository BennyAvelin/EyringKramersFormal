/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.Depth

/-! # `EyringKramer.Multiwell.Hierarchy.MergerTie` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- A new label at depth s shares the potential of its merger's inherited minimum. -/
def MergerTie {d : ℕ} {U : MorsePotential d}
    (M : MergerLabelling U) (s : ℝ) (P : Merger U) : Prop :=
  ∃ v : ↥P.children,
    let m := M.val.representative P v
    m ≠ M.val.inherited P ∧ depth M m = (s : WithTop ℝ) ∧ U.U m.val = U.U (M.val.inherited P).val

end EyringKramer.Multiwell.Hierarchy

end
