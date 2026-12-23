/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsSeparatingSaddle

/-! # `EyringKramer.Multiwell.Hierarchy.separatingSaddlePoint` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The index-one point underlying an original separating saddle. -/
def separatingSaddlePoint {d : ℕ} {U : MorsePotential d}
    (z : {x : EuclideanSpace ℝ (Fin d) // IsSeparatingSaddle U x}) : IndexOnePoint U :=
  ⟨z.val, by
    obtain ⟨_, _, a, ha, _⟩ := z.property
    exact ha ▸ a.property⟩


end EyringKramer.Multiwell.Hierarchy

end
