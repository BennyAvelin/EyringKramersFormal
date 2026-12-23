/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SeparatingEdge

/-! # `EyringKramer.Multiwell.Hierarchy.IsSeparatingSaddle` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The local descending sides at the saddle lie in different original sublevel clusters. -/
def IsSeparatingSaddle {d : ℕ} (U : MorsePotential d)
    (z : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ tail head, SeparatingEdge U z tail head


end EyringKramer.Multiwell.Hierarchy

end
