/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerChildren
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerEdges

/-! # `EyringKramer.Multiwell.Hierarchy.mergerLaplacian` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The Laplacian on all children. Each edge contributes +1 on its endpoint diagonals
and −1 between its two endpoints, times its weight. -/
def mergerLaplacian {d : ℕ} {U : MorsePotential d} (P : Merger U)
    (g : ↥P.edges → ℝ) : Matrix ↥P.children ↥P.children ℝ :=
  Matrix.of fun v w => ∑ z : ↥P.edges,
    let endpoint := fun a => ∃ b,
      SeparatingEdge U z.val.val a b ∨ SeparatingEdge U z.val.val b a
    g z * (if endpoint v.val ∧ endpoint w.val then
      if v = w then 1 else -1 else 0)

end EyringKramer.Multiwell.Hierarchy

end
