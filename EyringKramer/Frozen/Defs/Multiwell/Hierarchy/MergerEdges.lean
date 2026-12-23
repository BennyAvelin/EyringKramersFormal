/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.Merger
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SeparatingSaddlePoint
import EyringKramer.Multiwell.Geometry.Sublevels

/-! # `EyringKramer.Multiwell.Hierarchy.Merger.edges` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The separating saddles incident to the component, one edge per critical point. -/
def Merger.edges {d : ℕ} {U : MorsePotential d} (P : Merger U) :
    Finset {z : EuclideanSpace ℝ (Fin d) // IsSeparatingSaddle U z} :=
  let edges := {z : {x : EuclideanSpace ℝ (Fin d) // IsSeparatingSaddle U x} |
    U.U z.val = P.val.1 ∧ ∃ v w, SeparatingEdge U z.val v w ∧ (v ∈ P.val.2 ∨ w ∈ P.val.2)}
  Set.Finite.toFinset (s := edges) (by
    refine ((Geometry.finite_critical_sublevel U P.val.1).preimage
      Subtype.val_injective.injOn).subset ?_
    intro z hz
    exact ⟨(separatingSaddlePoint z).property.1, hz.1.le⟩)

end EyringKramer.Multiwell.Hierarchy

end
