/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsSeparatingSaddle

/-! # `EyringKramer.Multiwell.Hierarchy.Merger` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- A height and a connected component of its separating-saddle multigraph with an edge. -/
def Merger {d : ℕ} (U : MorsePotential d) :=
  {p : ℝ × Set (Set (EuclideanSpace ℝ (Fin d))) //
    let adjacent := fun v w => ∃ z, U.U z = p.1 ∧
      (SeparatingEdge U z v w ∨ SeparatingEdge U z w v)
    ∃ v, (∃ w, adjacent v w) ∧ p.2 = {w | Relation.ReflTransGen adjacent v w}}

end EyringKramer.Multiwell.Hierarchy

end
