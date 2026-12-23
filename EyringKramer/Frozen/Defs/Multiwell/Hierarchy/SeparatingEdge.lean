/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleGeometry

/-! # `EyringKramer.Multiwell.Hierarchy.SeparatingEdge` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The negative and positive local descending components lie in distinct clusters. -/
def SeparatingEdge {d : ℕ} (U : MorsePotential d) (z : EuclideanSpace ℝ (Fin d))
    (tail head : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ a : IndexOnePoint U, a.val = z ∧
    let V := {x | U.U x < U.U z}
    let e := (saddleGeometry a).1
    tail ≠ head ∧
    (∃ x ∈ V, tail = connectedComponentIn V x) ∧
    (∃ x ∈ V, head = connectedComponentIn V x) ∧
    ∃ R > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) R,
      let W := Metric.ball z r ∩ V
      ∃ Lneg Lpos : Set (EuclideanSpace ℝ (Fin d)),
        Lneg ≠ Lpos ∧ (∃ x ∈ W, Lneg = connectedComponentIn W x) ∧
        (∃ x ∈ W, Lpos = connectedComponentIn W x) ∧ W = Lneg ∪ Lpos ∧
        z ∈ closure Lneg ∧ z ∈ closure Lpos ∧ Lneg ⊆ tail ∧ Lpos ⊆ head ∧
        ∃ ρ > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) ρ, z - t • e ∈ Lneg ∧ z + t • e ∈ Lpos

end EyringKramer.Multiwell.Hierarchy

end
