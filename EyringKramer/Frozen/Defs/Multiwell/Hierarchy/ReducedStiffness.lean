/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ActiveChildren
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.RelayChildren

/-! # `EyringKramer.Multiwell.Hierarchy.reducedStiffness` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The Schur complement on the active children after deleting the ground rows and columns. -/
def reducedStiffness {d : ℕ} {U : MorsePotential d}
    (D : Finset ↥(minima U)) (P : Merger U) (b : ↥(availableBottoms D P))
    (C : Matrix ↥P.children ↥P.children ℝ)
    (_hR : IsUnit (C.submatrix (Subtype.val : ↥(relayChildren D P b) → ↥P.children)
      Subtype.val).det) : Matrix ↥(activeChildren D P b) ↥(activeChildren D P b) ℝ :=
  let a : ↥(activeChildren D P b) → ↥P.children := Subtype.val
  let r : ↥(relayChildren D P b) → ↥P.children := Subtype.val
  C.submatrix a a - C.submatrix a r * (C.submatrix r r)⁻¹ * C.submatrix r a

end EyringKramer.Multiwell.Hierarchy

end
