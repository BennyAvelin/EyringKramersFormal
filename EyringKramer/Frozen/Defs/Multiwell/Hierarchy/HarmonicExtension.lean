/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ReducedStiffness

/-! # `EyringKramer.Multiwell.Hierarchy.harmonicExtension` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The active identity, harmonic relay values, and zero on the ground, as a matrix. -/
def harmonicExtension {d : ℕ} {U : MorsePotential d}
    (D : Finset ↥(minima U)) (P : Merger U) (b : ↥(availableBottoms D P))
    (C : Matrix ↥P.children ↥P.children ℝ)
    (_hR : IsUnit (C.submatrix (Subtype.val : ↥(relayChildren D P b) → ↥P.children)
      Subtype.val).det) : Matrix ↥P.children ↥(activeChildren D P b) ℝ :=
  let a : ↥(activeChildren D P b) → ↥P.children := Subtype.val
  let r : ↥(relayChildren D P b) → ↥P.children := Subtype.val
  let ext := -((C.submatrix r r)⁻¹ * C.submatrix r a)
  Matrix.of fun v w =>
    if v = w.val then 1
    else if hv : v ∈ relayChildren D P b then ext ⟨v, hv⟩ w else 0

end EyringKramer.Multiwell.Hierarchy

end
