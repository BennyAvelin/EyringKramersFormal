/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.GroundedLaplacian
/-!
# `EyringKramer.Multiwell.groundedGreen`

The grounded Green matrix, on the carrier where the grounded determinant is a unit.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The grounded Green matrix, on the carrier where the grounded determinant is a unit. -/
def groundedGreen {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (g : ↥G.E → ℝ)
    (_h : IsUnit (groundedLaplacian G D g).det) :
    Matrix {v : ↥G.V // v.val ∉ D} {v : ↥G.V // v.val ∉ D} ℝ :=
  (groundedLaplacian G D g)⁻¹

end EyringKramer.Multiwell

end
