/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.EdgeDifference
/-!
# `EyringKramer.Multiwell.groundedLaplacian`

The weighted grounded Laplacian, linear also in signed real edge coefficients.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The weighted grounded Laplacian, linear also in signed real edge coefficients. -/
def groundedLaplacian {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (D : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (g : ↥G.E → ℝ) :
    Matrix {v : ↥G.V // v.val ∉ D} {v : ↥G.V // v.val ∉ D} ℝ :=
  Matrix.of fun v w =>
    ∑ z, g z * edgeDifference G D z (fun a => if a = v then 1 else 0) *
      edgeDifference G D z (fun a => if a = w then 1 else 0)

end EyringKramer.Multiwell

end
