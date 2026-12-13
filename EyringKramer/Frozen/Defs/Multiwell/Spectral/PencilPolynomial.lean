/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.GroundedLaplacian

/-!
# The determinant polynomial of the finite pencil
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

open Classical in
/-- The determinant polynomial `det(C - X diag m)` of the finite pencil. -/
def pencilPolynomial {I : Type*} [Fintype I] (C : Matrix I I ℝ) (m : I → ℝ) :
    Polynomial ℝ :=
  Matrix.det (C.map (Polynomial.C (R := ℝ)) - Polynomial.X (R := ℝ) •
    Matrix.diagonal (fun i => Polynomial.C (m i)))

end EyringKramer.Multiwell.Spectral

end
