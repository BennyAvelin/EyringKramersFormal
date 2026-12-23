/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.MorsePotential

/-! # `EyringKramer.Multiwell.Hierarchy.IndexOnePoint` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- An original-potential critical point with one negative Hessian eigenvalue. -/
def IndexOnePoint {d : ℕ} (U : MorsePotential d) :=
  {z : EuclideanSpace ℝ (Fin d) // fderiv ℝ U.U z = 0 ∧
    ((hessianMatrix U.U U.smooth z).charpoly.roots.filter (fun r => r < 0)).card = 1}


end EyringKramer.Multiwell.Hierarchy

end
