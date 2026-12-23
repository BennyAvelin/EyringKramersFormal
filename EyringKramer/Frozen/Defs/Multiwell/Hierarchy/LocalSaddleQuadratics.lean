/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleGeometry

/-! # `EyringKramer.Multiwell.Hierarchy.localSaddleQuadratics` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The original unstable and transverse quadratics on physical coordinates at the saddle. -/
def localSaddleQuadratics {d : ℕ} {U : MorsePotential d} (z : IndexOnePoint U)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ × ℝ :=
  let (e, lam, B) := saddleGeometry z
  let u : ℝ := ⟪x - z.val, e⟫
  let y := WithLp.ofLp (x - z.val - u • e)
  (lam * u ^ 2 / 2, dotProduct y (B *ᵥ y) / 2)


end EyringKramer.Multiwell.Hierarchy

end
