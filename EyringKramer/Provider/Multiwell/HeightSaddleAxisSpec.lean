/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.HeightSaddlePrecision

import EyringKramer.Multiwell.Geometry.SaddleSpectrum

/-!
# Provider for `EyringKramer.Multiwell.HeightSaddle.axis_spec`

This wrapper applies the theorem proved in `Multiwell/Geometry/` with exactly the statement of
the main theorem.
-/

public section

namespace EyringKramer.Provider.Multiwell

open EyringKramer.Multiwell Matrix

/-- A height saddle has the canonical simple negative eigenpair, its rank-one projector,
a positive reflected Hessian and the least-index maximal-positive-coordinate witness. -/
theorem HeightSaddle.axis_spec {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) :
    0 < z.lam ∧ ‖z.axis‖ = 1 ∧
    hessianMatrix U.U U.smooth z.val *ᵥ WithLp.ofLp z.axis = (-z.lam) • WithLp.ofLp z.axis ∧
    (hessianMatrix U.U U.smooth z.val).charpoly.roots.filter (fun r => r < 0) = {-z.lam} ∧
    (∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      hessianMatrix U.U U.smooth z.val *ᵥ WithLp.ofLp v = (-z.lam) • WithLp.ofLp v →
        v = z.axis ∨ v = -z.axis) ∧
    z.proj = vecMulVec (WithLp.ofLp z.axis) (WithLp.ofLp z.axis) ∧
    z.precision.PosDef ∧
    ∃ k : Fin d, 0 < z.axis k ∧
      (∀ i, |z.axis i| ≤ z.axis k) ∧ (∀ i < k, |z.axis i| < z.axis k) :=
  EyringKramer.Multiwell.Geometry.height_saddle_axis_spec z

end EyringKramer.Provider.Multiwell
