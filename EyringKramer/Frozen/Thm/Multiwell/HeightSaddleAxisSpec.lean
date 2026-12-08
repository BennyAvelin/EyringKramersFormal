/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.Multiwell.HeightSaddlePrecision

import EyringKramer.Provider.Multiwell.HeightSaddleAxisSpec
/-!
# Canonical spectral data at a height saddle
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical Matrix

namespace EyringKramer.Multiwell

/-- Every height saddle has the canonical simple negative eigenpair and a positive
reflected Hessian. The first coordinate of maximal absolute value of the axis is positive. -/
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
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.HeightSaddle.axis_spec z
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer.Multiwell

end
-- FROZEN_ANCHOR_SUFFIX_END
