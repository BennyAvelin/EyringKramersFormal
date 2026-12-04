/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import EyringKramer.Frozen.Defs.SaddleLam
public import EyringKramer.Frozen.Defs.IsEKPotential

import EyringKramer.Provider.SaddleAxisSpec
/-!
# `EyringKramer.saddleAxis_spec`

Spectral characterization of the canonical unstable saddle direction, eigenvalue, and rank-one
projection.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The canonical saddle data satisfy: `λ > 0`, `-λ` is the negative eigenvalue of `H_z` (its
only negative root), `e` is a unit eigenvector for it, every unit eigenvector for `-λ` is `±e`,
and `saddleProj V = e eᵀ`. -/
theorem saddleAxis_spec {d : ℕ} (V : EKPotential d) :
    0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧
    hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp (saddleAxis V) =
      (-saddleLam V) • WithLp.ofLp (saddleAxis V) ∧
    (hessianMatrix V.U V.isEKPotential.smooth V.z).charpoly.roots.filter (fun r => r < 0) =
      {-saddleLam V} ∧
    (∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp v =
        (-saddleLam V) • WithLp.ofLp v → v = saddleAxis V ∨ v = -saddleAxis V) ∧
    saddleProj V = vecMulVec (WithLp.ofLp (saddleAxis V)) (WithLp.ofLp (saddleAxis V)) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.saddleAxis_spec V
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
