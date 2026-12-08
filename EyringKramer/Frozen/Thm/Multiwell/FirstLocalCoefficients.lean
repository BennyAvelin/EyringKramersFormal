/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.Multiwell.SaddleCorrection
public import EyringKramer.Frozen.Defs.LaplaceTerm

import EyringKramer.Provider.Multiwell.FirstLocalCoefficients
/-!
# `EyringKramer.Multiwell.first_local_coefficients`

The explicit first corrections at the minima and at every height saddle.
-/
set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The explicit first corrections at the minima and at every height saddle. -/
theorem first_local_coefficients {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) :
    (∃ Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef,
      ∀ m : ↥A.minima,
        massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) 1 =
          laplaceTerm U.U U.smooth m.val (hessianMatrix U.U U.smooth m.val)⁻¹) ∧
    ∀ z : HeightSaddle L, ∃ F : SaddleFrame z, ∀ p (hp : IsCorrectorSeq F.data p),
      capCoeff F.data p hp 1 = laplaceTerm U.U U.smooth z.val z.precision⁻¹ -
        saddleCorrection F p hp :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.first_local_coefficients A
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer.Multiwell

end
-- FROZEN_ANCHOR_SUFFIX_END
