/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.LocalSaddle.FirstLocalCoefficients

/-!
# Provider for `EyringKramer.Multiwell.first_local_coefficients`

This wrapper applies the theorem proved in `Multiwell/LocalSaddle/` with exactly the statement
of the main theorem.
-/

public section

namespace EyringKramer.Provider.Multiwell

open EyringKramer.Multiwell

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
  EyringKramer.Multiwell.LocalSaddle.first_local_coefficients A

end EyringKramer.Provider.Multiwell
