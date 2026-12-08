/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Jet
public import EyringKramer.Frozen.Defs.LaplaceTerm
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls

import EyringKramer.Coefficients.LaplaceCorrection
import EyringKramer.Coefficients.WeightPolynomials

/-! # The first mass coefficient at a minimum -/

public section

namespace EyringKramer.Multiwell.Mass

/-- The first mass coefficient at a minimum is the Laplace correction with inverse Hessian
covariance. -/
theorem minimum_massCoeff_one {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (m : ↥A.minima) (hQ : (hessianMatrix U.U U.smooth m.val).PosDef) :
    massCoeff (hessianMatrix U.U U.smooth m.val) hQ (jet U.U U.smooth m.val) 1 =
      laplaceTerm U.U U.smooth m.val (hessianMatrix U.U U.smooth m.val)⁻¹ := by
  rw [(massCoeff_one_two _ hQ _).1]
  exact gaussMean_first_weight_eq_laplaceTerm U.U U.smooth m.val _ hQ

end EyringKramer.Multiwell.Mass

end
