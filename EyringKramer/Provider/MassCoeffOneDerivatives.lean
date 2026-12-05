/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.LaplaceTerm
public import EyringKramer.Frozen.Defs.HessianMatrix
public import EyringKramer.Frozen.Defs.Jet
public import EyringKramer.Frozen.Defs.EKPotential
import EyringKramer.Coefficients.LaplaceCorrection
import EyringKramer.Frozen.Thm.MassCoeffExplicit
import EyringKramer.Setting.HessianTests

/-!
# Provider for `EyringKramer.massCoeff_one_eq_laplaceTerm`

This module supplies the theorem `EyringKramer.Provider.massCoeff_one_eq_laplaceTerm`
with exactly the statement of `EyringKramer/Frozen/Thm/MassCoeffOneDerivatives.lean`.
-/

public noncomputable section

namespace EyringKramer.Provider

/-- `a_1` in derivatives of the potential: the first mass coefficient is the Laplace correction
of `U` at the starting minimum with covariance `H_a⁻¹`. -/
theorem massCoeff_one_eq_laplaceTerm {d : ℕ} (V : EKPotential d) :
    ∃ hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef,
      massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
          (jet V.U V.isEKPotential.smooth V.mA) 1 =
        laplaceTerm V.U V.isEKPotential.smooth V.mA
          (hessianMatrix V.U V.isEKPotential.smooth V.mA)⁻¹ :=
  by
    refine ⟨(minima_hessian_posDef V).1, ?_⟩
    rw [(EyringKramer.massCoeff_explicit _ _ _).1]
    exact gaussMean_first_weight_eq_laplaceTerm _ _ _ _ _

end EyringKramer.Provider

end
