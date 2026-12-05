/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.LaplaceTerm
public import EyringKramer.Frozen.Defs.HessianMatrix
public import EyringKramer.Frozen.Defs.Jet
public import EyringKramer.Frozen.Defs.EKPotential

import EyringKramer.Provider.MassCoeffOneDerivatives
/-!
# `EyringKramer.massCoeff_one_eq_laplaceTerm`

The first mass coefficient in derivatives of the potential.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- `a_1` in derivatives of the potential: the first mass coefficient is the Laplace correction
of `U` at the starting minimum with covariance `H_a⁻¹`. -/
theorem massCoeff_one_eq_laplaceTerm {d : ℕ} (V : EKPotential d) :
    ∃ hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef,
      massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
          (jet V.U V.isEKPotential.smooth V.mA) 1 =
        laplaceTerm V.U V.isEKPotential.smooth V.mA
          (hessianMatrix V.U V.isEKPotential.smooth V.mA)⁻¹ :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.massCoeff_one_eq_laplaceTerm V
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
