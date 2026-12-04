/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Calculus.Taylor
public import EyringKramer.Lib.Gaussian.Density
public import EyringKramer.Frozen.Defs.EKPotential

/-!
# Formulas for the minimum Laplace expansion

Define the leading well mass `wellMassLeading` and the continued rescaled Gibbs
weight `minimumWeight` at the starting minimum. The integral Taylor remainder
defines the weight for every scaling parameter, including zero.
-/

@[expose] public noncomputable section

namespace EyringKramer.Time

/-- The Gaussian normalization at the minimum times its Gibbs exponential factor. -/
def wellMassLeading {d : ℕ} (V : EKPotential d) (ε : Set.Ioc (0 : ℝ) 1) : ℝ :=
  quadraticNormalization (hessianMatrix V.U V.isEKPotential.smooth V.mA) ε *
    Real.exp (-V.U V.mA / ε)

/-- The continued rescaled nonquadratic Gibbs weight at the starting minimum.
For `t ≠ 0` its exponent is `-(U(mA+tξ)-U(mA)-t² ξᵀH_aξ/2)/t²`.
The integral Taylor remainder defines the exponent continuously at `t = 0`. -/
def minimumWeight {d : ℕ} (V : EKPotential d) (t : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-secondOrderRemainder V.U V.mA t ξ)

end EyringKramer.Time

end
