/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.SaddleLam

/-!
# `EyringKramer.ekTime`

The leading Eyring–Kramers transition time, expressed using the saddle eigenvalue, Hessian
determinants, and barrier height.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The leading Eyring–Kramers time
`T_EK(ε) = (2π/λ) √(|det H_z| / det H_a) e^{(H - U(m_a))/ε}`. -/
def ekTime {d : ℕ} (V : EKPotential d) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  2 * Real.pi / saddleLam V *
    Real.sqrt (|(hessianMatrix V.U V.isEKPotential.smooth V.z).det| /
      (hessianMatrix V.U V.isEKPotential.smooth V.mA).det) *
    Real.exp ((V.U V.z - V.U V.mA) / ε)

end EyringKramer

end
