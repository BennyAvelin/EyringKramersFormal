/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.SaddleAbsHessian
public import EyringKramer.Frozen.Defs.Jet
public import EyringKramer.Frozen.Defs.CorrectorData

/-!
# `EyringKramer.saddleCorrectorData`

The polynomial corrector data obtained from the canonical saddle direction, reflected Hessian,
and Taylor jets of a potential.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The corrector data of the saddle: `λ`, `e`, the precision `D²U(z) + 2λ e eᵀ` and the jets
`P_j` of `U` at `z`. The proof argument supplies `λ > 0`, `‖e‖ = 1` and positive definiteness of
the precision matrix. -/
def saddleCorrectorData {d : ℕ} (V : EKPotential d)
    (h : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef) : CorrectorData d where
  lam := saddleLam V
  e := saddleAxis V
  S := saddleAbsHessian V
  P := jet V.U V.isEKPotential.smooth V.z
  lam_pos := h.1
  norm_e := h.2.1
  posDef := h.2.2

end EyringKramer

end
