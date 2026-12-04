/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
import EyringKramer.Coefficients.FirstCoefficient
import EyringKramer.Correctors.Algebra.FrameTransfer
import EyringKramer.Setting.SaddleTaylor

/-!
# The first capacity coefficient at the saddle

The saddle axis is an eigenvector of `saddleAbsHessian V` with eigenvalue `saddleLam V`.
Use this identity to express the first capacity coefficient through the saddle jets
and the first corrector.
-/

public noncomputable section

open Matrix MvPolynomial

namespace EyringKramer

/-- The absolute saddle Hessian acts on the saddle axis by the positive saddle rate. -/
theorem saddleAbsHessian_mulVec_saddleAxis {d : ℕ} (V : EKPotential d) :
    saddleAbsHessian V *ᵥ WithLp.ofLp (saddleAxis V) =
      saddleLam V • WithLp.ofLp (saddleAxis V) := by
  obtain ⟨hS, O, hO, _⟩ := saddle_precision_posDef V
  obtain ⟨_, _, hConj, hEig, _⟩ := sourceFrame_transfer V hS O 1 hO
  have hAxis := frameMatrix_sourceAxis V O 1 hO
  rw [one_smul] at hAxis
  calc
    _ = frameMatrix O *ᵥ (sourcePrecision V O *ᵥ WithLp.ofLp (sourceAxis V)) := by
      rw [hConj, mulVec_mulVec, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, (frameMatrix_orthogonal O).2.1, one_mul, ← mulVec_mulVec, hAxis]
    _ = _ := by
      rw [hEig, mulVec_smul, hAxis]

/-- The first capacity coefficient for the canonical saddle data is the Gaussian mean of
`P₃² / 2 - P₄` minus the energy saved by the first corrector. -/
theorem saddleCapCoeff_one {d : ℕ} (V : EKPotential d) :
    ∃ hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
        capCoeff (saddleCorrectorData V hS) p hp 1 =
          gaussMean (saddleAbsHessian V) hS.2.2
              (C (1 / 2) * jet V.U V.isEKPotential.smooth V.z 3 ^ 2 -
                jet V.U V.isEKPotential.smooth V.z 4) -
            gaussMean (saddleAbsHessian V) hS.2.2
              ((∑ i, C (saddleAxis V i) * pderiv i (jet V.U V.isEKPotential.smooth V.z 3)) *
                -p 1) := by
  let hS := (saddle_precision_posDef V).1
  exact ⟨hS, capCoeff_one_eq_of_precision_axis (saddleCorrectorData V hS)
    (saddleAbsHessian_mulVec_saddleAxis V)⟩

end EyringKramer

end
