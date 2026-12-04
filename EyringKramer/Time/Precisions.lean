/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Setting.HessianTests
public import EyringKramer.Setting.SaddleTaylor

/-!
# Precision witnesses for the minimum and saddle expansions

The Hessian at the starting minimum and the absolute saddle Hessian are positive definite;
the saddle rate is positive and the saddle axis has unit norm.
-/

public section

namespace EyringKramer.Time

/-- The minimum and saddle Gaussian precisions are positive definite. -/
theorem minimum_and_saddle_precisions {d : ℕ} (V : EKPotential d) :
    (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef) ∧
      (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef :=
  ⟨(saddle_precision_posDef V).1, (minima_hessian_posDef V).1⟩

end EyringKramer.Time
