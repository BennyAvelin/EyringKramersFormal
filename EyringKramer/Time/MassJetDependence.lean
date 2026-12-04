/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.EKPotential
public import EyringKramer.Frozen.Defs.Jet
import EyringKramer.Setting.JetHessian
import EyringKramer.Time.Precisions

/-!
# Finite-jet dependence of the minimum mass coefficient

Equality of the minimum jets through order `2 * n + 2` gives equality of the order `n`
Gaussian mass coefficients.
-/

public section

namespace EyringKramer.Time

/-- The order `n` mass coefficient is determined by the minimum jet through order `2 * n + 2`. -/
theorem massCoeff_eq_of_minimum_jet_eq {d : ℕ} (n : ℕ) (V V' : EKPotential d)
    (hjetA : ∀ j ≤ 2 * n + 2,
      jet V.U V.isEKPotential.smooth V.mA j = jet V'.U V'.isEKPotential.smooth V'.mA j) :
    ∃ (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef)
      (hHa' : (hessianMatrix V'.U V'.isEKPotential.smooth V'.mA).PosDef),
      massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
          (jet V.U V.isEKPotential.smooth V.mA) n =
        massCoeff (hessianMatrix V'.U V'.isEKPotential.smooth V'.mA) hHa'
          (jet V'.U V'.isEKPotential.smooth V'.mA) n := by
  refine ⟨(minimum_and_saddle_precisions V).2, (minimum_and_saddle_precisions V').2, ?_⟩
  have hH := (jet_two_determines_hessian V V').1 V.mA V'.mA (hjetA 2 (by omega))
  have hweight : weightPoly (jet V.U V.isEKPotential.smooth V.mA) (2 * n) =
      weightPoly (jet V'.U V'.isEKPotential.smooth V'.mA) (2 * n) := by
    unfold weightPoly
    congr 3
    apply Finset.sum_congr rfl
    intro l hl
    rw [hjetA (l + 2) (Nat.add_le_add_right (Finset.mem_Icc.mp hl).2 2)]
  simp only [massCoeff, gaussMean, hH, hweight]

end EyringKramer.Time

end
