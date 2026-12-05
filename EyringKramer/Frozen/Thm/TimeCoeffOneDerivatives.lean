/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import EyringKramer.Frozen.Defs.TimeCoeff
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.LaplaceTerm
public import EyringKramer.Frozen.Defs.SaddleCorrectorData

import EyringKramer.Provider.TimeCoeffOneDerivatives
/-!
# `EyringKramer.timeCoeff_one_eq_laplaceTerm`

The first mean-time coefficient in derivatives of the potential.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- `c_1` in derivatives of the potential: with `v`, `ν`, `M`, `s₀` as in
`capCoeff_one_eq_laplaceTerm`, for every corrector sequence the first mean-time coefficient is
`c_1 = G(m_a; H_a⁻¹) - G(z; S⁻¹) + s₀²/λ + ∑_i 2M_{ii}²/(ν_i²(λ + 2ν_i))
  + ∑_{i<j} 4M_{ij}²/(ν_iν_j(λ + ν_i + ν_j))`. -/
theorem timeCoeff_one_eq_laplaceTerm {d : ℕ} (V : EKPotential d) :
    ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
      (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef),
      (∃ (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
          ∀ i, saddleAbsHessian V *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) ∧
      ∀ (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
        (∀ i, saddleAbsHessian V *ᵥ WithLp.ofLp (v i) = ν i • WithLp.ofLp (v i)) →
        ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
          let M : Fin d → Fin d → ℝ := fun i j =>
            (1 / 2) * iteratedFDeriv ℝ 3 V.U V.z ![saddleAxis V, v i, v j]
          let s₀ : ℝ := ∑ i, M i i / ν i
          timeCoeff
              (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
                (jet V.U V.isEKPotential.smooth V.mA))
              (capCoeff (saddleCorrectorData V hS) p hp) 1 =
            laplaceTerm V.U V.isEKPotential.smooth V.mA
                (hessianMatrix V.U V.isEKPotential.smooth V.mA)⁻¹ -
              laplaceTerm V.U V.isEKPotential.smooth V.z (saddleAbsHessian V)⁻¹ +
              (s₀ ^ 2 / saddleLam V +
                ∑ i, 2 * M i i ^ 2 / (ν i ^ 2 * (saddleLam V + 2 * ν i)) +
                ∑ i, ∑ j, if i < j then
                  4 * M i j ^ 2 / (ν i * ν j * (saddleLam V + ν i + ν j)) else 0) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.timeCoeff_one_eq_laplaceTerm V
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
