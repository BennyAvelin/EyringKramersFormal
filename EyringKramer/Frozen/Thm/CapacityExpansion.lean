/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import EyringKramer.Frozen.Defs.Capacity
public import EyringKramer.Frozen.Defs.SaddleK
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Frozen.Defs.CapCoeff

import EyringKramer.Provider.CapacityExpansion
/-!
# `EyringKramer.capacity_expansion`

A relative linear error bound and capacity expansions to every finite order, normalized by the
leading saddle prefactor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The normalized capacity `(capacity Tm ε).toReal / saddleK V ε` is `1 + O(ε)` as `ε → 0⁺`.
For any saddle corrector sequence, its expansion through order `M` has coefficients `capCoeff`,
constant coefficient `1`, and remainder `O(ε^(M+1))`. The canonical saddle eigenvalue is
positive, its direction has unit norm, and its reflected Hessian is positive definite. -/
theorem capacity_expansion {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    (∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |(capacity Tm ε).toReal / saddleK V ε - 1| ≤ C * ε) ∧
    ∃ hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
        capCoeff (saddleCorrectorData V hS) p hp 0 = 1 ∧
        ∀ M : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |(capacity Tm ε).toReal / saddleK V ε -
              ∑ n ∈ Finset.range (M + 1),
                capCoeff (saddleCorrectorData V hS) p hp n * (ε : ℝ) ^ n| ≤
            C * (ε : ℝ) ^ (M + 1) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.capacity_expansion V Tm
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
