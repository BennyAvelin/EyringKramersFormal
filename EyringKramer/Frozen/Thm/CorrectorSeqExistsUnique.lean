/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Frozen.Defs.IsCorrectorSeq

import EyringKramer.Provider.CorrectorSeqExistsUnique
/-!
# `EyringKramer.correctorSeq_existsUnique`

Existence, uniqueness at positive indices, and parity of the polynomial correctors associated
with a potential.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The precision `D²U(z) + 2λeeᵀ` is positive definite, the recursion `IsCorrectorSeq` defines
the polynomials `p_k` (`k ≥ 1`) uniquely, and `p_k` has parity `(-1)^{k+1}`. -/
theorem correctorSeq_existsUnique {d : ℕ} (V : EKPotential d) :
    ∃ hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef),
      (∃ p, IsCorrectorSeq (saddleCorrectorData V hS) p ∧
        ∀ q, IsCorrectorSeq (saddleCorrectorData V hS) q → ∀ k, 1 ≤ k → q k = p k) ∧
      ∀ p, IsCorrectorSeq (saddleCorrectorData V hS) p →
        ∀ k, 1 ≤ k → ∀ ξ : Fin d → ℝ, eval (-ξ) (p k) = (-1) ^ (k + 1) * eval ξ (p k) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.correctorSeq_existsUnique V
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
