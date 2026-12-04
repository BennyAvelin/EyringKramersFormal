/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Frozen.Defs.IsCorrectorSeq
import EyringKramer.Correctors.Algebra.SaddleCorrectorSeq

/-!
# Existence and uniqueness of the saddle correctors

The canonical saddle data admit polynomial correctors with uniqueness and prescribed
parity at positive indices.
-/

public section

open MvPolynomial

namespace EyringKramer.Provider

/-- For the canonical saddle data, a corrector sequence exists and any two such sequences
agree at all positive indices. For `j ≥ 1`, the corrector of index `j` has parity
`(-1) ^ (j + 1)` under negation. -/
theorem correctorSeq_existsUnique {d : ℕ} (V : EKPotential d) :
    ∃ hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef),
      (∃ p, IsCorrectorSeq (saddleCorrectorData V hS) p ∧
        ∀ q, IsCorrectorSeq (saddleCorrectorData V hS) q → ∀ k, 1 ≤ k → q k = p k) ∧
      ∀ p, IsCorrectorSeq (saddleCorrectorData V hS) p →
        ∀ k, 1 ≤ k → ∀ ξ : Fin d → ℝ, eval (-ξ) (p k) = (-1) ^ (k + 1) * eval ξ (p k) :=
  saddleCorrectorSeq_existsUnique V

end EyringKramer.Provider
