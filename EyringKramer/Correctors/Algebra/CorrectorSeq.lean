/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Algebra.Recursion
public import EyringKramer.Correctors.Algebra.OuInverse

/-!
# Existence and uniqueness of the saddle corrector sequence

The inverse of the shifted polynomial Ornstein–Uhlenbeck operator gives a solution of
the saddle corrector recursion `IsCorrectorSeq`, unique at every positive index.
-/

public section

open MvPolynomial

namespace EyringKramer

/-- For every `EKPotential`, the canonical saddle data admit a solution of `IsCorrectorSeq`.
Any two solutions agree at every index `k ≥ 1`. -/
theorem existsUnique_correctorSeq {d : ℕ} (V : EKPotential d) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∃ p, IsCorrectorSeq (saddleCorrectorData V hS) p ∧
        ∀ q, IsCorrectorSeq (saddleCorrectorData V hS) q → ∀ k, 1 ≤ k → q k = p k := by
  classical
  obtain ⟨hS, _, hN⟩ := ouOperator_triangular_bijOn V
  let D := saddleCorrectorData V hS
  obtain ⟨p, hp, _⟩ := (ouOperator_triangular_existsUnique_correctorSeq D).2.2
  refine ⟨hS, p, hp, ?_⟩
  intro q hq
  exact hp.eq_of_ouLinear_injective hq (ouLinear_injective_of_bijOn D.lam D.S hN)

end EyringKramer
