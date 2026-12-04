/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Matrix.PosDef

/-!
# Orthonormal eigenbases of positive definite matrices

The real spectral theorem gives an orthonormal eigenbasis with positive eigenvalues
for a positive definite matrix. In this basis the linear drift of the associated
Ornstein–Uhlenbeck operator is diagonal.
-/

public section

open Matrix

namespace EyringKramer

-- The public signature includes a decidable-equality instance.
set_option linter.unusedDecidableInType false in
/-- A real positive definite matrix has an orthonormal eigenbasis with positive eigenvalues. -/
theorem exists_orthonormal_eigenbasis_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosDef) :
    ∃ (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (ν : n → ℝ),
      (∀ i, S *ᵥ WithLp.ofLp (b i) = ν i • WithLp.ofLp (b i)) ∧ ∀ i, 0 < ν i := by
  exact ⟨hS.isHermitian.eigenvectorBasis, hS.isHermitian.eigenvalues,
    hS.isHermitian.mulVec_eigenvectorBasis, hS.eigenvalues_pos⟩

end EyringKramer
