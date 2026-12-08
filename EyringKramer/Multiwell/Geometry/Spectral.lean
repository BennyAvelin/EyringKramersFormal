/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Symmetric

import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # The real spectral theorem -/

public section

open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Geometry

/-- A symmetric operator has an orthonormal eigenbasis. Its eigenvalues are positive if
its quadratic form is positive on nonzero vectors. -/
theorem exists_orthonormal_eigenbasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (T : E →ₗ[ℝ] E)
    (hT : T.IsSymmetric) :
    ∃ b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E,
      ∃ ν : Fin (Module.finrank ℝ E) → ℝ,
        (∀ i, T (b i) = ν i • b i) ∧
          ((∀ x : E, x ≠ 0 → 0 < ⟪x, T x⟫) → ∀ i, 0 < ν i) := by
  refine ⟨hT.eigenvectorBasis rfl, hT.eigenvalues rfl, hT.apply_eigenvectorBasis rfl, ?_⟩
  intro hpos i
  exact eigenvalue_pos_of_pos (hT.hasEigenvalue_eigenvalues rfl i) hpos

end EyringKramer.Multiwell.Geometry
