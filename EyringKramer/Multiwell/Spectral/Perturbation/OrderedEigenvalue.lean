/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Matrix.Spectrum

/-! # Increasing eigenvalues of real symmetric matrices

Reverse Mathlib's decreasing enumeration to read the eigenvalues of a symmetric matrix
in increasing order with multiplicity.
-/

@[expose] public noncomputable section

namespace EyringKramer.Multiwell.Spectral.Perturbation

/-- The `k`th smallest eigenvalue, with multiplicity (zero-based Lean index). -/
def orderedEigenvalue {I : Type*} [Fintype I] [DecidableEq I]
    (X : Matrix I I ℝ) (hX : X.IsSymm) (k : Fin (Fintype.card I)) : ℝ :=
  (Matrix.isHermitian_iff_isSymm.mpr hX).eigenvalues₀ k.rev

end EyringKramer.Multiwell.Spectral.Perturbation

end
