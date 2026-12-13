/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilPolynomial

/-!
# The ordered roots of the finite pencil
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

/-- The roots of the pencil determinant in nondecreasing order, counted with multiplicity. -/
def pencilEigenvalue {I : Type*} [Fintype I] (C : Matrix I I ℝ) (m : I → ℝ)
    (_hC : C.IsSymm) (_hm : ∀ i, 0 < m i)
    (hroots : (pencilPolynomial C m).roots.card = Fintype.card I)
    (k : Fin (Fintype.card I)) : ℝ :=
  let roots := (pencilPolynomial C m).roots
  (roots.sort (· ≤ ·)).get ⟨k.val, by
    simpa only [Multiset.length_sort, roots, hroots] using k.isLt⟩

end EyringKramer.Multiwell.Spectral

end
