/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.IsCorrectorSeq
public import EyringKramer.Frozen.Defs.WeightPoly
public import EyringKramer.Frozen.Defs.CorrectorField
public import EyringKramer.Frozen.Defs.GaussMean

/-!
# `EyringKramer.capCoeff`

The capacity coefficients are Gaussian averages of weighted products of polynomial corrector
fields.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The capacity coefficient `b_n = E_{γ_z} ∑_{m+k+ℓ=2n, 0 ≤ k,ℓ ≤ n} w_m r_k · r_ℓ`, for the
corrector sequence `p` of the data `D`. -/
def capCoeff {d : ℕ} (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ)
    (_hp : IsCorrectorSeq D p) (n : ℕ) : ℝ :=
  gaussMean D.S D.posDef
    (∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
      weightPoly D.P (2 * n - k - l) *
        ∑ i, correctorField D p k i * correctorField D p l i)

end EyringKramer

end
