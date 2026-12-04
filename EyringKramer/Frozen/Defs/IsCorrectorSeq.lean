/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.OuOperator
public import EyringKramer.Frozen.Defs.CorrectorData

/-!
# `EyringKramer.IsCorrectorSeq`

The recursive polynomial equations defining a corrector sequence for `CorrectorData`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The polynomial corrector recursion for data `D`: each `p k` with `k ≥ 1` satisfies an
equation for `ouOperator D.lam D.S`, with forcing determined by derivatives of `D.P (k + 2)` and
by `D.P (j + 2)` and `p (k - j)` for `1 ≤ j < k`. The value `p 0` is not constrained. -/
def IsCorrectorSeq {d : ℕ} (D : CorrectorData d) (p : ℕ → MvPolynomial (Fin d) ℝ) : Prop :=
  ∀ k, 1 ≤ k →
    ouOperator D.lam D.S (p k) =
      -(∑ i, C (D.e i) * pderiv i (D.P (k + 2))) -
        ∑ j ∈ Finset.Ico 1 k,
          (∑ i, pderiv i (D.P (j + 2)) * pderiv i (p (k - j)) -
            C D.lam * (∑ i, C (D.e i) * X i) * (∑ i, C (D.e i) * pderiv i (D.P (j + 2))) *
              p (k - j))

end EyringKramer

end
