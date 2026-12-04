/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib

/-!
# `EyringKramer.IsPiecewiseC1`

Piecewise `C¹` paths on the unit interval, specified by a finite strictly increasing partition.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- `γ` is piecewise `C¹` on `[0,1]`: there is a partition `0 = t₀ < ⋯ < tₙ = 1` such that `γ`
is `C¹` on every closed piece `[tᵢ, tᵢ₊₁]`. -/
def IsPiecewiseC1 {d : ℕ} (γ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ n : ℕ, ∃ t : Fin (n + 1) → ℝ, t 0 = 0 ∧ t (Fin.last n) = 1 ∧ StrictMono t ∧
    ∀ i : Fin n, ContDiffOn ℝ 1 γ (Icc (t i.castSucc) (t i.succ))

end EyringKramer

end
