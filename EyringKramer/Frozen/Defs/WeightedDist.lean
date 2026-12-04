/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.Terminals
public import EyringKramer.Frozen.Defs.IsPiecewiseC1

/-!
# `EyringKramer.weightedDist`

The infimum of exponentially weighted lengths of piecewise `C¹` paths joining a terminal pair.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The weighted distance `d_ε(A,B) = inf_γ ∫₀¹ e^{U(γ(t))/ε} |γ'(t)| dt` over piecewise `C¹`
paths `γ` with `γ 0 ∈ A` and `γ 1 ∈ B`. -/
def weightedDist {d : ℕ} {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → EuclideanSpace ℝ (Fin d)) (_ : IsPiecewiseC1 γ ∧ γ 0 ∈ Tm.A ∧ γ 1 ∈ Tm.B),
    ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (V.U (γ t) / ε)) * ‖deriv γ t‖ₑ

end EyringKramer

end
