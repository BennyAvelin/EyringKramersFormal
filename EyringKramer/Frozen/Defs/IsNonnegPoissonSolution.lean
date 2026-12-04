/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.Terminals

/-!
# `EyringKramer.IsNonnegPoissonSolution`

Nonnegative classical solutions of the exterior Poisson equation for the diffusion generator
`ε Δ - ∇U · ∇`, with zero terminal data.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- `T` is a nonnegative classical solution of `-L_ε T = 1` outside `B` with zero data on `B`:
`T` is continuous on `ℝ^d`, vanishes on `B`, is `C²` on the open set `ℝ^d \ B`, satisfies
`ε ΔT - ∇U · ∇T = -1` there, and `T ≥ 0`. -/
def IsNonnegPoissonSolution {d : ℕ} {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1)
    (T : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Continuous T ∧ (∀ x ∈ Tm.B, T x = 0) ∧ ContDiffOn ℝ 2 T Tm.Bᶜ ∧
    (∀ x ∈ Tm.Bᶜ, (ε : ℝ) * Δ T x - ⟪gradient V.U x, gradient T x⟫ = -1) ∧ ∀ x, 0 ≤ T x

end EyringKramer

end
