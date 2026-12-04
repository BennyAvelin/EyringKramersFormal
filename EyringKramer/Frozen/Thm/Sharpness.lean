/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import EyringKramer.Frozen.Defs.Capacity
public import EyringKramer.Frozen.Defs.WeightedDist
public import EyringKramer.Frozen.Defs.MinCut
public import EyringKramer.Frozen.Defs.IsMeanHittingTime
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Frozen.Defs.CapCoeff

import EyringKramer.Provider.Sharpness
/-!
# `EyringKramer.sharpness`

A two-dimensional example with quadratic minima, nonzero linear corrections to the geometric
capacity and leading mean time, and explicit second-order coefficients.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- There exist a potential on `ℝ²` satisfying `IsEKPotential` and constants `a, b, α, c > 0`,
with both minima at height zero, exactly quadratic minima with Hessians `diag(α, b)`, and saddle
Hessian `diag(-a, b)`. For all sufficiently small terminals, capacity divided by
`ε exp (U(z)/ε) minCut / weightedDist` is `1 - (c/(ab)) ε + O(ε²)`. The analytic mean time at
`mA`, divided by `2π exp (U(z)/ε) / √(aα)`, is
`1 + (c/(ab)) ε + c²(5a - 3b)/(2a²b²(a+b)) ε² + O(ε³)`. Every saddle corrector sequence
satisfies `p_1 = 0`, `p_2 = -(c/(a+b)) σ (η² + a⁻¹)` and `b_2 = c²(5b - 3a)/(2a²b²(a+b))`, where
`σ = e · ξ`, `η = ξ₁` and `b_2 = capCoeff (saddleCorrectorData V hS) p hp 2`. -/
theorem sharpness :
    ∃ (V : EKPotential 2) (a b α c : ℝ),
      0 < a ∧ 0 < b ∧ 0 < α ∧ 0 < c ∧ V.U V.mA = 0 ∧ V.U V.mB = 0 ∧
      hessianMatrix V.U V.isEKPotential.smooth V.mA = diagonal ![α, b] ∧
      hessianMatrix V.U V.isEKPotential.smooth V.mB = diagonal ![α, b] ∧
      hessianMatrix V.U V.isEKPotential.smooth V.z = diagonal ![-a, b] ∧
      (∃ ρ > 0, (∀ x ∈ Metric.ball V.mA ρ,
          V.U x = (α * (x 0 - V.mA 0) ^ 2 + b * (x 1 - V.mA 1) ^ 2) / 2) ∧
        ∀ x ∈ Metric.ball V.mB ρ,
          V.U x = (α * (x 0 - V.mB 0) ^ 2 + b * (x 1 - V.mB 1) ^ 2) / 2) ∧
      (∃ r₀ > 0, ∀ Tm : Terminals V, Tm.A ⊆ Metric.ball V.mA r₀ → Tm.B ⊆ Metric.ball V.mB r₀ →
        (∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |(capacity Tm ε).toReal /
              (ε * Real.exp (V.U V.z / ε) * (minCut Tm ε).toReal / (weightedDist Tm ε).toReal) -
            (1 - c / (a * b) * ε)| ≤ C * (ε : ℝ) ^ 2) ∧
        ∀ T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) → ℝ,
          (∀ ε, IsMeanHittingTime Tm ε (T ε)) →
          (∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            |T ε V.mA / (2 * Real.pi / Real.sqrt (a * α) * Real.exp (V.U V.z / ε)) -
                (1 + c / (a * b) * ε)| ≤ C * (ε : ℝ) ^ 2) ∧
          ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            |T ε V.mA / (2 * Real.pi / Real.sqrt (a * α) * Real.exp (V.U V.z / ε)) -
                (1 + c / (a * b) * ε +
                  c ^ 2 * (5 * a - 3 * b) / (2 * a ^ 2 * b ^ 2 * (a + b)) * (ε : ℝ) ^ 2)| ≤
              C * (ε : ℝ) ^ 3) ∧
      ∃ hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef),
        ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
          p 1 = 0 ∧
          p 2 = -(C (c / (a + b)) * (∑ i, C (saddleAxis V i) * X i) * (X 1 ^ 2 + C (1 / a))) ∧
          capCoeff (saddleCorrectorData V hS) p hp 2 =
            c ^ 2 * (5 * b - 3 * a) / (2 * a ^ 2 * b ^ 2 * (a + b)) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.sharpness
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
