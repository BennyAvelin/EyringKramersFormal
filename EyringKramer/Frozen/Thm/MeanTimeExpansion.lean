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
public import EyringKramer.Frozen.Defs.WellMass
public import EyringKramer.Frozen.Defs.EkTime
public import EyringKramer.Frozen.Defs.IsMeanHittingTime
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.TimeCoeff

import EyringKramer.Provider.MeanTimeExpansion
/-!
# `EyringKramer.meanTime_expansion`

Uniform mean hitting time estimates on compact subsets of the first well: a capacity identity
with exponentially small error, a geometric approximation, and finite-order Eyring–Kramers
expansions.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- For analytic mean hitting times `T ε`, a compact `K ⊆ wellA V`, and any mass ball `Ba`,
uniformly for `x ∈ K` as `ε → 0⁺`:
`T ε x * (capacity Tm ε).toReal / wellMass Ba ε = 1 + O(exp (-c / ε))` for some `c > 0`.
Replacing capacity by `ε exp (U(z)/ε) minCut / weightedDist` gives relative error `O(ε)`. The
ratio `T ε x / ekTime V ε` has an expansion to every finite order with coefficients `timeCoeff`
formed from the mass and capacity coefficients, and remainder `O(ε^(M+1))` through order `M`.
The saddle precision and minimum Hessian are positive definite. -/
theorem meanTime_expansion {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKA : K ⊆ wellA V)
    (Ba : MassBall V) {T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hT : ∀ ε, IsMeanHittingTime Tm ε (T ε)) :
    (∃ C c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ x ∈ K,
      |T ε x * (capacity Tm ε).toReal / wellMass Ba ε - 1| ≤ C * Real.exp (-c / ε)) ∧
    (∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ x ∈ K,
      |T ε x / (wellMass Ba ε /
            (ε * Real.exp (V.U V.z / ε) * (minCut Tm ε).toReal / (weightedDist Tm ε).toReal)) -
          1| ≤ C * ε) ∧
    ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
      (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p) (M : ℕ),
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          ∀ x ∈ K, |T ε x / ekTime V ε -
              ∑ n ∈ Finset.range (M + 1),
                timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
                    (jet V.U V.isEKPotential.smooth V.mA))
                  (capCoeff (saddleCorrectorData V hS) p hp) n * (ε : ℝ) ^ n| ≤
            C * (ε : ℝ) ^ (M + 1) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.meanTime_expansion V Tm hK hKA Ba hT
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
