/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.SaddleLeading
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls
public import EyringKramer.Frozen.Defs.CapCoeff

import EyringKramer.Provider.Multiwell.SaddleConductanceExpansion
/-!
# `EyringKramer.Multiwell.saddleConductance_expansion`

The fixed-box local Dirichlet conductance has the saddle jet expansion to every order.
-/
set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The fixed-box local Dirichlet conductance has the saddle jet expansion to every order. -/
theorem saddleConductance_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (A : MinimumBalls L)
    (hA : ∀ m : ↥A.minima, Disjoint (closure N.domain) (Metric.closedBall m.val (A.radius m))) :
    ∃ (F : SaddleFrame z) (κ : Ioc (0 : ℝ) 1 → ℝ),
      (∀ ε, IsSaddleConductance N ε (κ ε)) ∧
      ∀ p (hp : IsCorrectorSeq F.data p) (K : ℕ),
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |κ ε / ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)) -
            saddleLeading z *
              ∑ n ∈ Finset.range (K + 1), capCoeff F.data p hp n * (ε : ℝ) ^ n| ≤
                C * (ε : ℝ) ^ (K + 1) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.saddleConductance_expansion N A hA
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer.Multiwell

end
-- FROZEN_ANCHOR_SUFFIX_END
