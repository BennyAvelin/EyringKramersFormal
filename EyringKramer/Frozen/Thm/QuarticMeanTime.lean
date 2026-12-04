/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib
public import EyringKramer.Frozen.Defs.IsMeanHittingTime
public import EyringKramer.Frozen.Defs.QuarticPotential

import EyringKramer.Provider.QuarticMeanTime
/-!
# `EyringKramer.quartic_meanTime`

The quartic double well satisfies the potential conditions and has an explicit mean hitting time
expansion through second order.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- **The quartic double well.** `U(s,y) = (s² - 1)²/4 + y²/2` satisfies `IsEKPotential` with
minima `(∓1, 0)` and saddle `0`, and for small terminal neighborhoods its analytic mean time is
`E_{(-1,0)} τ_B = √2 π e^{1/(4ε)} [1 + 3ε/2 + 57ε²/8 + O(ε³)]`. -/
theorem quartic_meanTime :
    ∃ V : EKPotential 2, V.U = quarticPotential ∧ V.mA = !₂[-1, 0] ∧ V.mB = !₂[1, 0] ∧
      V.z = 0 ∧
      ∃ r₀ > 0, ∀ Tm : Terminals V, Tm.A ⊆ Metric.ball V.mA r₀ → Tm.B ⊆ Metric.ball V.mB r₀ →
        ∀ T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) → ℝ,
          (∀ ε, IsMeanHittingTime Tm ε (T ε)) →
          ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            |T ε V.mA / (Real.sqrt 2 * Real.pi * Real.exp (1 / (4 * ε))) -
                (1 + 3 / 2 * ε + 57 / 8 * (ε : ℝ) ^ 2)| ≤ C * (ε : ℝ) ^ 3 :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.quartic_meanTime
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer

end
-- FROZEN_ANCHOR_SUFFIX_END
