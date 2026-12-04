/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Capacity
public import EyringKramer.Frozen.Defs.SaddleK
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Frozen.Defs.CapCoeff
import EyringKramer.Capacity.Rate
import EyringKramer.Correctors.Analysis.CapacitySeries

/-!
# The all-orders capacity expansion

Combine the leading relative error bound with the all-orders expansion of capacity
normalized by the saddle prefactor `saddleK`.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace EyringKramer.Provider

/-- For any terminal pair, capacity divided by `saddleK V ε` differs from one by `O(ε)`.
For every saddle corrector sequence, its constant coefficient is one and truncating its
expansion in `capCoeff` at order `M` leaves an error of order `ε^(M+1)`. -/
theorem capacity_expansion {d : ℕ} (V : EKPotential d) (Tm : Terminals V) :
    (∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |(capacity Tm ε).toReal / saddleK V ε - 1| ≤ C * ε) ∧
    ∃ hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
        capCoeff (saddleCorrectorData V hS) p hp 0 = 1 ∧
        ∀ M : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧
          ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |(capacity Tm ε).toReal / saddleK V ε -
              ∑ n ∈ Finset.range (M + 1),
                capCoeff (saddleCorrectorData V hS) p hp n * (ε : ℝ) ^ n| ≤
            C * (ε : ℝ) ^ (M + 1) :=
  ⟨capacity_relative_error Tm, CorrectorAnalysis.capacity_all_orders V Tm⟩

end EyringKramer.Provider

end
