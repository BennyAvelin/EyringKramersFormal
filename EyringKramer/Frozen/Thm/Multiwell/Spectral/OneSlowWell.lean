/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PathCondition
public import EyringKramer.Frozen.Defs.Multiwell.AbsorbingSet
public import EyringKramer.Frozen.Defs.Multiwell.IsNetworkMeanHittingTime

import EyringKramer.Provider.Multiwell.Spectral.OneSlowWell
/-!
# Mean hitting time for a single slow well

The product of the principal min–max value and the mean hitting time approaches one with
exponentially small error, uniformly on each compact subset of the unique slow cluster.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

/-- The absorbing set is a minimum-ball target, and there is a family `T` giving, for
every `0 < ε ≤ 1`, the least nonnegative classical solution of the exterior Poisson
problem with zero data on that target. For each compact subset `K` of the unique slow
cluster, there are `C, c > 0` and `ε₀ ∈ (0, 1]` such that
`|λ₁(ε) * T ε x - 1| ≤ C * exp (-c / ε)` for every `x ∈ K` and `0 < ε ≤ ε₀`. -/
theorem oneSlowWell {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (hpath : PathCondition G A P.D P.targets_subset P.targets_nonempty P.h)
    (hsingle : slowVertices G A P.D P.h = {P.u}) :
  let B := absorbingSet P
  ∃ (hB : IsMinimumBallTarget U B)
      (T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ),
    (∀ ε, IsNetworkMeanHittingTime U hB ε (T ε)) ∧
    ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → K ⊆ P.u.val.val →
      ∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ x ∈ K,
          |minmaxValue A P.D ε 1 * T ε x - 1| ≤ C * Real.exp (-c / ε) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.Spectral.oneSlowWell P hpath hsingle
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer.Multiwell.Spectral

end
-- FROZEN_ANCHOR_SUFFIX_END
