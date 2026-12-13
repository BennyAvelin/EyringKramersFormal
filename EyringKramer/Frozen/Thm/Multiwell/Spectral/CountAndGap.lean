/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DepthCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PathCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.FastBarrier

import EyringKramer.Provider.Multiwell.Spectral.CountAndGap
/-!
# Count and gap for the continuum min–max values

Let `nh` be the number of slow vertices and `J` the fast barrier. For every
`η > 0`, the value at `nh + 1` has two-sided exponential bounds with barrier rates
`J + η` and `J - η` throughout `0 < ε ≤ 1`. Its logarithm multiplied by `ε`
tends to `-J` as `ε → 0⁺`.

For each `0 < δ < L.H - h - J`, there is a window `0 < ε ≤ ε₀ ≤ 1` on which the first
`nh` min–max values are at most `exp (-(L.H - h - δ) / ε)` and the value at
`nh + 1` is strictly above that threshold.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

/-- Let `nh` be the number of slow vertices, `J` the fast barrier, and `λₖ(ε)` the
min–max value at positive index `k`. For every `η > 0` there is a single `C > 0`
such that `C⁻¹ * exp (-(J + η) / ε) ≤ λₙₕ₊₁(ε) ≤ C * exp (-(J - η) / ε)`
for all `0 < ε ≤ 1`. The limit of `ε * log (λₙₕ₊₁(ε))` as `ε → 0⁺` is `-J`.
For each `0 < δ < L.H - h - J` there is an `ε₀ ∈ (0, 1]` such that for every
`0 < ε ≤ ε₀`, all values with `1 ≤ k ≤ nh` are at most `exp (-(L.H - h - δ) / ε)`
and the value at `nh + 1` is strictly above it. -/
theorem countAndGap {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) (hh : h < L.H)
    (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (hpath : PathCondition G A D hD hne h)
    (ref : ∀ v : ↥G.V, {m : ↥A.minima // m.val ∈ v.val})
    (href : ∀ v m, U.U (ref v).val.val ≤
      U.U (m : {m : ↥A.minima // m.val ∈ v.val}).val.val) :
  let nh := (slowVertices G A D h).card
  let J := fastBarrier G A D hD hne h ref href
  (∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1,
    C⁻¹ * Real.exp (-(J + η) / ε) ≤ minmaxValue A D ε ⟨nh + 1, Nat.succ_pos _⟩ ∧
    minmaxValue A D ε ⟨nh + 1, Nat.succ_pos _⟩ ≤ C * Real.exp (-(J - η) / ε)) ∧
  Tendsto (fun ε : Ioc (0 : ℝ) 1 =>
    (ε : ℝ) * Real.log (minmaxValue A D ε ⟨nh + 1, Nat.succ_pos _⟩))
    (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (-J)) ∧
  (∀ δ ∈ Ioo (0 : ℝ) (L.H - h - J), ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
    ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      (∀ k : ℕ+, (k : ℕ) ≤ nh → minmaxValue A D ε k ≤
        Real.exp (-(L.H - h - δ) / ε)) ∧
      Real.exp (-(L.H - h - δ) / ε) <
        minmaxValue A D ε ⟨nh + 1, Nat.succ_pos _⟩) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by
    exact EyringKramer.Provider.Multiwell.Spectral.countAndGap
      G A D h hh hD hne hdepth hpath ref href
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer.Multiwell.Spectral

end
-- FROZEN_ANCHOR_SUFFIX_END
