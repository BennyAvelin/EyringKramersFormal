/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilEigenvalue
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DepthCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PathCondition
public import EyringKramer.Frozen.Defs.Multiwell.ClusterMass
public import EyringKramer.Frozen.Defs.Multiwell.SaddleNeighborhoods
public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance

import EyringKramer.Provider.Multiwell.Spectral.NetworkComparison
/-!
# Network comparison for the slow min–max values

Saddle neighborhoods exist. Each family admits saddle conductances whose grounded pencil
approximates the slow continuum min–max values with exponentially small relative error.
The pencil scale bounds and the relative error bound hold on a common small-noise window
with constants independent of the slow index.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

/-- Saddle neighborhoods exist. For each family `N` and every `0 < ε ≤ 1`, each edge `e`
has a saddle conductance for its box `N.box e.val`. The cluster masses are positive on
the free vertex set `I`, the grounded Laplacian is symmetric, and the pencil on `I` has
`Fintype.card I` roots counted with multiplicity. For that family, some `c, C > 0` and
`ε₀ ∈ (0, 1]` work for every slow index and every `0 < ε ≤ ε₀`. The relative error
`|λ / ν - 1|` of the continuum min–max value `λ` against its grounded pencil value `ν`
is at most `C * exp (-c / ε)`, and `ν` is bounded below and above by
`C⁻¹ * exp (-(L.H - h) / ε)` and `C * exp (-(L.H - h) / ε)`, respectively. -/
theorem networkComparison {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (A : MinimumBalls L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (h : ℝ) (hh : h < L.H)
    (hD : D ⊆ G.V) (hne : D.Nonempty)
    (hdepth : DepthCondition G A D h) (hpath : PathCondition G A D hD hne h) :
  let I := {v : ↥G.V // v.val ∉ D}
  let Vh := slowVertices G A D h
  Nonempty (SaddleNeighborhoods A h) ∧ ∀ N : SaddleNeighborhoods A h,
    ∃ (κ : Ioc (0 : ℝ) 1 → ↥G.E → ℝ)
        (hm : ∀ ε : Ioc (0 : ℝ) 1, ∀ v : I,
          0 < clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
        (hsym : ∀ ε, (groundedLaplacian G D (κ ε)).IsSymm)
        (hroots : ∀ ε, (pencilPolynomial (groundedLaplacian G D (κ ε))
          (fun v : I => clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)).roots.card =
            Fintype.card I),
      (∀ ε e, IsSaddleConductance (N.box e.val) ε (κ ε e)) ∧
      ∃ c C ε₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧ ε₀ ≤ 1 ∧
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ k : Fin Vh.card,
          let netValue := pencilEigenvalue (groundedLaplacian G D (κ ε))
            (fun v : I => clusterMass A (G.vertex_cluster v.val.val v.val.property) ε)
            (hsym ε) (hm ε) (hroots ε) ⟨k.val, lt_of_lt_of_le k.isLt
              (by simpa only [Finset.card_univ] using
                (Finset.card_le_card (Finset.subset_univ Vh)))⟩
          |minmaxValue A D ε ⟨k.val + 1, Nat.succ_pos _⟩ / netValue - 1| ≤
            C * Real.exp (-c / ε) ∧
          C⁻¹ * Real.exp (-(L.H - h) / ε) ≤ netValue ∧
          netValue ≤ C * Real.exp (-(L.H - h) / ε) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.Spectral.networkComparison G A D h hh hD hne hdepth hpath
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer.Multiwell.Spectral

end
-- FROZEN_ANCHOR_SUFFIX_END
