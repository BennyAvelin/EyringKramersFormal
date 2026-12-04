/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Smooth partitions of unity, compact cutoffs, and local bumps

Open covers admit smooth partitions of unity. Compact sets and points admit smooth
functions with compact support inside prescribed neighborhoods.
-/

public section

open Set Filter
open scoped Topology Manifold

namespace EyringKramer

/-- In a finite-dimensional real inner product space, every open cover admits a smooth
subordinate partition of unity. A compact set in an open set admits a smooth compactly
supported `[0, 1]`-valued cutoff supported in the open set and equal to one near the
compact set. Every neighborhood of a point admits a smooth compactly supported
`[0, 1]`-valued bump supported in the neighborhood and positive at the point. -/
theorem exists_smooth_partition_cutoff_bump {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    (∀ {ι : Type*} (U : ι → Set E), (∀ i, IsOpen (U i)) → univ ⊆ ⋃ i, U i →
      ∃ f : ι → E → ℝ, (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) ∧
        (∀ i x, 0 ≤ f i x) ∧ (∀ i, tsupport (f i) ⊆ U i) ∧
        LocallyFinite (fun i => Function.support (f i)) ∧ ∀ x, ∑ᶠ i, f i x = 1) ∧
    (∀ K O : Set E, IsCompact K → IsOpen O → K ⊆ O →
      ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
        (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧ ∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧
    (∀ x : E, ∀ O ∈ 𝓝 x, ∃ ψ : E → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ O ∧
        (∀ y, ψ y ∈ Icc (0 : ℝ) 1) ∧ 0 < ψ x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ι U hU hcover
    obtain ⟨f, hf⟩ :=
      SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, E)) isClosed_univ U hU hcover
    exact ⟨fun i x => f i x, fun i => (f i).contMDiff.contDiff,
      f.nonneg, hf, f.locallyFinite, fun x => f.sum_eq_one (mem_univ x)⟩
  · intro K O hK hO hKO
    obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
    obtain ⟨χ, hχone, hχzero, hχrange⟩ :=
      exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, E)) hK.isClosed hKL
        (n := (⊤ : ℕ∞))
    have hχL : tsupport χ ⊆ L := by
      apply closure_minimal _ hL.isClosed
      intro y hy
      by_contra hyL
      exact hy (hχzero y hyL)
    exact ⟨χ, χ.contMDiff.contDiff,
      hL.of_isClosed_subset isClosed_closure hχL, hχL.trans hLO, hχrange, hχone⟩
  · intro x O hO
    obtain ⟨ψ, hψO, hψcompact, hψsmooth, hψrange, hψx⟩ :=
      exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hO
    refine ⟨ψ, hψsmooth, hψcompact, hψO, fun y => hψrange (mem_range_self y), ?_⟩
    rw [hψx]
    exact zero_lt_one

end EyringKramer
