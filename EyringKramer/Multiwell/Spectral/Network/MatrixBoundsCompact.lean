/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Compact matrix intervals for the normalized network bounds

The proof below is ported from `TauCeti/Analysis/Matrix/Order.lean`,
`Matrix.instCompactIccSpace`, under Apache-2.0, and specialized to real matrices.
-/

public section

namespace EyringKramer.Multiwell.Spectral

open scoped MatrixOrder

open scoped ContinuousFunctionalCalculus in
/-- The Loewner interval used by the network matrix bounds is compact. -/
theorem matrix_bounds_isCompact_Icc {I : Type*} [Finite I] (a b : Matrix I I ℝ) :
    IsCompact (Set.Icc a b) := by
  classical
  have := Fintype.ofFinite I
  rcases (Set.Icc a b).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · rw [h]
    exact isCompact_empty
  have hba : 0 ≤ b - a := sub_nonneg.2 (hx₀.1.trans hx₀.2)
  obtain ⟨r, hr⟩ := (isCompact_iff_compactSpace.mpr inferInstance :
    IsCompact (spectrum ℝ (b - a))).bddAbove
  have hbar : b - a ≤ algebraMap ℝ _ r :=
    le_algebraMap_of_spectrum_le (fun x hx => hr hx) hba.isSelfAdjoint
  -- The Euclidean operator norm induces the entrywise topology.
  open scoped Matrix.Norms.L2Operator in
  let := Matrix.l2OpNormedAlgebraReal (n := I) (𝕜 := ℝ)
  refine Metric.isCompact_of_isClosed_isBounded isClosed_Icc
    ((Metric.isBounded_closedBall (x := a) (r := max r 0)).subset fun x hx => ?_)
  have hy : 0 ≤ x - a := sub_nonneg.2 hx.1
  have hyr : x - a ≤ algebraMap ℝ _ r := (sub_le_sub_right hx.2 a).trans hbar
  rw [Metric.mem_closedBall, dist_eq_norm, ← cfc_id' ℝ (x - a) hy.isSelfAdjoint]
  refine norm_cfc_le (le_max_right _ _) fun t ht => ?_
  have h₁ := (StarOrderedRing.nonneg_iff_spectrum_nonneg _ hy.isSelfAdjoint).1 hy t ht
  have h₂ := (le_algebraMap_iff_spectrum_le (ha := hy.isSelfAdjoint)).1 hyr t ht
  rw [Real.norm_eq_abs, abs_of_nonneg h₁]
  exact h₂.trans (le_max_left _ _)

end EyringKramer.Multiwell.Spectral
