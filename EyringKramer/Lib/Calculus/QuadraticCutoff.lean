/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Normed.Module.QuadraticMap

/-! # Smooth cutoffs on quadratic sublevels

Sublevel sets of a positive definite quadratic form admit smooth compactly supported
cutoffs that depend only on the quadratic level.
-/

public noncomputable section

open Set

namespace EyringKramer

private theorem quadratic_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (G : QuadraticForm ℝ E) :
    ContDiff ℝ (⊤ : ℕ∞) (fun y => G y) := by
  let B := (QuadraticMap.associated G).toContinuousBilinearMap
  have hB := (B.contDiff).clm_apply (contDiff_id : ContDiff ℝ (⊤ : ℕ∞) (id : E → E))
  simpa only [B, id_eq, LinearMap.toContinuousBilinearMap_apply,
    QuadraticMap.associated_eq_self_apply] using hB

private theorem quadratic_sublevel_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (G : QuadraticForm ℝ E)
    (hG : G.PosDef) (a : ℝ) : IsCompact {y | G y ≤ a} := by
  have hnorm (y : E) : ‖G y‖ = G y := Real.norm_of_nonneg (hG.nonneg y)
  simpa only [hnorm] using
    hG.anisotropic.isCompact_setOf_norm_apply_le_of_continuous (quadratic_contDiff G).continuous a

/-- For a positive definite quadratic form `G` and `r > 0`, there is a smooth cutoff with
compact support in `{y | G y < r}` and values in `[0, 1]`. It depends only on `G y`,
equals one for `G y ≤ r / 4`, and equals zero for `r / 2 ≤ G y`. -/
theorem exists_quadratic_level_cutoff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (G : QuadraticForm ℝ E)
    (hG : G.PosDef) (r : ℝ) (hr : 0 < r) :
    ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ {y | G y < r} ∧ (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧
      (∀ y, G y ≤ r / 4 → χ y = 1) ∧ (∀ y, r / 2 ≤ G y → χ y = 0) ∧
      ∃ κ : ℝ → ℝ, ∀ y, χ y = κ (G y) := by
  let κ : ℝ → ℝ := fun t => Real.smoothTransition ((r / 2 - t) / (r / 4))
  let χ : E → ℝ := fun y => κ (G y)
  have hr4 : 0 < r / 4 := div_pos hr (by norm_num)
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (quadratic_contDiff G)).div_const (r / 4))
  have hzero (y : E) (hy : r / 2 ≤ G y) : χ y = 0 := by
    apply Real.smoothTransition.zero_of_nonpos
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) hr4.le
  have hsupp : tsupport χ ⊆ {y | G y ≤ r / 2} := by
    apply closure_minimal _ (isClosed_le (quadratic_contDiff G).continuous continuous_const)
    intro y hy
    by_contra hn
    exact hy (hzero y (le_of_lt (lt_of_not_ge hn)))
  refine ⟨χ, hχ, ?_, ?_, ?_, ?_, hzero, κ, fun _ => rfl⟩
  · exact (quadratic_sublevel_isCompact G hG (r / 2)).of_isClosed_subset
      (isClosed_tsupport χ) hsupp
  · intro y hy
    have hlevel : G y ≤ r / 2 := hsupp hy
    change G y < r
    linarith only [hlevel, hr]
  · intro y
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro y hy
    apply Real.smoothTransition.one_of_one_le
    apply (le_div_iff₀ hr4).2
    linarith only [hy]

end EyringKramer

end
