/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.ReferenceObjects
import EyringKramer.Poisson.CubeChains
import TauCeti.MeasureTheory.Integral.Average

/-! # Bounds and constant values for reference means -/

public section

open MeasureTheory Set

namespace EyringKramer.Multiwell.Comparison

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} {A : MinimumBalls L}
    {m : ↥A.minima} {η : ℝ}

private theorem reference_cube_volume_ne_top (Q : ReferenceCube m η) :
    volume Q.cube.set ≠ ⊤ :=
  ne_top_of_le_ne_top (isCompact_closedBall (x := m.val)
    (r := A.radius m)).measure_ne_top
    (measure_mono (subset_closure.trans Q.inside_ball))

private theorem reference_cube_volume_ne_zero (Q : ReferenceCube m η) :
    volume Q.cube.set ≠ 0 := by
  apply ne_of_gt (Q.cube.isOpen_set.measure_pos volume ?_)
  refine ⟨Q.cube.center, ?_⟩
  intro i
  simpa only [sub_self, abs_zero] using Q.cube.radius_pos

/-- Averaging an almost everywhere constant on a reference cube preserves that constant. -/
theorem reference_mean_eq_of_ae_const (Q : ReferenceCube m η)
    (q : EuclideanSpace ℝ (Fin d) → ℝ) (a : ℝ)
    (ha : ∀ᵐ x ∂volume, x ∈ Q.cube.set → q x = a) :
    referenceMean Q.cube.set q = a := by
  calc
    referenceMean Q.cube.set q = ⨍ x in Q.cube.set, q x ∂volume := by
      rw [setAverage_eq, smul_eq_mul, measureReal_def, referenceMean]
    _ = ⨍ _x in Q.cube.set, a ∂volume :=
      setAverage_congr_fun Q.cube.isOpen_set.measurableSet ha
    _ = a := setAverage_const (reference_cube_volume_ne_zero Q)
      (reference_cube_volume_ne_top Q) a

/-- An almost everywhere unit-interval bound passes to the unweighted reference mean. -/
theorem reference_mean_mem_Icc (Q : ReferenceCube m η)
    (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (hq : ∀ᵐ x ∂volume, q x ∈ Icc (0 : ℝ) 1) :
    referenceMean Q.cube.set q ∈ Icc (0 : ℝ) 1 := by
  rw [referenceMean, ← measureReal_def, ← smul_eq_mul, ← setAverage_eq]
  refine ⟨average_nonneg_of_ae ((hq.mono fun _ hx => hx.1).filter_mono ae_restrict_le), ?_⟩
  have hn := TauCeti.norm_setAverage_le_of_norm_le_const_ae'
    (μ := volume) (s := Q.cube.set) (f := q) zero_le_one
    (hq.mono fun _ hx _ => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2)
  exact (le_abs_self _).trans hn

end EyringKramer.Multiwell.Comparison

end
