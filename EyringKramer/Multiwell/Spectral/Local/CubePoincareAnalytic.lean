/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Benny Avelin
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-! # Scalar analytic inputs for the sharp cube Poincaré estimate

The two-point oscillation identity and the derivative-energy bound along an interval
are used in the coordinatewise Poincaré estimate on cubes.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace EyringKramer.Multiwell.Spectral.CubePoincare

-- Ported and specialized to real values from Tau Ceti's
-- `TauCeti/Probability/Moments/Variance.lean` (Apache-2.0).
/-- The squared two-point oscillation of a real square-integrable function. -/
theorem integral_norm_sub_sq_prod {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∫ z, ‖f z.1 - f z.2‖ ^ 2 ∂μ.prod μ =
      2 * (μ.real univ * ∫ x, ‖f x‖ ^ 2 ∂μ - ‖∫ x, f x ∂μ‖ ^ 2) := by
  have hf₁ : Integrable f μ := hf.integrable one_le_two
  have hsq : Integrable (fun x => f x ^ 2) μ := hf.integrable_sq
  have hprod : Integrable (fun z : α × α => f z.1 * f z.2) (μ.prod μ) :=
    hf₁.mul_prod hf₁
  have hsum : Integrable (fun z : α × α => f z.1 ^ 2 + f z.2 ^ 2) (μ.prod μ) :=
    (hsq.comp_fst μ).add (hsq.comp_snd μ)
  have hexp : (fun z : α × α => (f z.1 - f z.2) ^ 2) =
      fun z => (f z.1 ^ 2 + f z.2 ^ 2) - 2 * (f z.1 * f z.2) := by
    funext z
    ring
  simp_rw [Real.norm_eq_abs, sq_abs]
  rw [hexp, integral_sub hsum (hprod.const_mul 2),
    integral_add (hsq.comp_fst μ) (hsq.comp_snd μ), integral_const_mul,
    integral_prod_mul f f, integral_fun_fst (fun x => f x ^ 2),
    integral_fun_snd (fun x => f x ^ 2), smul_eq_mul]
  ring

-- Ported and specialized to real paths from Tau Ceti's
-- `TauCeti/Analysis/Sobolev/Poincare/TransverseBoundary.lean` (Apache-2.0).
/-- Squared displacement along a real `C¹` path is bounded by its derivative energy. -/
theorem eNorm_sub_sq_le_lintegral_eNorm_deriv_sq {v : ℝ → ℝ} {a b s t : ℝ}
    (hv : ContDiffOn ℝ 1 v (Icc a b)) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ‖v t - v s‖ₑ ^ 2 ≤ ENNReal.ofReal (b - a) * ∫⁻ r in Icc a b, ‖deriv v r‖ₑ ^ 2 := by
  wlog hst : s ≤ t generalizing s t
  · rw [eNorm_sub_rev]
    exact this ht hs (le_of_not_ge hst)
  have hHolder := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
    (μ := volume.restrict (Icc a b)) (u := fun r => ‖deriv v r‖ₑ)
    (r := 2) (by norm_num)
  norm_num at hHolder
  refine le_trans ?_ hHolder
  gcongr
  exact (eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc
    (hv.mono (Icc_subset_Icc hs.1 ht.2)) hst).trans
      (lintegral_mono_set (Icc_subset_Icc hs.1 ht.2))

end EyringKramer.Multiwell.Spectral.CubePoincare
