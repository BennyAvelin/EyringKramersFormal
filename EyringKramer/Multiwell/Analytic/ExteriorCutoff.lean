/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import EyringKramer.Poisson.Density
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.MulAction
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Exterior cutoff integral bounds

A smooth cutoff between two prescribed radii controls the exterior square mass by
its product's square mass. Its product gradient costs twice the original gradient
integral and a fixed multiple of the square mass on the outer closed ball.
The cutoff and constant are independent of the locally finite measure.

Extracted from `EyringKramer.Poisson.smooth_tail_bound`
(Benny Avelin, Apache-2.0). This module contains no potential assumptions.
-/

public section

open MeasureTheory Filter Set Metric
open scoped RealInnerProductSpace

namespace EyringKramer

/-- The same exterior cutoff and constant work for every measure finite on compact sets.
The constant depends only on the two prescribed radii. -/
theorem exists_exterior_cutoff_integral_bounds {d : ℕ} (r s : ℝ)
    (hr : 0 < r) (hrs : r < s) :
    ∃ χ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ x, ‖x‖ ≤ r → χ x = 0) ∧ (∀ x, s ≤ ‖x‖ → χ x = 1) ∧
      ∃ C > 0, ∀ (μ : Measure (EuclideanSpace ℝ (Fin d)))
        [IsFiniteMeasureOnCompacts μ] (u : EuclideanSpace ℝ (Fin d) → ℝ),
        ContDiff ℝ (⊤ : ℕ∞) u → HasCompactSupport u →
        (∫ x in {x : EuclideanSpace ℝ (Fin d) | s ≤ ‖x‖}, u x ^ 2 ∂μ) ≤
          (∫ x, (χ x * u x) ^ 2 ∂μ) ∧
        (∫ x, ‖gradient (fun y => χ y * u y) x‖ ^ 2 ∂μ) ≤
          2 * (∫ x, ‖gradient u x‖ ^ 2 ∂μ) +
            C * ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) s, u x ^ 2 ∂μ := by
  obtain ⟨θ, hθ, hθc, hθrange, hθone, hθzero, _, M, hM⟩ :=
    (Poisson.smooth_cutoffs (d := d)).2 r s hr hrs
  have hθsupp : tsupport θ ⊆ closedBall 0 s := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra hn
    exact hx (hθzero x (le_of_not_ge hn))
  let χ : EuclideanSpace ℝ (Fin d) → ℝ := fun x => 1 - θ x
  have hχ : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_const.sub hθ
  refine ⟨χ, hχ, ?_, ?_, 2 * M ^ 2 + 1, by positivity, ?_⟩
  · intro x hx
    simp only [χ, hθone x hx, sub_self]
  · intro x hx
    simp only [χ, hθzero x hx, sub_zero]
  intro μ _ u hu hc
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x => χ x * u x
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := hχ.mul hu
  have hwc : HasCompactSupport w := hc.mul_left
  have hχrange (x) : 0 ≤ χ x ∧ χ x ≤ 1 := by
    dsimp only [χ]
    constructor <;> linarith only [(hθrange x).1, (hθrange x).2]
  have hθd := hθ.differentiable (by simp)
  have hud := hu.differentiable (by simp)
  have hχd := hχ.differentiable (by simp)
  have hχgrad (x) : gradient χ x = -gradient θ x := by
    simpa only [χ, Pi.sub_def, gradient_fun_const, zero_sub] using
      TauCeti.gradient_sub (f := fun _ => (1 : ℝ)) (g := θ)
        (differentiableAt_const 1) (hθd x)
  have hwgrad (x) : gradient w x = χ x • gradient u x - u x • gradient θ x := by
    simpa only [hχgrad, RCLike.conj_to_real, smul_neg, sub_eq_add_neg] using
      TauCeti.gradient_fun_mul (hχd x) (hud x)
  have hui : Integrable (fun x => u x ^ 2) μ :=
    hu.continuous.integrable_sq_of_hasCompactSupport hc
  have hwi : Integrable (fun x => w x ^ 2) μ :=
    hw.continuous.integrable_sq_of_hasCompactSupport hwc
  have hguc : Continuous (gradient u) :=
    (hu.of_le (by simp) : ContDiff ℝ 1 u).continuous_gradient one_ne_zero
  have hgwc : Continuous (gradient w) :=
    (hw.of_le (by simp) : ContDiff ℝ 1 w).continuous_gradient one_ne_zero
  have hgθc : Continuous (gradient θ) :=
    (hθ.of_le (by simp) : ContDiff ℝ 1 θ).continuous_gradient one_ne_zero
  have hgui : Integrable (fun x => ‖gradient u x‖ ^ 2) μ :=
    hguc.integrable_norm_sq_of_hasCompactSupport hc.gradient
  have hgwi : Integrable (fun x => ‖gradient w x‖ ^ 2) μ :=
    hgwc.integrable_norm_sq_of_hasCompactSupport hwc.gradient
  have hJi : Integrable (fun x => u x ^ 2 * ‖gradient θ x‖ ^ 2) μ :=
    hu.continuous.integrable_sq_mul_norm_sq_of_hasCompactSupport hgθc hθc.gradient
  -- The product rule costs at most twice the original gradient energy.
  have hgradbound (x) : ‖gradient w x‖ ^ 2 ≤
      2 * ‖gradient u x‖ ^ 2 + 2 * (u x ^ 2 * ‖gradient θ x‖ ^ 2) := by
    rw [hwgrad]
    have hs :
        ‖χ x • gradient u x - u x • gradient θ x‖ ^ 2 ≤
          2 * (‖χ x • gradient u x‖ ^ 2 + ‖u x • gradient θ x‖ ^ 2) := by
      simpa only [sub_zero] using
        TauCeti.norm_sub_sq_le_two_mul (χ x • gradient u x) (u x • gradient θ x) 0
    have hχnorm : ‖χ x • gradient u x‖ ^ 2 ≤ ‖gradient u x‖ ^ 2 := by
      have hχabs : ‖χ x‖ ≤ 1 := by
        simpa only [Real.norm_of_nonneg (hχrange x).1] using (hχrange x).2
      exact pow_le_pow_left₀ (norm_nonneg _)
        (TauCeti.norm_smul_le_of_norm_le_one hχabs (gradient u x)) 2
    have hunorm : ‖u x • gradient θ x‖ ^ 2 = u x ^ 2 * ‖gradient θ x‖ ^ 2 := by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [hunorm] at hs
    linarith only [hs, hχnorm]
  -- The cutoff derivative vanishes outside the closed ball.
  have hJball : (∫ x, u x ^ 2 * ‖gradient θ x‖ ^ 2 ∂μ) ≤
      M ^ 2 * (∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) s,
        u x ^ 2 ∂μ) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall 0 s)
      (fun x hx => by
        have hg : gradient θ x = 0 :=
          TauCeti.gradient_of_notMem_tsupport (fun h => hx (hθsupp h))
        simp only [hg, norm_zero, zero_pow two_ne_zero, mul_zero])]
    simpa only [abs_sq] using
      (setIntegral_mul_le_mul_setIntegral_abs
        (V := closedBall (0 : EuclideanSpace ℝ (Fin d)) s)
        (f := fun x => u x ^ 2) (g := fun x => ‖gradient θ x‖ ^ 2)
        Subset.rfl hui.integrableOn (sq_nonneg M)
        (Eventually.of_forall fun x => by
          rw [abs_sq]
          exact pow_le_pow_left₀ (norm_nonneg _) (hM x) 2))
  have htail : (∫ x in {x : EuclideanSpace ℝ (Fin d) | s ≤ ‖x‖},
      u x ^ 2 ∂μ) ≤ ∫ x, w x ^ 2 ∂μ := by
    have hset : MeasurableSet {x : EuclideanSpace ℝ (Fin d) | s ≤ ‖x‖} :=
      isClosed_le continuous_const continuous_norm |>.measurableSet
    calc
      _ = ∫ x in {x : EuclideanSpace ℝ (Fin d) | s ≤ ‖x‖},
          w x ^ 2 ∂μ := by
        apply setIntegral_congr_fun hset
        intro x hx
        simp only [w, χ, hθzero x hx, sub_zero, one_mul]
      _ ≤ _ := setIntegral_le_integral hwi (Eventually.of_forall fun x => sq_nonneg _)
  refine ⟨htail, ?_⟩
  have hi := integral_mono hgwi ((hgui.const_mul 2).add (hJi.const_mul 2)) hgradbound
  simp only [Pi.add_apply] at hi
  rw [integral_add (hgui.const_mul 2) (hJi.const_mul 2), integral_const_mul,
    integral_const_mul] at hi
  have hmass : 0 ≤ ∫ x in closedBall (0 : EuclideanSpace ℝ (Fin d)) s, u x ^ 2 ∂μ :=
    integral_nonneg fun x => sq_nonneg _
  linarith only [hi, hJball, hmass]

end EyringKramer

end
