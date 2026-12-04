/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# A local graph for a smooth sublevel set

If a `C¹` function vanishes at the origin and has negative derivative there in the
scalar coordinate, its strict negative set near the origin lies above a graph.
The graph function vanishes and is `C¹` at the origin.
-/

public noncomputable section

open Filter Topology Set Metric

namespace EyringKramer

/-- A nondegenerate scalar defining function describes its negative set by a local `C¹` graph.
The scalar coordinate points into the negative set. -/
theorem exists_sublevel_graph_of_partial_neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E × ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0)
    (hpartial : fderiv ℝ f 0 (0, 1) < 0) :
    ∃ (ψ : E → ℝ) (a b : ℝ),
      0 < a ∧ 0 < b ∧ ψ 0 = 0 ∧ ContDiffAt ℝ 1 ψ 0 ∧
      ∀ y ∈ ball 0 b, ∀ t ∈ Ioo (-a) a, (f (y, t) < 0 ↔ ψ y < t) := by
  have hi : (fderiv ℝ f 0 ∘L ContinuousLinearMap.inr ℝ E ℝ).IsInvertible := by
    apply ContinuousLinearMap.isInvertible_iff_ne_zero.mpr
    intro hzero
    apply hpartial.ne
    change (fderiv ℝ f 0 ∘L ContinuousLinearMap.inr ℝ E ℝ) 1 = 0
    rw [hzero, zero_apply]
  let ψ := hf.contDiffAt.implicitFunction one_ne_zero hi
  have hψ0 : ψ 0 = 0 := hf.contDiffAt.implicitFunction_apply_self one_ne_zero hi
  have hψ : ContDiffAt ℝ 1 ψ 0 :=
    hf.contDiffAt.contDiffAt_implicitFunction one_ne_zero hi
  have hzero : ∀ᶠ y in 𝓝 (0 : E), f (y, ψ y) = 0 := by
    have heq := hf.contDiffAt.eventually_apply_implicitFunction one_ne_zero hi
    change ∀ᶠ y in 𝓝 (0 : E), f (y, ψ y) = f 0 at heq
    simpa only [hf0] using heq
  have hdcont : Continuous fun p : E × ℝ => fderiv ℝ f p (0, 1) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨δ, hδ, hδneg⟩ := Metric.mem_nhds_iff.1
    (hdcont.continuousAt.eventually (Iio_mem_nhds hpartial))
  let a := δ / 2
  have ha : 0 < a := half_pos hδ
  have hsmall : ∀ᶠ y in 𝓝 (0 : E), ψ y ∈ Ioo (-a) a := by
    have hevent := hψ.continuousAt.eventually
      (isOpen_Ioo.mem_nhds (show ψ 0 ∈ Ioo (-a) a by rw [hψ0]; exact ⟨by linarith, ha⟩))
    exact hevent
  obtain ⟨b₀, hb₀, hb₀good⟩ := Metric.mem_nhds_iff.1 (hzero.and hsmall)
  let b := min b₀ a
  have hb : 0 < b := lt_min hb₀ ha
  refine ⟨ψ, a, b, ha, hb, hψ0, hψ, ?_⟩
  intro y hy t ht
  have hy₀ : y ∈ ball 0 b₀ := (ball_subset_ball (min_le_left b₀ a)) hy
  obtain ⟨hψzero, hψmem⟩ := hb₀good hy₀
  have hyδ : ‖y‖ < δ := by
    have hya : ‖y‖ < a := by
      simpa only [mem_ball_zero_iff] using (ball_subset_ball (min_le_right b₀ a)) hy
    exact hya.trans (half_lt_self hδ)
  have hanti : StrictAntiOn (fun s : ℝ => f (y, s)) (Ioo (-a) a) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo (-a) a)
      (hf.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    intro s hs
    rw [interior_Ioo] at hs
    have hsδ : ‖s‖ < δ := by
      rw [Real.norm_eq_abs, abs_lt]
      constructor <;> dsimp only [a] at * <;> linarith [hs.1, hs.2]
    have hnorm : (y, s) ∈ ball (0 : E × ℝ) δ := by
      simpa only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] using ⟨hyδ, hsδ⟩
    have hd := ((hf.differentiable one_ne_zero (y, s)).hasFDerivAt).comp_hasDerivAt s
      ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))
    simpa only [Function.comp_apply, id_eq] using hd.deriv.trans_lt (hδneg hnorm)
  constructor
  · intro hft
    by_contra hle
    have hcmp := hanti.antitoneOn ht hψmem (le_of_not_gt hle)
    rw [hψzero] at hcmp
    exact (not_le_of_gt hft) hcmp
  · intro hlt
    have hcmp := hanti hψmem ht hlt
    change f (y, t) < f (y, ψ y) at hcmp
    rwa [hψzero] at hcmp

end EyringKramer

end
