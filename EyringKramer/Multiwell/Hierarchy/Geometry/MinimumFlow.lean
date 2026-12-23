/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import TauCeti.Analysis.ODE.ForwardSemiflow.Basic
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.InnerProductSpace.Calculus
import EyringKramer.Setting.SaddleTaylor
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.ODE.LocalFlow

/-! # Local negative gradient flow and radial estimates near a minimum -/

public section

open Matrix
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

open Filter Metric Set Topology in
/-- Nearby initial points share a positive interval for the negative gradient flow. -/
theorem negative_gradient_local_restart {d : ℕ} (F : Spectral.Point d → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (z : Spectral.Point d) :
    let X := fun y => -gradient F y
    LocallyLipschitzOn univ X ∧
      ∃ (V : Set (Spectral.Point d)) (b : ℝ), IsOpen V ∧ z ∈ V ∧ 0 < b ∧
        ∀ y ∈ V, Ico 0 b ⊆ TauCeti.forwardSemiflowInterval X univ y ∧
          TauCeti.forwardSemiflow X univ 0 y = y := by
  let X := fun y => -gradient F y
  have hX : ContDiff ℝ (⊤ : ℕ∞) X := (hF.gradient_right (by simp)).neg
  refine ⟨(hF.locallyLipschitz_neg_gradient (by simp)).locallyLipschitzOn, ?_⟩
  obtain ⟨Φ, _, _, _, _, h0, _, hd⟩ :=
    ODE.exists_contDiffOn_localFlow (n := ⊤) X
      (by simpa only [ENat.coe_top_add_one] using hX.contDiffOn)
      (univ_mem : univ ∈ 𝓝 z)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hd
  refine ⟨ball z r, r / 2, isOpen_ball, mem_ball_self hr, half_pos hr, ?_⟩
  intro y hy
  refine ⟨TauCeti.Ico_subset_forwardSemiflowInterval (half_pos hr) (h0 y)
    (fun _ _ => mem_univ _) ?_, TauCeti.forwardSemiflow_zero X univ y⟩
  intro t ht
  have hp : (y, t) ∈ ball (z, (0 : ℝ)) r := by
    rw [mem_ball, Prod.dist_eq, dist_zero_right, Real.norm_eq_abs, max_lt_iff]
    exact ⟨hy, abs_lt.mpr ⟨by linarith only [hr, ht.1],
      by linarith only [hr, ht.2]⟩⟩
  exact (hball hp).hasDerivWithinAt

/-- A uniform Hessian lower bound on a ball gives the same radial gradient bound. -/
theorem radial_gradient_bound_of_curvature {d : ℕ} (F : Spectral.Point d → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (m : Spectral.Point d) (hm : IsLocalMin F m)
    (r c : ℝ) (hr : 0 < r) (hc : 0 < c)
    (hH : ∀ x ∈ Metric.closedBall m r, ∀ v : Fin d → ℝ,
      c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrix F hF x *ᵥ v)) :
    ∀ x ∈ Metric.closedBall m r,
      c * ‖x - m‖ ^ 2 ≤ ⟪x - m, gradient F x⟫ := by
  have _ := hc
  intro x hx
  let v := x - m
  let g (t : ℝ) := fderiv ℝ F (m + t • v) v
  have hD : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by simp)).differentiable (by norm_num)
  have hg (t : ℝ) : HasDerivAt g (fderiv ℝ (fderiv ℝ F) (m + t • v) v v) t := by
    have hline : HasDerivAt (fun t : ℝ => m + t • v) v t := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add m
    have hcomp := (hD (m + t • v)).hasFDerivAt.comp_hasDerivAt t hline
    simpa only [Function.comp_apply, g, ContinuousLinearMap.map_zero, add_zero] using
      hcomp.clm_apply (hasDerivAt_const t v)
  have hsegment (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      m + t • v ∈ Metric.closedBall m r := by
    rw [add_comm m, ← AffineMap.lineMap_apply_module']
    exact (convex_closedBall m r).segment_subset (Metric.mem_closedBall_self hr.le) hx
      (lineMap_mem_segment ℝ m x ht)
  have hbound (t : ℝ) (ht : t ∈ interior (Set.Icc (0 : ℝ) 1)) :
      c * ‖v‖ ^ 2 ≤ deriv g t := by
    rw [(hg t).deriv, fderiv_fderiv_apply_eq_dotProduct_hessianMatrix F hF]
    have hb := hH _ (hsegment t (interior_subset ht)) (WithLp.ofLp v)
    rw [EuclideanSpace.real_norm_sq_eq]
    simpa only [dotProduct, pow_two] using hb
  have hcritical : fderiv ℝ F m = 0 := hm.fderiv_eq_zero
  have hineq := (convex_Icc (0 : ℝ) 1).mul_sub_le_image_sub_of_le_deriv
    (fun t _ => (hg t).continuousAt.continuousWithinAt)
    (fun t _ => (hg t).differentiableAt.differentiableWithinAt) hbound
    0 (by constructor <;> norm_num) 1 (by constructor <;> norm_num) zero_le_one
  simpa only [sub_zero, mul_one, g, zero_smul, add_zero, one_smul,
    v, add_sub_cancel, hcritical, zero_apply,
    inner_gradient_right, starRingEnd_apply, star_trivial] using hineq

open Filter Metric Set Topology in
/-- The radial gradient bound traps the canonical flow and gives exponential decay. -/
theorem negative_gradient_decay_on_forward_interval {d : ℕ} (F : Spectral.Point d → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (m : Spectral.Point d) (r c : ℝ)
    (hr : 0 < r) (hc : 0 < c)
    (hrad : ∀ x ∈ Metric.closedBall m r,
      c * ‖x - m‖ ^ 2 ≤ ⟪x - m, gradient F x⟫)
    (x : Spectral.Point d) (hx : x ∈ Metric.closedBall m r) :
    let X := fun y => -gradient F y
    ∀ t ∈ TauCeti.forwardSemiflowInterval X univ x,
      TauCeti.forwardSemiflow X univ t x ∈ Metric.closedBall m r ∧
      ‖TauCeti.forwardSemiflow X univ t x - m‖ ^ 2 ≤
        ‖x - m‖ ^ 2 * Real.exp (-(2 * c) * t) ∧
      let y := TauCeti.forwardSemiflow X univ t x
      let q : ℝ := 2 * ⟪y - m, X y⟫
      HasDerivWithinAt (fun s => ‖TauCeti.forwardSemiflow X univ s x - m‖ ^ 2)
        q (TauCeti.forwardSemiflowInterval X univ x) t ∧
        q ≤ -(2 * c) * ‖y - m‖ ^ 2 ∧ (‖y - m‖ = r → q < 0) := by
  dsimp only
  let X := fun y => -gradient F y
  let γ := fun t => TauCeti.forwardSemiflow X univ t x
  let f := fun t => ‖γ t - m‖ ^ 2
  let q := fun t => 2 * ⟪γ t - m, X (γ t)⟫
  have hX : LocallyLipschitzOn univ X := (negative_gradient_local_restart F hF x).1
  have hzero : γ 0 = x := TauCeti.forwardSemiflow_zero X univ x
  have hd (s : ℝ) (hs : s ∈ TauCeti.forwardSemiflowInterval X univ x) :
      HasDerivWithinAt f (q s) (TauCeti.forwardSemiflowInterval X univ x) s :=
    ((hX.hasDerivWithinAt_forwardSemiflow hs).sub_const m).norm_sq
  have hdr (s : ℝ) (hs : s ∈ TauCeti.forwardSemiflowInterval X univ x) :
      HasDerivWithinAt f (q s) (Ici s) s :=
    ((hX.hasDerivWithinAt_forwardSemiflow_Ici hs).sub_const m).norm_sq
  have hbound (s : ℝ) (hs : γ s ∈ closedBall m r) : q s ≤ -(2 * c) * f s := by
    have hb := hrad (γ s) hs
    dsimp only [q, X, f]
    rw [inner_neg_right]
    linarith only [hb]
  have hmem (s : ℝ) (hs : f s ≤ r ^ 2) : γ s ∈ closedBall m r := by
    rw [mem_closedBall, dist_eq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) hr.le).mp hs
  have hstrict (s : ℝ) (hs : f s = r ^ 2) : q s < 0 := by
    have hb := hbound s (hmem s hs.le)
    rw [hs] at hb
    have hp := mul_pos hc (sq_pos_of_pos hr)
    nlinarith only [hb, hp]
  intro t ht
  have ht0 := TauCeti.nonneg_of_mem_forwardSemiflowInterval ht
  have hsub := TauCeti.Icc_subset_forwardSemiflowInterval_of_mem ht
  have hcont : ContinuousOn f (Icc 0 t) := fun s hs =>
    (hd s (hsub hs)).continuousWithinAt.mono hsub
  have hf0 : f 0 ≤ r ^ 2 := by
    dsimp only [f]
    rw [hzero]
    exact (sq_le_sq₀ (norm_nonneg _) hr.le).mpr
      (by simpa only [mem_closedBall, dist_eq_norm] using hx)
  have htrap : ∀ s ∈ Icc 0 t, f s ≤ r ^ 2 := by
    apply image_le_of_deriv_right_lt_deriv_boundary hcont
      (fun s hs => hdr s (hsub (Ico_subset_Icc_self hs))) hf0
      (fun s => hasDerivAt_const s (r ^ 2))
    intro s _ hs
    exact hstrict s hs
  have hdecay : f t ≤ f 0 * Real.exp (-(2 * c) * t) := by
    have hg := le_gronwallBound_of_liminf_deriv_right_le (K := -(2 * c)) (ε := 0) hcont
      (fun s hs _ hr' => (hdr s (hsub (Ico_subset_Icc_self hs))).liminf_right_slope_le hr')
      (le_refl (f 0))
      (fun s hs => by
        simpa only [add_zero] using hbound s
          (hmem s (htrap s (Ico_subset_Icc_self hs))))
      t (show t ∈ Icc 0 t from ⟨ht0, le_rfl⟩)
    simpa only [gronwallBound_ε0, sub_zero] using hg
  refine ⟨hmem t (htrap t ⟨ht0, le_rfl⟩), ?_, hd t ht,
    hbound t (hmem t (htrap t ⟨ht0, le_rfl⟩)), ?_⟩
  · simpa only [f, hzero] using hdecay
  · intro hb
    exact hstrict t (by dsimp only [f]; rw [hb])

open Filter Metric Set Topology in
/-- Compact trapping and local restart give global forward negative gradient flow. -/
theorem negative_gradient_forward_interval_eq {d : ℕ} (F : Spectral.Point d → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (m : Spectral.Point d) (r c : ℝ)
    (hr : 0 < r) (hc : 0 < c)
    (hrad : ∀ x ∈ Metric.closedBall m r,
      c * ‖x - m‖ ^ 2 ≤ ⟪x - m, gradient F x⟫)
    (x : Spectral.Point d) (hx : x ∈ Metric.closedBall m r) :
    let X := fun y => -gradient F y
    TauCeti.forwardSemiflowInterval X univ x = Ici (0 : ℝ) := by
  obtain ⟨hX, V, b, hV, hxV, hb, hsub⟩ := negative_gradient_local_restart F hF x
  have h0 := (hsub x hxV).1 ⟨le_rfl, hb⟩
  apply hX.forwardSemiflowInterval_eq_Ici_of_isCompact_of_mapsTo h0
    (isCompact_closedBall m r)
  · intro z _
    obtain ⟨_, V, b, hV, hzV, hb, hsub⟩ := negative_gradient_local_restart F hF z
    refine ⟨V, hV.mem_nhds hzV, b / 2, half_pos hb, ?_⟩
    intro y hy
    exact (hsub y hy.1).1 ⟨(half_pos hb).le, half_lt_self hb⟩
  · intro t ht
    exact (negative_gradient_decay_on_forward_interval F hF m r c hr hc hrad x hx t ht).1

open Filter Metric Set Topology in
/-- The negative gradient flow stays in the ball and converges to its centre. -/
theorem negative_gradient_traps_and_attracts {d : ℕ} (F : Spectral.Point d → ℝ)
    (hF : ContDiff ℝ (⊤ : ℕ∞) F) (m : Spectral.Point d) (hm : IsLocalMin F m)
    (r c : ℝ) (hr : 0 < r) (hc : 0 < c)
    (hH : ∀ x ∈ Metric.closedBall m r, ∀ v : Fin d → ℝ,
      c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (hessianMatrix F hF x *ᵥ v)) :
    let X := fun y => -gradient F y
    ∀ x ∈ Metric.closedBall m r,
      (∀ t ≥ (0 : ℝ), TauCeti.forwardSemiflow X univ t x ∈ Metric.closedBall m r) ∧
      Tendsto (fun t => TauCeti.forwardSemiflow X univ t x) atTop (𝓝 m) := by
  intro X x hx
  have hrad := radial_gradient_bound_of_curvature F hF m hm r c hr hc hH
  have hinterval := negative_gradient_forward_interval_eq F hF m r c hr hc hrad x hx
  have hmem (t : ℝ) (ht : 0 ≤ t) : t ∈ TauCeti.forwardSemiflowInterval X univ x := by
    rw [hinterval]
    exact ht
  have hdecay (t : ℝ) (ht : 0 ≤ t) :=
    negative_gradient_decay_on_forward_interval F hF m r c hr hc hrad x hx t (hmem t ht)
  refine ⟨fun t ht => (hdecay t ht).1, ?_⟩
  have hrate : Tendsto (fun t : ℝ => -(2 * c) * t) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (mul_pos two_pos hc))
  have hbound : Tendsto (fun t : ℝ => ‖x - m‖ ^ 2 * Real.exp (-(2 * c) * t)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_atBot.comp hrate).const_mul (‖x - m‖ ^ 2)
  have hsq : Tendsto (fun t => ‖TauCeti.forwardSemiflow X univ t x - m‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => sq_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (hdecay t ht).2.1) hbound
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

end EyringKramer.Multiwell.Hierarchy

end
