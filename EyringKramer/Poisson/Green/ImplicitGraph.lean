/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Green.Extension
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Strict sublevels as one-sided graphs

Use the implicit function theorem and monotonicity in the scalar coordinate
to describe the strict sublevel and zero level locally.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace EyringKramer.Poisson.Green

/-- Let `p` be a zero of a `C¹` function `H` with positive scalar partial
derivative. There is a globally defined `C¹` height `h` with `h p.1 = p.2`
such that, near `p`, the zero level is the graph and the strict negative
sublevel is the region below it. -/
theorem exists_sublevel_graph {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : E × ℝ → ℝ} (hH : ContDiff ℝ 1 H)
    (p : E × ℝ) (hp : H p = 0) (hpos : 0 < fderiv ℝ H p (0, 1)) :
    ∃ h : E → ℝ, ContDiff ℝ 1 h ∧ h p.1 = p.2 ∧
      ∀ᶠ w in 𝓝 p, (H w < 0 ↔ w.2 < h w.1) ∧ (H w = 0 ↔ w.2 = h w.1) := by
  let A := fderiv ℝ H p ∘L ContinuousLinearMap.inr ℝ E ℝ
  have hA1 : A 1 ≠ 0 := hpos.ne'
  have hA : A.IsInvertible := by
    let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (A 1) hA1)
    refine ⟨e, ?_⟩
    apply ContinuousLinearMap.ext
    intro t
    change t * A 1 = A t
    simpa only [smul_eq_mul, mul_one] using (A.map_smul t 1).symm
  let h₀ := hH.contDiffAt.implicitFunction one_ne_zero hA
  have h₀p : h₀ p.1 = p.2 := hH.contDiffAt.implicitFunction_apply_self one_ne_zero hA
  obtain ⟨h, hh, _, heq⟩ := ContDiffAt.exists_contDiff_eventuallyEq_of_finiteDimensional 1
    (hH.contDiffAt.contDiffAt_implicitFunction one_ne_zero hA)
  have hhp : h p.1 = p.2 := (mem_of_mem_nhds heq).trans h₀p
  have hroot : ∀ᶠ y in 𝓝 p.1, H (y, h y) = 0 := by
    filter_upwards [heq, hH.contDiffAt.eventually_apply_implicitFunction one_ne_zero hA]
      with y hy hHy
    rw [hy, hHy, hp]
  have hc : Continuous (fun w => fderiv ℝ H w (0, 1)) :=
    (hH.continuous_fderiv one_ne_zero).clm_apply continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.eventually (eventually_gt_nhds hpos))
  have hball' {y : E} (hy : y ∈ Metric.ball p.1 r) {t : ℝ}
      (ht : t ∈ Metric.ball p.2 r) : (y, t) ∈ Metric.ball p r := by
    simpa only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] using And.intro hy ht
  have hmono (y : E) (hy : y ∈ Metric.ball p.1 r) :
      StrictMonoOn (fun t => H (y, t)) (Metric.ball p.2 r) := by
    apply strictMonoOn_of_deriv_pos (convex_ball _ _)
      (hH.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    intro t ht
    have ht' := interior_subset ht
    have hd := (hH.differentiable one_ne_zero (y, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
    simpa only [Function.comp_def, id_eq] using hd.deriv.symm ▸ hball (hball' hy ht')
  have hnear : ∀ᶠ y in 𝓝 p.1, h y ∈ Metric.ball p.2 r := by
    exact (hhp ▸ hh.continuous.tendsto p.1).eventually (Metric.ball_mem_nhds _ hr)
  have hy : ∀ᶠ w in 𝓝 p, w.1 ∈ Metric.ball p.1 r ∧
      h w.1 ∈ Metric.ball p.2 r ∧ H (w.1, h w.1) = 0 := by
    exact continuousAt_fst.eventually
      (Filter.Eventually.and (Metric.ball_mem_nhds _ hr) (hnear.and hroot))
  have ht : ∀ᶠ w in 𝓝 p, w.2 ∈ Metric.ball p.2 r :=
    continuousAt_snd.eventually (Metric.ball_mem_nhds _ hr)
  refine ⟨h, hh, hhp, ?_⟩
  filter_upwards [hy, ht] with w hw hwt
  have hm := hmono w.1 hw.1
  constructor
  · rw [← hw.2.2]
    exact hm.lt_iff_lt hwt hw.2.1
  · rw [← hw.2.2]
    exact ⟨fun he => hm.injOn hwt hw.2.1 he, fun he => congrArg (fun t => H (w.1, t)) he⟩

end EyringKramer.Poisson.Green

end
