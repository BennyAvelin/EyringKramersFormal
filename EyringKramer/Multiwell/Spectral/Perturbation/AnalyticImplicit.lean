/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-! # A locally unique real analytic root

The scalar analytic implicit function theorem, with explicit two-sided intervals.
-/

public section

open Set Filter
open scoped Topology ContDiff

namespace EyringKramer.Multiwell.Spectral

/-- A simple zero extends to a real analytic root, unique in a fixed neighborhood. -/
theorem Perturbation.analytic_implicit_root (F : ℝ × ℝ → ℝ) (t₀ : ℝ)
    (hF : AnalyticAt ℝ F (0, t₀)) (hzero : F (0, t₀) = 0)
    (hderiv : deriv (fun z => F (0, z)) t₀ ≠ 0) :
    ∃ δ η : ℝ, 0 < δ ∧ 0 < η ∧ ∃ ell : ℝ → ℝ,
      AnalyticOnNhd ℝ ell (Ioo (-δ) δ) ∧ ell 0 = t₀ ∧
      ∀ t : ℝ, |t| < δ → |ell t - t₀| < η ∧ F (t, ell t) = 0 ∧
        ∀ z : ℝ, |z - t₀| < η → (F (t, z) = 0 ↔ z = ell t) := by
  have hcd : ContDiffAt ℝ ω F (0, t₀) := hF.contDiffAt
  have hi : (fderiv ℝ F (0, t₀) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    hF.differentiableAt.isInvertible_fderiv_comp_inr_iff.mpr hderiv
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let ell := hcd.implicitFunction hn hi
  have hell : AnalyticAt ℝ ell 0 := (hcd.contDiffAt_implicitFunction hn hi).analyticAt
  have hell0 : ell 0 = t₀ := hcd.implicitFunction_apply_self hn hi
  have hroot : ∀ᶠ t in 𝓝 (0 : ℝ), F (t, ell t) = 0 := by
    simpa only [hzero] using hcd.eventually_apply_implicitFunction hn hi
  have hlocal : ∀ᶠ v in 𝓝 (0, t₀), F v = 0 ↔ ell v.1 = v.2 := by
    simpa only [hzero] using hcd.eventually_apply_eq_iff_implicitFunction hn hi
  obtain ⟨η, hη, hηlocal⟩ := Metric.mem_nhds_iff.mp hlocal
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), ell t ∈ Metric.ball t₀ η := by
    rw [← hell0]
    exact hell.continuousAt.eventually (Metric.ball_mem_nhds _ hη)
  obtain ⟨r, hr, hrlocal⟩ := Metric.mem_nhds_iff.mp
    (hell.eventually_analyticAt.and (hroot.and hnear))
  refine ⟨min r η, η, lt_min hr hη, hη, ell, ?_, hell0, ?_⟩
  · intro t ht
    apply (hrlocal ?_).1
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
      (abs_lt.mpr ht).trans_le (min_le_left r η)
  · intro t ht
    have htr : t ∈ Metric.ball (0 : ℝ) r := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using
        ht.trans_le (min_le_left r η)
    obtain ⟨_, hFt, hEt⟩ := hrlocal htr
    refine ⟨?_, hFt, ?_⟩
    · simpa only [Metric.mem_ball, Real.dist_eq] using hEt
    · intro z hz
      have htz : (t, z) ∈ Metric.ball (0, t₀) η := by
        simpa only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
          using And.intro (ht.trans_le (min_le_right r η)) hz
      exact (hηlocal htz).trans eq_comm

end EyringKramer.Multiwell.Spectral

end
