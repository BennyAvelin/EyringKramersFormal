/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in Tau Ceti's LICENSE file.
Authors: Benny Avelin, The Tau Ceti contributors
-/
module

public import EyringKramer.Frozen.Defs.IsWeakGradient
public import EyringKramer.Multiwell.Analytic.Coercivity
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import EyringKramer.Multiwell.Analytic.WeightedLocalSobolev
import EyringKramer.Multiwell.Analytic.WeightedDensity
import EyringKramer.Poisson.Sobolev
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.BoundedVariation.Weighted.Basic
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Exponent
import TauCeti.MeasureTheory.Function.LpSeminorm.Support
import TauCeti.MeasureTheory.Function.LpSeminorm.SquaredNorm

/-! # Cutoff, approximation and square completion for the annular tail estimate

The scalar profile construction is adapted from
`TauCeti.exists_contDiff_cutoff_closedBall_lipschitzWith` in
`TauCeti/Analysis/Calculus/BumpFunction/LipschitzCutoff.lean`.
-/

public section

open Filter Function Metric Set
open scoped NNReal Topology

namespace EyringKramer.Multiwell.Spectral

/-- A smooth radial cutoff with gradient bounded by two and constant neighborhoods at
both endpoints of the annulus. Its complement has compact support strictly inside the outer ball.
-/
theorem exists_smooth_radial_cutoff {d : ℕ} (_hd : 1 ≤ d) (R : ℝ) (hR : 1 ≤ R) :
    ∃ ζ : Point d → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ ∧
      (∀ x, ζ x ∈ Icc (0 : ℝ) 1) ∧ (∀ x, ‖gradient ζ x‖ ≤ 2) ∧
      (∀ x, ‖x‖ ≤ R → ζ =ᶠ[𝓝 x] 0) ∧
      (∀ x, R + 1 ≤ ‖x‖ → ζ =ᶠ[𝓝 x] 1) ∧
      (∃ ζ₀ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ζ₀ ∧
        ∀ x, ζ x = ζ₀ ‖x‖) ∧
      HasCompactSupport (fun x => 1 - ζ x) ∧
      tsupport (fun x => 1 - ζ x) ⊆ {x | ‖x‖ < R + 1} := by
  let a := R + 1 / 8
  let b := R + 7 / 8
  have hRa : R < a := by dsimp [a]; linarith only
  have hbR : b < R + 1 := by dsimp [b]; linarith only
  -- The bump is supported in (a, b) and equals one on an interval of length 1/2.
  let bump : ContDiffBump ((a + b) / 2) :=
    { rIn := 1 / 4
      rOut := (b - a) / 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by dsimp [a, b]; linarith only }
  let ρ := bump.normed MeasureTheory.volume
  have hρ : ContDiff ℝ (⊤ : ℕ∞) ρ := bump.contDiff_normed (n := ⊤)
  have hρsupp : support ρ ⊆ Ioo a b := by
    rw [bump.support_normed_eq, Real.ball_eq_Ioo]
    exact Ioo_subset_Ioo (by dsimp [bump]; linarith only) (by dsimp [bump]; linarith only)
  have hρle (t : ℝ) : ρ t ≤ 2 := by
    refine (bump.normed_le_div_measure_closedBall_rIn _ t).trans_eq ?_
    rw [MeasureTheory.measureReal_def, Real.volume_closedBall,
      ENNReal.toReal_ofReal (by dsimp [bump]; positivity)]
    norm_num [bump]
  let ζ₀ : ℝ → ℝ := fun s => ∫ t in a..s, ρ t
  have hderiv (s : ℝ) : HasDerivAt ζ₀ (ρ s) s :=
    (hρ.continuous.integral_hasStrictDerivAt a s).hasDerivAt
  have hdifferentiable : Differentiable ℝ ζ₀ := fun s => (hderiv s).differentiableAt
  have hζ₀deriv : deriv ζ₀ = ρ := funext fun s => (hderiv s).deriv
  have hζ₀ : ContDiff ℝ (⊤ : ℕ∞) ζ₀ :=
    contDiff_infty_iff_deriv.2 ⟨hdifferentiable, hζ₀deriv ▸ hρ⟩
  have hmono : Monotone ζ₀ := monotone_of_hasDerivAt_nonneg hderiv bump.nonneg_normed
  have hleft {s : ℝ} (hs : s ≤ a) : ζ₀ s = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_).trans
      intervalIntegral.integral_zero
    rw [uIcc_of_ge hs] at ht
    exact notMem_support.1 fun h => (hρsupp h).1.not_ge ht.2
  have hright {s : ℝ} (hs : b ≤ s) : ζ₀ s = 1 := by
    dsimp only [ζ₀]
    rw [intervalIntegral.integral_eq_integral_of_support_subset
      (hρsupp.trans (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hs))), bump.integral_normed]
  have hlip₀ : LipschitzWith 2 ζ₀ := by
    refine lipschitzWith_of_nnNorm_deriv_le hdifferentiable fun s => ?_
    rw [hζ₀deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_of_nonneg (bump.nonneg_normed s),
      NNReal.coe_ofNat]
    exact hρle s
  let ζ : Point d → ℝ := fun x => ζ₀ ‖x‖
  have hlip : LipschitzWith 2 ζ := by
    refine LipschitzWith.of_dist_le_mul fun x y => (hlip₀.dist_le_mul ‖x‖ ‖y‖).trans ?_
    apply mul_le_mul_of_nonneg_left _ (NNReal.coe_nonneg _)
    rw [dist_eq_norm x y]
    exact dist_norm_norm_le x y
  have hzero (x : Point d) (hx : ‖x‖ < a) : ζ =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
    exact hleft hy.le
  have hone (x : Point d) (hx : b < ‖x‖) : ζ =ᶠ[𝓝 x] 1 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
    exact hright hy.le
  have hζ : ContDiff ℝ (⊤ : ℕ∞) ζ := by
    refine contDiff_iff_contDiffAt.2 fun x => ?_
    by_cases hx : x = 0
    · subst x
      have h0 : ‖(0 : Point d)‖ < a := by
        rw [norm_zero]
        exact (zero_le_one.trans hR).trans_lt hRa
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hzero 0 h0)
    · exact hζ₀.contDiffAt.comp x (contDiffAt_norm ℝ hx)
  have hsupp : tsupport (fun x => 1 - ζ x) ⊆ closedBall (0 : Point d) b := by
    apply closure_minimal _ isClosed_closedBall
    intro x hx
    rw [mem_closedBall_zero_iff]
    by_contra hb
    exact hx (sub_eq_zero.mpr (hright (le_of_not_ge hb)).symm)
  refine ⟨ζ, hζ, ?_, ?_, fun x hx => hzero x (hx.trans_lt hRa),
    fun x hx => hone x (hbR.trans_le hx), ⟨ζ₀, hζ₀, fun _ => rfl⟩,
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsupp, ?_⟩
  · intro x
    exact ⟨(hleft (min_le_right ‖x‖ a)).symm.le.trans (hmono (min_le_left ‖x‖ a)),
      (hmono (le_max_left ‖x‖ b)).trans (hright (le_max_right ‖x‖ b)).le⟩
  · intro x
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    simpa only [NNReal.coe_ofNat] using norm_fderiv_le_of_lipschitz ℝ hlip (x₀ := x)
  · intro x hx
    exact (mem_closedBall_zero_iff.1 (hsupp hx)).trans_lt hbR

open MeasureTheory TopologicalSpace in
open scoped ENNReal in
/-- Smooth approximants to compactly supported weighted Sobolev data can be chosen
with supports in a common compact subset of the prescribed open set. -/
theorem exists_common_compact_smooth_approximation {d : ℕ} (U : Point d → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (ε : ℝ) (hε : 0 < ε) (f : Point d → ℝ)
    (g : Point d → Point d) (hw : IsWeakGradient f g)
    (hf : MemLp f 2 (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x / ε)))))
    (hg : MemLp g 2 (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x / ε)))))
    (K O : Set (Point d)) (hK : IsCompact K) (hO : IsOpen O) (hOc : IsCompact (closure O))
    (hKO : K ⊆ O) (hfs : tsupport f ⊆ K) :
    let μ := (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x / ε))))
    ∃ (w : ℕ → Point d → ℝ) (K' : Set (Point d)), IsCompact K' ∧ K' ⊆ O ∧
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (w n) ∧ tsupport (w n) ⊆ K') ∧
      Tendsto (fun n => eLpNorm (fun x => w n x - f x) 2 μ) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => gradient (w n) x - g x) 2 μ) atTop (𝓝 0) := by
  intro μ
  let ρ : Point d → ℝ := fun x => Real.exp (-U x / ε)
  have hρ : Continuous ρ :=
    Real.continuous_exp.comp (hU.continuous.neg.div continuous_const fun _ => hε.ne')
  have hρpos : ∀ x, 0 < ρ x := fun x => Real.exp_pos _
  -- The weak gradient vanishes almost everywhere off the support of the value.
  have hweak := Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hw
  have hfzero {x : Point d} (hx : x ∉ K) : f x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => hx (hfs hs))
  have hgzero : ∀ᵐ x ∂volume, x ∉ K → g x = 0 := by
    have h := hweak.ae_eq_zero_of_notMem_tsupport
    rw [Opens.coe_top, Measure.restrict_univ] at h
    filter_upwards [h] with x hx hxK
    have heq := hx (fun hs => hxK (hfs hs))
    exact (innerSL_inj (𝕜 := ℝ)).mp (by simpa only [map_zero] using heq)
  have hfK := memLp_restrict_of_memLp_withDensity hK hρ.continuousOn (fun x _ => hρpos x) hf
  have hgK := memLp_restrict_of_memLp_withDensity hK hρ.continuousOn (fun x _ => hρpos x) hg
  have hfvol : MemLp f 2 volume := by
    rw [memLp_iff, ← eLpNorm_restrict_eq_of_ae_compl_eq_zero (.of_forall fun _ => hfzero)]
    exact hfK.eLpNorm_lt_top
  have hgvol : MemLp g 2 volume := by
    rw [memLp_iff, ← eLpNorm_restrict_eq_of_ae_compl_eq_zero hgzero]
    exact hgK.eLpNorm_lt_top
  obtain ⟨u, huf, hug⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn_innerSL
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hfvol)
    (by simpa only [Opens.coe_top, Measure.restrict_univ] using hgvol) hweak
  simp only [Opens.coe_top, Measure.restrict_univ] at huf hug
  have huzero : ∀ᵐ x ∂volume, x ∉ K → TauCeti.W1p.value u x = 0 :=
    huf.mono fun _ hx hxK => hx.trans (hfzero hxK)
  obtain ⟨K', hK', hK'O, w, hwK', hwlim⟩ :=
    TauCeti.W1p.exists_isCompact_tendsto_ofTestFunctionₗ ENNReal.ofNat_ne_top u hK hO hKO huzero
  obtain ⟨hvlim, hglim⟩ := TauCeti.W1p.tendsto_iff_value_gradient.mp hwlim
  -- Both errors are supported almost everywhere in the same compact closure.
  obtain ⟨C, hC⟩ := hOc.bddAbove_image hρ.continuousOn
  have hμ : μ.restrict (closure O) ≤ ENNReal.ofReal C • volume.restrict (closure O) := by
    change (volume.withDensity (fun x => ENNReal.ofReal (ρ x))).restrict (closure O) ≤ _
    rw [restrict_withDensity isClosed_closure.measurableSet, ← withDensity_const]
    exact withDensity_mono ((ae_restrict_mem isClosed_closure.measurableSet).mono fun x hx =>
      ENNReal.ofReal_le_ofReal (hC (mem_image_of_mem ρ hx)))
  have hμac : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have htransfer {F : Type} [NormedAddCommGroup F] {v : ℕ → Point d → F}
      (hv : Tendsto (fun n => eLpNorm (v n) 2 volume) atTop (𝓝 0))
      (hs : ∀ n, ∀ᵐ x ∂volume, x ∉ closure O → v n x = 0) :
      Tendsto (fun n => eLpNorm (v n) 2 μ) atTop (𝓝 0) := by
    let M := (ENNReal.ofReal C) ^ (1 / (2 : ℝ≥0∞)).toReal
    have hM : M ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
    have hlim := ENNReal.Tendsto.const_mul hv (a := M) (Or.inr hM)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using hlim) (.of_forall fun _ => bot_le) (.of_forall fun n => ?_)
    rw [← eLpNorm_restrict_eq_of_ae_compl_eq_zero (hμac.ae_le (hs n))]
    exact (eLpNorm_le_of_measure_le_smul hμ).trans
      (mul_le_mul_of_nonneg_left (eLpNorm_restrict_le (v n) 2 volume (closure O)) bot_le)
  have hwout (n : ℕ) {x : Point d} (hx : x ∉ closure O) :
      x ∉ tsupport (w n : Point d → ℝ) := fun hs => hx (subset_closure (hK'O (hwK' n hs)))
  refine ⟨fun n => w n, K', hK', hK'O, fun n => ⟨(w n).contDiff, hwK' n⟩, ?_, ?_⟩
  · refine htransfer ?_ ?_
    · refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hvlim).congr fun n => ?_
      conv_lhs =>
        arg 3
        rw [Opens.coe_top, Measure.restrict_univ]
      exact eLpNorm_congr_ae
        ((TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (w n)).sub huf)
    · intro n
      filter_upwards with x hx
      rw [image_eq_zero_of_notMem_tsupport (hwout n hx),
        hfzero (fun hs => hx (subset_closure (hKO hs))), sub_zero]
  · refine htransfer ?_ ?_
    · refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp hglim).congr fun n => ?_
      conv_lhs =>
        arg 3
        rw [Opens.coe_top, Measure.restrict_univ]
      exact eLpNorm_congr_ae
        ((TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (w n)).sub hug)
    · intro n
      filter_upwards [hgzero] with x hgx hx
      rw [TauCeti.gradient_of_notMem_tsupport (hwout n hx),
        hgx (fun hs => hx (subset_closure (hKO hs))), sub_zero]

open MeasureTheory in
open scoped Laplacian RealInnerProductSpace in
/-- Square completion with the Gibbs density gives the ground-state identity.

The weighted-divergence calculation generalizes the private `weighted_square_identity`
in `Multiwell.Analytic.Coercivity` from noise in `(0, 1]` to every positive real noise.
-/
theorem gibbs_groundstate_identity {d : ℕ} (U : Point d → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (ε : ℝ) (hε : 0 < ε) (w : Point d → ℝ)
    (hw : ContDiff ℝ (⊤ : ℕ∞) w) (hc : HasCompactSupport w) :
    let μ := (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-U x / ε))))
    let Ψ := (fun x => ‖gradient U x‖ ^ 2 / (4 * ε) - Δ U x / 2)
    ε * (∫ x, ‖gradient w x‖ ^ 2 ∂μ) - (∫ x, Ψ x * w x ^ 2 ∂μ) =
        ε * (∫ x, ‖gradient w x - (w x / (2 * ε)) • gradient U x‖ ^ 2 ∂μ) ∧
      0 ≤ ε * (∫ x, ‖gradient w x - (w x / (2 * ε)) • gradient U x‖ ^ 2 ∂μ) := by
  intro μ Ψ
  refine ⟨?_, mul_nonneg hε.le (integral_nonneg fun x => sq_nonneg _)⟩
  change ε * (∫ x, ‖gradient w x‖ ^ 2 ∂μ) -
      (∫ x, (‖gradient U x‖ ^ 2 / (4 * ε) - Δ U x / 2) * w x ^ 2 ∂μ) = _
  let ρ : Point d → ℝ := fun x => Real.exp (-U x / ε)
  have hεne : ε ≠ 0 := hε.ne'
  have hU2 : ContDiff ℝ 2 U := hU.of_le
    (WithTop.coe_le_coe.2 le_top)
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hUd : Differentiable ℝ U := hU2.differentiable (by norm_num)
  have hwd : Differentiable ℝ w := hw1.differentiable (by norm_num)
  have hρc : Continuous ρ :=
    Real.continuous_exp.comp (hU.continuous.neg.div_const ε)
  -- Gibbs integrals as Lebesgue integrals against `ρ`
  have hconv : ∀ f : Point d → ℝ,
      ∫ x, f x ∂μ = ∫ x, ρ x * f x := by
    intro f
    simpa only [smul_eq_mul, ρ] using
      TauCeti.MeasureTheory.integral_withDensity_ofReal hρc.aemeasurable
        (Eventually.of_forall fun x => (Real.exp_pos (-U x / ε)).le) f
  have hgU1 : ContDiff ℝ 1 (gradient U) := hU2.gradient_right (by norm_num)
  have hgUc : Continuous (gradient U) := hgU1.continuous
  have hgwc : Continuous (gradient w) := hw1.continuous_gradient one_ne_zero
  have hΔc : Continuous (Δ U) := hU2.continuous_laplacian
  -- compact support and integrability
  have hw0 : ∀ x, x ∉ tsupport w → w x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hint : ∀ F : Point d → ℝ, Continuous F →
      (∀ x, x ∉ tsupport w → F x = 0) → Integrable F := fun F hF h0 =>
    hF.integrable_of_support_subset_isCompact hc.isCompact
      (Function.support_subset_iff'.2 h0)
  -- Expand the weighted divergence of `w² ∇U`.
  let W : Point d → ℝ := fun y => U y / ε
  let X : Point d → Point d :=
    fun y => (w y ^ 2) • gradient U y
  let A : Point d → ℝ := fun x =>
    ρ x * (w x ^ 2 * Δ U x - w x ^ 2 / ε * ‖gradient U x‖ ^ 2 +
      2 * w x * ⟪gradient w x, gradient U x⟫)
  have hW : ContDiff ℝ 1 W := (hU2.of_le (by norm_num)).div_const _
  have hX : ContDiff ℝ 1 X := (hw1.pow 2).smul hgU1
  have hdiv : ∀ x, A x =
      (LinearMap.trace ℝ _ (fderiv ℝ X x).toLinearMap - fderiv ℝ W x (X x)) *
        Real.exp (-W x) := by
    intro x
    have hΔ : LinearMap.trace ℝ _ (fderiv ℝ (gradient U) x).toLinearMap = Δ U x := by
      rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
        TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]
    have hW' : fderiv ℝ W x = ε⁻¹ • fderiv ℝ U x := by
      change fderiv ℝ (fun y => U y / ε) x = _
      simp_rw [div_eq_inv_mul]
      exact fderiv_const_mul (hUd x) _
    have hexp : Real.exp (-W x) = ρ x := by simp only [W, ρ, neg_div]
    rw [hexp]
    dsimp only [X]
    rw [TauCeti.trace_fderiv_smul (χ := fun y => w y ^ 2) ((hwd x).pow 2)
      (hgU1.differentiable one_ne_zero x), hΔ, hW', fderiv_fun_pow 2 (hwd x)]
    simp only [A, Nat.reduceSub, pow_one, smul_apply, smul_eq_mul,
      map_smul, ← inner_gradient_left, real_inner_self_eq_norm_sq]
    ring
  have hAc : Continuous A := by dsimp only [A]; fun_prop
  have hXc : HasCompactSupport X := by
    have hwc : HasCompactSupport (fun y => w y ^ 2) :=
      hc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    exact hwc.smul_right
  have hS0 : ∫ x, A x = 0 :=
    (integral_congr_ae (Eventually.of_forall hdiv)).trans
      (TauCeti.integral_trace_fderiv_sub_fderiv_mul_exp_neg_eq_zero hW hX hXc)
  -- the pointwise identity
  have hkey : ∀ x,
      ε * (ρ x * ‖gradient w x - (w x / (2 * ε)) • gradient U x‖ ^ 2) =
      ε * (ρ x * ‖gradient w x‖ ^ 2) -
        ρ x * ((‖gradient U x‖ ^ 2 / (4 * ε) - Δ U x / 2) * w x ^ 2) -
        A x / 2 := by
    intro x
    rw [norm_sub_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs,
      ← real_inner_self_eq_norm_sq (gradient w x)]
    dsimp only [A]
    field_simp [hεne]
    ring
  have hF1 : Integrable fun x => ε * (ρ x * ‖gradient w x‖ ^ 2) :=
    hint _ (by fun_prop) fun x hx => by
      simp [TauCeti.gradient_of_notMem_tsupport hx]
  have hF2 : Integrable fun x =>
      ρ x * ((‖gradient U x‖ ^ 2 / (4 * ε) - Δ U x / 2) * w x ^ 2) :=
    hint _ (by fun_prop) fun x hx => by simp [hw0 x hx]
  have hF3 : Integrable fun x => A x / 2 :=
    (hint A hAc fun x hx => by simp [A, hw0 x hx]).div_const _
  rw [hconv, hconv, hconv, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hF1 hF2, integral_congr_ae (Eventually.of_forall hkey),
    integral_sub (f := fun x => ε * (ρ x * ‖gradient w x‖ ^ 2) -
        ρ x * ((‖gradient U x‖ ^ 2 / (4 * ε) - Δ U x / 2) * w x ^ 2))
      (hF1.sub hF2) hF3, integral_div, hS0, zero_div, sub_zero]

open MeasureTheory in
open scoped ENNReal Laplacian in
/-- The ground-state form controls the weighted potential term after exterior localization. -/
theorem exterior_groundstate_bound {d : ℕ} (U : MorsePotential d) (R : ℝ) (_hR : 1 ≤ R)
    (hconf : ∀ x : Point d, R ≤ ‖x‖ → 1 ≤ ‖gradient U.U x‖ ^ 2 / 4 - Δ U.U x / 2)
    (ζ : Point d → ℝ) (hζ : ContDiff ℝ (⊤ : ℕ∞) ζ) (hb : ∀ x, ζ x ∈ Icc (0 : ℝ) 1)
    (hgζ : ∃ C : ℝ, ∀ x, ‖gradient ζ x‖ ≤ C) (hs : tsupport ζ ⊆ {x | R ≤ ‖x‖}) :
    ∀ (ε : Noise) (f : Point d → ℝ) (g : Point d → Point d), MemWeightedH1 U.U ε f g →
      let Ψ := (fun x => ‖gradient U.U x‖ ^ 2 / (4 * (ε : ℝ)) - Δ U.U x / 2)
      (∫ x, Ψ x * (ζ x) ^ 2 * (f x) ^ 2 ∂gibbs U.U ε) ≤
          (ε : ℝ) * (∫ x, ‖ζ x • g x + f x • gradient ζ x‖ ^ 2 ∂gibbs U.U ε) ∧
        (∀ x ∈ tsupport ζ, 1 ≤ Ψ x) ∧
        Integrable (fun x => Ψ x * (ζ x) ^ 2 * (f x) ^ 2) (gibbs U.U ε) := by
  intro ε f g hf Ψ
  let μ := gibbs U.U ε
  let : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have hΨ (x : Point d) (hx : x ∈ tsupport ζ) : 1 ≤ Ψ x := by
    have hεle : 4 * (ε : ℝ) ≤ 4 := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ε.property.2 (by norm_num : 0 ≤ (4 : ℝ))
    refine (hconf x (hs hx)).trans (sub_le_sub_right ?_ _)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (by norm_num) ε.property.1) hεle
  have hU2 : ContDiff ℝ 2 U.U := U.smooth.of_le (WithTop.coe_le_coe.2 le_top)
  have hΨc : Continuous Ψ :=
    ((hU2.continuous_gradient (by norm_num)).norm.pow 2 |>.div_const _).sub
      (hU2.continuous_laplacian.div_const _)
  let A (v : Point d → ℝ) (x : Point d) := Ψ x * ζ x ^ 2 * v x ^ 2
  have hA₀ (v : Point d → ℝ) (x : Point d) : 0 ≤ A v x := by
    by_cases hx : x ∈ tsupport ζ
    · exact mul_nonneg (mul_nonneg (zero_le_one.trans (hΨ x hx)) (sq_nonneg _)) (sq_nonneg _)
    · simp only [A, image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0),
        mul_zero, zero_mul, le_refl]
  -- The empty ball family gives global compactly supported approximants.
  obtain ⟨φ, hφ, hlim⟩ := Analytic.exists_smooth_tests_tendsto U.U U.smooth
    (fun i : Empty => i.elim) (fun _ : Empty => 1) (fun i => i.elim)
    (fun i => i.elim) ε f g ⟨hf, by simp [closedBallUnion]⟩
  have hv : Tendsto (fun n => eLpNorm (φ n - f) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ => bot_le) (.of_forall fun _ => le_self_add)
  have hg : Tendsto (fun n => eLpNorm (gradient (φ n) - g) 2 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ => bot_le) (.of_forall fun _ => le_add_self)
  let w (n : ℕ) (x : Point d) := ζ x * φ n x
  have hw (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (w n) := hζ.mul (hφ n).1
  have hwc (n : ℕ) : HasCompactSupport (w n) := (hφ n).2.1.mul_left (f := ζ)
  have hgw (n : ℕ) (x : Point d) :
      gradient (w n) x = ζ x • gradient (φ n) x + φ n x • gradient ζ x := by
    simpa only [w, RCLike.conj_to_real] using TauCeti.gradient_fun_mul
      (hζ.differentiable (by simp) x) ((hφ n).1.differentiable (by simp) x)
  let G (x : Point d) := ζ x • g x + f x • gradient ζ x
  obtain ⟨C, hC⟩ := hgζ
  have hz (x : Point d) : ‖ζ x‖ ≤ 1 :=
    (Real.norm_of_nonneg (hb x).1).trans_le (hb x).2
  have hzm : AEStronglyMeasurable ζ μ := hζ.continuous.aestronglyMeasurable
  have hzgm : AEStronglyMeasurable (gradient ζ) μ :=
    (hζ.continuous_gradient (by simp)).aestronglyMeasurable
  have hleft (v : Point d → Point d) (x : Point d) : ‖ζ x • v x‖ ≤ 1 * ‖v x‖ := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hz x) (norm_nonneg _)
  have hright (v : Point d → ℝ) (x : Point d) : ‖v x • gradient ζ x‖ ≤ C * ‖v x‖ := by
    rw [norm_smul, mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)
  have hG : MemLp G 2 μ :=
    (hf.2.2.of_le_mul (hzm.smul hf.2.2.aestronglyMeasurable) (.of_forall (hleft g))).add
      (hf.2.1.of_le_mul (hf.2.1.aestronglyMeasurable.smul hzgm) (.of_forall (hright f)))
  have hgrad : Tendsto (fun n => eLpNorm (gradient (w n) - G) 2 μ) atTop (𝓝 0) := by
    have hlimC := ENNReal.Tendsto.const_mul hv (a := ENNReal.ofReal C)
      (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero, add_zero] using hg.add hlimC)
      (.of_forall fun _ => bot_le) (.of_forall fun n => ?_)
    let a (x : Point d) := ζ x • (gradient (φ n) x - g x)
    let b (x : Point d) := (φ n x - f x) • gradient ζ x
    have heq : gradient (w n) - G = a + b := by
      funext x
      simp only [Pi.sub_apply, hgw, G, Pi.add_apply, a, b, smul_sub, sub_smul]
      abel
    have ham : AEStronglyMeasurable a μ :=
      hzm.smul (((hφ n).1.continuous_gradient (by simp)).aestronglyMeasurable.sub
        hf.2.2.aestronglyMeasurable)
    have hbm : AEStronglyMeasurable b μ :=
      (((hφ n).1.continuous.aestronglyMeasurable).sub hf.2.1.aestronglyMeasurable).smul hzgm
    have ha := eLpNorm_le_mul_eLpNorm_of_ae_le_mul ham
      (.of_forall (hleft (gradient (φ n) - g))) 2
    have hb' := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hbm (.of_forall (hright (φ n - f))) 2
    rw [heq]
    exact (eLpNorm_add_le (by norm_num)).trans
      (add_le_add (by simpa only [ENNReal.ofReal_one, one_mul] using ha) hb')
  let E (v : Point d → Point d) := (ε : ℝ) * ∫ x, ‖v x‖ ^ 2 ∂μ
  have hGi (n : ℕ) : Integrable (fun x => ‖gradient (w n) x‖ ^ 2) μ :=
    ((hw n).continuous_gradient (by simp)).integrable_norm_sq_of_hasCompactSupport
      (hwc n).gradient
  have hE : Tendsto (fun n => E (gradient (w n))) atTop (𝓝 (E G)) :=
    (tendsto_integral_of_L1' (fun x => ‖G x‖ ^ 2) (.of_forall hGi)
      (tendsto_eLpNorm_norm_sq_sub hG hgrad)).const_mul _
  have hAc (n : ℕ) : Continuous (A (φ n)) :=
    (hΨc.mul (hζ.continuous.pow 2)).mul ((hφ n).1.continuous.pow 2)
  have hAi (n : ℕ) : Integrable (A (φ n)) μ :=
    (hAc n).integrable_of_hasCompactSupport
      (((hφ n).2.1.comp_left (g := fun r : ℝ => r ^ 2) (by norm_num)).mul_left
        (f := fun x => Ψ x * ζ x ^ 2))
  have hest (n : ℕ) : (∫ x, A (φ n) x ∂μ) ≤ E (gradient (w n)) := by
    have hi := gibbs_groundstate_identity U.U U.smooth ε ε.property.1 (w n) (hw n) (hwc n)
    have hi' : 0 ≤ E (gradient (w n)) - (∫ x, Ψ x * w n x ^ 2 ∂μ) :=
      hi.1.symm ▸ hi.2
    simpa only [w, mul_pow, ← mul_assoc, A] using sub_nonneg.mp hi'
  -- Pass the nonnegative potential integrals along an almost-everywhere convergent subsequence.
  obtain ⟨k, hk, hkae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hv).exists_seq_tendsto_ae
  let B (n : ℕ) (x : Point d) := ENNReal.ofReal (A (φ (k n)) x)
  have hliminf : (fun x => liminf (fun n => B n x) atTop) =ᵐ[μ]
      (fun x => ENNReal.ofReal (A f x)) := by
    filter_upwards [hkae] with x hx
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((hx.pow 2).const_mul (Ψ x * ζ x ^ 2))).liminf_eq
  have hbound : (∫⁻ x, ENNReal.ofReal (A f x) ∂μ) ≤ ENNReal.ofReal (E G) := calc
    _ = ∫⁻ x, liminf (fun n => B n x) atTop ∂μ := lintegral_congr_ae hliminf.symm
    _ ≤ liminf (fun n => ∫⁻ x, B n x ∂μ) atTop :=
      Analytic.fatou_lintegral μ B
        (fun n => (ENNReal.continuous_ofReal.comp (hAc (k n))).aemeasurable)
    _ ≤ liminf (fun n => ENNReal.ofReal (E (gradient (w (k n))))) atTop := by
      refine liminf_le_liminf (.of_forall fun n => ?_)
      rw [show (∫⁻ x, B n x ∂μ) = ENNReal.ofReal (∫ x, A (φ (k n)) x ∂μ) from
        (ofReal_integral_eq_lintegral_ofReal (hAi _) (.of_forall (hA₀ _))).symm]
      exact ENNReal.ofReal_le_ofReal (hest _)
    _ = ENNReal.ofReal (E G) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (hE.comp hk.tendsto_atTop)).liminf_eq
  have hAf : Integrable (A f) μ :=
    ⟨(hΨc.aestronglyMeasurable.mul (hzm.pow 2)).mul (hf.2.1.aestronglyMeasurable.pow 2),
      (hasFiniteIntegral_iff_ofReal (.of_forall (hA₀ f))).2
        (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨?_, hΨ, hAf⟩
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ε.property.1.le
    (integral_nonneg fun x => sq_nonneg ‖G x‖))).mp
  rw [ofReal_integral_eq_lintegral_ofReal hAf (.of_forall (hA₀ f))]
  exact hbound

open MeasureTheory in
open scoped Laplacian in
/-- The exterior mass is controlled by energy with the cutoff error confined to the annulus. -/
theorem annular_cutoff_bound {d : ℕ} (U : MorsePotential d) (R : ℝ) (hR : 1 ≤ R)
    (hconf : ∀ x : Point d, R ≤ ‖x‖ → 1 ≤ ‖gradient U.U x‖ ^ 2 / 4 - Δ U.U x / 2) :
    ∀ (ε : Noise) (f : Point d → ℝ) (g : Point d → Point d), MemWeightedH1 U.U ε f g →
      (∫ x in {x : Point d | R + 1 < ‖x‖}, f x ^ 2 ∂gibbs U.U ε) ≤
        2 * gibbsEnergy U.U ε g g + 8 * (ε : ℝ) *
          (∫ x in {x : Point d | R < ‖x‖ ∧ ‖x‖ < R + 1}, f x ^ 2 ∂gibbs U.U ε) := by
  intro ε f g hf
  classical
  obtain ⟨ζ, hζ, hb, hgζ, hzero, hone, _⟩ :=
    exists_smooth_radial_cutoff U.dim_pos R hR
  have hs : tsupport ζ ⊆ {x | R ≤ ‖x‖} := by
    refine closure_minimal ?_ (isClosed_le continuous_const continuous_norm)
    intro x hx
    exact le_of_not_gt fun h => hx ((hzero x h.le).eq_of_nhds)
  obtain ⟨hground, hΨ, hΨi⟩ :=
    exterior_groundstate_bound U R hR hconf ζ hζ hb ⟨2, hgζ⟩ hs ε f g hf
  let Ψ := fun x => ‖gradient U.U x‖ ^ 2 / (4 * (ε : ℝ)) - Δ U.U x / 2
  let A := {x : Point d | R < ‖x‖ ∧ ‖x‖ < R + 1}
  have hAm : MeasurableSet A :=
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (isOpen_lt continuous_norm continuous_const).measurableSet
  have hnonneg (x : Point d) : 0 ≤ Ψ x * ζ x ^ 2 * f x ^ 2 := by
    by_cases hx : x ∈ tsupport ζ
    · exact mul_nonneg (mul_nonneg (zero_le_one.trans (hΨ x hx)) (sq_nonneg _))
        (sq_nonneg _)
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_pow two_ne_zero,
        mul_zero, zero_mul, le_refl]
  have htail : (∫ x in {x : Point d | R + 1 < ‖x‖}, f x ^ 2 ∂gibbs U.U ε) ≤
      ∫ x, Ψ x * ζ x ^ 2 * f x ^ 2 ∂gibbs U.U ε := by
    rw [← integral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet]
    refine integral_mono_of_nonneg ?_ hΨi (.of_forall fun x => ?_)
    · exact .of_forall fun x => indicator_nonneg (fun _ _ => sq_nonneg _) x
    · by_cases hx : x ∈ {x : Point d | R + 1 < ‖x‖}
      · have hz : ζ x = 1 := (hone x (le_of_lt hx)).eq_of_nhds
        have hxζ : x ∈ tsupport ζ := subset_closure (by
          simpa only [mem_support, hz] using (one_ne_zero : (1 : ℝ) ≠ 0))
        simpa only [indicator_of_mem hx, hz, one_pow, mul_one, one_mul] using
          mul_le_mul_of_nonneg_right (hΨ x hxζ) (sq_nonneg (f x))
      · simpa only [indicator_of_notMem hx] using hnonneg x
  have hgradzero (x : Point d) (hx : x ∉ A) : gradient ζ x = 0 := by
    by_cases h : ‖x‖ ≤ R
    · exact (hzero x h).gradient_eq.trans (gradient_fun_const x 0)
    · have h' : R + 1 ≤ ‖x‖ := le_of_not_gt fun h' => hx ⟨lt_of_not_ge h, h'⟩
      exact (hone x h').gradient_eq.trans (gradient_fun_const x 1)
  have hleft (x : Point d) : ‖ζ x • g x‖ ^ 2 ≤ ‖g x‖ ^ 2 := by
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [norm_smul]
    have hz : ‖ζ x‖ ≤ 1 := (Real.norm_of_nonneg (hb x).1).trans_le (hb x).2
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hz (norm_nonneg (g x))
  have hright (x : Point d) : ‖f x • gradient ζ x‖ ^ 2 ≤
      4 * A.indicator (fun x => f x ^ 2) x := by
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have hsq : ‖gradient ζ x‖ ^ 2 ≤ (2 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hgζ x) 2
      norm_num only at hsq
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hsq (sq_nonneg (f x))
    · simp only [hgradzero x hx, smul_zero, norm_zero, zero_pow two_ne_zero,
        indicator_of_notMem hx, mul_zero, le_refl]
  have henergy : (∫ x, ‖ζ x • g x + f x • gradient ζ x‖ ^ 2 ∂gibbs U.U ε) ≤
      2 * (∫ x, ‖g x‖ ^ 2 ∂gibbs U.U ε) + 8 * (∫ x in A, f x ^ 2 ∂gibbs U.U ε) := by
    rw [← integral_indicator hAm, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hf.2.2.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0) |>.const_mul 2)
        (hf.2.1.integrable_sq.indicator hAm |>.const_mul 8)]
    refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _) ?_
      (.of_forall fun x => ?_)
    · exact (hf.2.2.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0) |>.const_mul 2).add
        (hf.2.1.integrable_sq.indicator hAm |>.const_mul 8)
    · have hsum := (pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le (ζ x • g x) (f x • gradient ζ x)) 2).trans add_sq_le
      have hsum' : ‖ζ x • g x + f x • gradient ζ x‖ ^ 2 ≤
          2 * ‖ζ x • g x‖ ^ 2 + 2 * ‖f x • gradient ζ x‖ ^ 2 := by
        simpa only [mul_add] using hsum
      linarith only [hsum', hleft x, hright x]
  have hfinal := htail.trans (hground.trans
    (mul_le_mul_of_nonneg_left henergy ε.property.1.le))
  refine hfinal.trans_eq ?_
  simp only [gibbsEnergy, real_inner_self_eq_norm_sq, A]
  ring

open MeasureTheory in
open scoped Laplacian in
/-- The annular tail estimate for every weighted Sobolev function. -/
theorem annular_tail_bound {d : ℕ} (U : MorsePotential d) (R : ℝ) (hR : 1 ≤ R)
    (hconf : ∀ x : Point d, R ≤ ‖x‖ → 1 ≤ ‖gradient U.U x‖ ^ 2 / 4 - Δ U.U x / 2) :
    ∀ (ε : Noise) (f : Point d → ℝ) (g : Point d → Point d), MemWeightedH1 U.U ε f g →
      (∫ x in {x : Point d | R + 1 < ‖x‖}, f x ^ 2 ∂gibbs U.U ε) ≤
        2 * gibbsEnergy U.U ε g g + 8 * (ε : ℝ) *
          (∫ x in {x : Point d | R < ‖x‖ ∧ ‖x‖ < R + 1}, f x ^ 2 ∂gibbs U.U ε) := by
  exact annular_cutoff_bound U R hR hconf

end EyringKramer.Multiwell.Spectral
