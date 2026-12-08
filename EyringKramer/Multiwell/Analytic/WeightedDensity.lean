/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, The Tau Ceti contributors
-/
module

public import EyringKramer.Multiwell.Foundations.BallUnions
public import EyringKramer.Multiwell.Foundations.WeightedSobolev
import EyringKramer.Multiwell.Analytic.TraceDensity
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Poisson.Density
import EyringKramer.Poisson.Sobolev
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Measure.WithDensity.Compact

/-!
# Weighted Sobolev spaces with zero values on balls

Smooth tests supported away from finitely many disjoint closed balls are dense in the
zero-on-balls space. A finite cutoff decomposition reduces the local approximation to one
ball at a time. Radial truncation and the compact Gibbs bounds give weighted convergence.
-/

public noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Analytic

-- The hypotheses describe the ball family. Membership uses the union as a set.
set_option linter.unusedVariables false in
/-- The zero-on-balls submodule imposes Lebesgue almost-everywhere vanishing on the union,
and the Gibbs and Lebesgue measures are comparable on bounded measurable sets. -/
theorem weighted_zero_ball_space {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) {ι : Type} [Finite ι]
    (m : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hF : Pairwise fun i j => Disjoint (Metric.ball (m i) (r i)) (Metric.ball (m j) (r j)))
    (ε : Ioc (0 : ℝ) 1) :
    (∀ J : H1Jet U ε,
      J ∈ weightedH1ZeroOn hU.continuous.measurable ε (closedBallUnion m r univ) ↔
        J ∈ weightedH1 hU.continuous.measurable ε ∧
          ∀ᵐ x ∂volume, x ∈ closedBallUnion m r univ → jetValue J x = 0) ∧
    ∀ (S : Set (EuclideanSpace ℝ (Fin d))), Bornology.IsBounded S → MeasurableSet S →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ENNReal.ofReal c • volume.restrict S ≤ (gibbs U ε).restrict S ∧
        (gibbs U ε).restrict S ≤ ENNReal.ofReal C • volume.restrict S := by
  refine ⟨fun _ => Iff.rfl, ?_⟩
  intro S hSb hS
  have hK := hSb.isCompact_closure
  have hρ := (continuous_gibbsDensity hU.continuous ε).continuousOn (s := closure S)
  obtain ⟨c, hc, hcρ⟩ := hK.exists_forall_le' hρ (fun x _ => gibbsDensity_pos U ε x)
  obtain ⟨C, hC⟩ := hK.bddAbove_image hρ
  refine ⟨c, max 1 C, hc, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  have hμ : gibbs U ε = volume.withDensity (fun x => ENNReal.ofReal (gibbsDensity U ε x)) :=
    (gibbs_form_eq U hU ε 0 0 0 0).2.1
  rw [hμ, restrict_withDensity hS]
  constructor <;> rw [← withDensity_const] <;> apply withDensity_mono
  · exact (ae_restrict_mem hS).mono fun x hx =>
      ENNReal.ofReal_le_ofReal (hcρ x (subset_closure hx))
  · exact (ae_restrict_mem hS).mono fun x hx => ENNReal.ofReal_le_ofReal
      ((hC (mem_image_of_mem _ (subset_closure hx))).trans (le_max_right _ _))


section Density

variable {d : ℕ}

private local instance (priority := 1100) densityContinuousSMul : ContinuousSMul ℝ (EuclideanSpace ℝ
  (Fin d)) :=
  inferInstance

private theorem density_weak_mul {u : (EuclideanSpace ℝ (Fin d)) → ℝ} {g : (EuclideanSpace ℝ (Fin
  d)) → (EuclideanSpace ℝ (Fin d))} (hu : IsWeakGradient u g)
    {θ : (EuclideanSpace ℝ (Fin d)) → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) :
    IsWeakGradient (fun x => θ x * u x)
      (fun x => θ x • g x + u x • gradient θ x) := by
  apply Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
  simpa only [smul_eq_mul] using
    (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hu).contDiff_smul_gradient hθ

-- The localized estimates below adapt the private calculations in Poisson/Density.lean
-- (Apache-2.0, Benny Avelin). The approximation inputs themselves are its public
-- Poisson.Sobolev APIs; no terminal or potential assumptions enter these calculations.
private abbrev h1Seminorm (μ : Measure (EuclideanSpace ℝ (Fin d))) (u : (EuclideanSpace ℝ (Fin d)) →
  ℝ) (g : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  eLpNorm u 2 μ + eLpNorm g 2 μ

private theorem h1Seminorm_add_le (μ : Measure (EuclideanSpace ℝ (Fin d))) (u v : (EuclideanSpace ℝ
  (Fin d)) → ℝ) (g h : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))) :
    h1Seminorm μ (u + v) (g + h) ≤ h1Seminorm μ u g + h1Seminorm μ v h :=
  (add_le_add (eLpNorm_add_le (by norm_num)) (eLpNorm_add_le (by norm_num))).trans_eq
    (add_add_add_comm _ _ _ _)

private theorem h1Seminorm_sub_le (μ : Measure (EuclideanSpace ℝ (Fin d))) (u v w : (EuclideanSpace
  ℝ (Fin d)) → ℝ) (g h k : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))) :
    h1Seminorm μ (u - w) (g - k) ≤ h1Seminorm μ (u - v) (g - h) +
      h1Seminorm μ (v - w) (h - k) := by
  simpa only [sub_add_sub_cancel] using h1Seminorm_add_le μ (u - v) (v - w) (g - h) (h - k)

private abbrev cutoffGradient (θ u : (EuclideanSpace ℝ (Fin d)) → ℝ) (g : (EuclideanSpace ℝ (Fin d))
  → (EuclideanSpace ℝ (Fin d))) : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) :=
  θ • g + u • gradient θ

/-- Localizing the two Sobolev components only uses their norms on the cutoff's support. -/
private theorem cutoff_pair_estimate {θ : (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hc : HasCompactSupport θ) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ {u : (EuclideanSpace ℝ (Fin d)) → ℝ} {g : (EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d))},
      MemLp u 2 (volume.restrict (tsupport θ)) → MemLp g 2 (volume.restrict (tsupport θ)) →
      MemLp (θ * u) 2 volume ∧ MemLp (cutoffGradient θ u g) 2 volume ∧
        h1Seminorm volume (θ * u) (cutoffGradient θ u g) ≤
          C * h1Seminorm (volume.restrict (tsupport θ)) u g := by
  let S := tsupport θ
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict S
  have hS : MeasurableSet S := (isClosed_tsupport θ).measurableSet
  obtain ⟨A, hA⟩ := hθ.continuous.norm.bddAbove_range_of_hasCompactSupport hc.norm
  obtain ⟨B, _, _, hB⟩ :=
    (hθ.of_le (by simp)).exists_abs_le_and_norm_gradient_le hc
  have term_bound {F G : Type} [NormedAddCommGroup F] [NormedAddCommGroup G]
      {f : (EuclideanSpace ℝ (Fin d)) → F} {v : (EuclideanSpace ℝ (Fin d)) → G} {M : ℝ} (hf :
        AEStronglyMeasurable f μ)
      (hv : MemLp v 2 μ) (hs : Function.support f ⊆ S)
      (h : ∀ x, ‖f x‖ ≤ M * ‖v x‖) :
      MemLp f 2 volume ∧ eLpNorm f 2 volume ≤ ENNReal.ofReal M * eLpNorm v 2 μ := by
    have hm := (hv.of_le_mul hf (.of_forall h)).of_restrict_of_support_subset
      hS.nullMeasurableSet hs
    refine ⟨hm, ?_⟩
    rw [← eLpNorm_restrict_eq_of_support_subset hm.aestronglyMeasurable hs]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf (.of_forall h) 2
  refine ⟨ENNReal.ofReal A + ENNReal.ofReal B,
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩, ?_⟩
  intro u g hu hg
  have hθm : AEStronglyMeasurable θ μ := hθ.continuous.aestronglyMeasurable
  have hgm : AEStronglyMeasurable (gradient θ) μ :=
    (hθ.continuous_gradient (by simp)).aestronglyMeasurable
  have hvs : Function.support (θ * u) ⊆ S :=
    (subset_tsupport (θ * u)).trans (tsupport_mul_subset_left (f := θ) (g := u))
  obtain ⟨hv, hvle⟩ := term_bound (hθm.mul hu.aestronglyMeasurable) hu hvs (M := A)
    (fun x => by
      change ‖θ x * u x‖ ≤ A * ‖u x‖
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hA (mem_range_self x)) (norm_nonneg _))
  obtain ⟨hg₁, hg₁le⟩ := term_bound (f := θ • g) (v := g)
    (hθm.smul hg.aestronglyMeasurable) hg
    ((subset_tsupport _).trans (tsupport_smul_subset_left θ g)) (M := A) (fun x => by
      rw [Pi.smul_apply', norm_smul]
      exact mul_le_mul_of_nonneg_right (hA (mem_range_self x)) (norm_nonneg _))
  have hs : Function.support (u • gradient θ) ⊆ S := by
    intro x hx
    by_contra hxθ
    exact hx (by rw [Pi.smul_apply', TauCeti.gradient_of_notMem_tsupport hxθ, smul_zero])
  obtain ⟨hg₂, hg₂le⟩ := term_bound (hu.aestronglyMeasurable.smul hgm) hu hs (M := B)
    (fun x => by
      rw [Pi.smul_apply', norm_smul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _))
  refine ⟨hv, hg₁.add hg₂, ?_⟩
  calc
    _ ≤ ENNReal.ofReal A * eLpNorm u 2 μ +
        (ENNReal.ofReal A * eLpNorm g 2 μ + ENNReal.ofReal B * eLpNorm u 2 μ) :=
      add_le_add hvle ((eLpNorm_add_le (by norm_num)).trans (add_le_add hg₁le hg₂le))
    _ = (ENNReal.ofReal A + ENNReal.ofReal B) * eLpNorm u 2 μ +
        ENNReal.ofReal A * eLpNorm g 2 μ := by
      rw [add_mul]
      ac_rfl
    _ ≤ _ := by
      rw [mul_add]
      gcongr
      exact le_add_right le_rfl

private theorem exists_mollified_approximation {W : Opens (EuclideanSpace ℝ (Fin d))} {u :
  (EuclideanSpace ℝ (Fin d)) → ℝ} {g : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))}
    (hug : IsWeakGradient u g) (hu : MemLp u 2 volume) (hg : MemLp g 2 volume)
    (hc : HasCompactSupport u) (hs : tsupport u ⊆ W) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ φ : (EuclideanSpace ℝ (Fin d)) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ W ∧
      h1Seminorm volume (φ - u) (gradient φ - g) ≤ δ := by
  let ρ : ℕ → ContDiffBump (0 : (EuclideanSpace ℝ (Fin d))) := ContDiffBump.shrinking zero_lt_one
  let φ (n : ℕ) := convolution ((ρ n).normed volume) u
    (ContinuousLinearMap.lsmul ℝ ℝ) volume
  let G (n : ℕ) := convolution ((ρ n).normed volume) g
    (ContinuousLinearMap.lsmul ℝ ℝ) volume
  obtain ⟨hφ, ht⟩ := Poisson.sobolev_mollification ρ
    (ContDiffBump.tendsto_rOut_shrinking zero_lt_one)
    W u g hug hu hg hc hs
  have hclose : ∀ᶠ n in atTop, h1Seminorm volume (φ n - u) (G n - g) ≤ δ :=
    ENNReal.tendsto_nhds_zero.mp ht δ hδ
  obtain ⟨n, ⟨hn, hnc, hns, hnw⟩, hna⟩ := (hφ.and hclose).exists
  have hweak : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) (φ n)
      (fun x => innerSL ℝ (gradient (φ n) x)) :=
    TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hn.of_le (by simp)).contDiffOn
  have heq : G n =ᵐ[volume] gradient (φ n) := by
    have h := (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hnw).ae_eq hweak
    rw [Opens.coe_top, Measure.restrict_univ] at h
    filter_upwards [h] with x hx
    exact (innerSL_inj (𝕜 := ℝ)).mp hx
  refine ⟨φ n, hn, hnc, hns, ?_⟩
  rw [h1Seminorm, eLpNorm_congr_ae (heq.symm.sub EventuallyEq.rfl)]
  exact hna

/-- Localize the zero-trace approximants before mollifying in the prescribed open set. -/
private theorem exists_smooth_terminal_approximation {D O : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsSmoothBoundedDomain D) (hO : IsOpen O)
    {u : (EuclideanSpace ℝ (Fin d)) → ℝ} {g : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin
      d))} (hu : Poisson.MemH1LocOn ⊤ u g)
    (hz : ∀ᵐ x, x ∈ D → u x = 0)
    {θ : (EuclideanSpace ℝ (Fin d)) → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ O) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ φ : (EuclideanSpace ℝ (Fin d)) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ O \ closure D ∧
      h1Seminorm volume (φ - θ * u) (gradient φ - cutoffGradient θ u g) ≤ δ := by
  obtain ⟨uN, gN, hN, ht⟩ := Poisson.local_zero_trace_density D hD u g hu hz
  obtain ⟨C, hC, hcut⟩ := cutoff_pair_estimate hθ hc
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict (tsupport θ)
  let v (n : ℕ) : (EuclideanSpace ℝ (Fin d)) → ℝ := θ * uN n
  let G (n : ℕ) : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)) := cutoffGradient θ (uN n)
    (gN n)
  obtain ⟨hu₂, hg₂⟩ := hu.2 _ hc (subset_univ _)
  have hbound (n : ℕ) : h1Seminorm volume (v n - θ * u) (G n - cutoffGradient θ u g) ≤
      C * h1Seminorm μ (uN n - u) (gN n - g) := by
    obtain ⟨hvn, hgn⟩ := (hN n).1.2 _ hc (subset_univ _)
    have hb := (hcut (hvn.sub hu₂) (hgn.sub hg₂)).2.2
    simpa only [v, G, cutoffGradient, mul_sub, smul_sub, sub_smul, add_sub_add_comm] using hb
  have hlim : Tendsto (fun n => h1Seminorm volume (v n - θ * u)
      (G n - cutoffGradient θ u g)) atTop (𝓝 0) := by
    have ht' := ENNReal.Tendsto.const_mul (ht _ hc) (a := C) (Or.inr hC)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using ht') (.of_forall fun _ => bot_le) (.of_forall hbound)
  have hhalf : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
  obtain ⟨n, hn⟩ := (ENNReal.tendsto_nhds_zero.mp hlim _ hhalf).exists
  obtain ⟨hvn, hgn⟩ := (hN n).1.2 _ hc (subset_univ _)
  obtain ⟨hv, hG, _⟩ := hcut hvn hgn
  have hw : IsWeakGradient (v n) (G n) :=
    density_weak_mul (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr (hN n).1.1) hθ
  have hsupport : tsupport (v n) ⊆ O \ closure D := by
    intro x hx
    refine ⟨hs (tsupport_mul_subset_left hx), fun hxD => ?_⟩
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    filter_upwards [eventually_nhdsSet_iff_forall.mp (hN n).2 x hxD] with y hy
    simp only [v, Pi.mul_apply, hy, mul_zero, Pi.zero_apply]
  obtain ⟨φ, hφ, hφc, hφs, hφclose⟩ := exists_mollified_approximation
    (W := ⟨O \ closure D, hO.sdiff isClosed_closure⟩) hw hv hG hc.mul_right hsupport hhalf
  refine ⟨φ, hφ, hφc, hφs, ?_⟩
  exact (h1Seminorm_sub_le volume φ (v n) (θ * u) (gradient φ) (G n)
    (cutoffGradient θ u g)).trans ((add_le_add hφclose hn).trans_eq (ENNReal.add_halves δ))


-- The ball defining function is the private calculation in Passage/SmallTerminals.lean
-- (Apache-2.0, Benny Avelin), used here without its two-terminal hypotheses.
private theorem density_smooth_ball (c : (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 < r) :
    IsSmoothBoundedDomain (Metric.ball c r) := by
  refine ⟨Metric.isOpen_ball, Metric.isConnected_ball hr, Metric.isBounded_ball, ?_⟩
  intro x hx
  have hxc : x ≠ c := by
    rintro rfl
    apply hx.2
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self hr
  refine ⟨{c}ᶜ, isOpen_compl_singleton.mem_nhds hxc,
    (fun y => ‖y - c‖ ^ 2 - r ^ 2),
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const, ?_, ?_⟩
  · intro y hy hzero
    have hd := (((hasFDerivAt_id y).sub_const c).norm_sq).sub_const (r ^ 2)
    have heval := congrArg (fun L : (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ => L (y - c))
      (hd.fderiv.symm.trans hzero)
    have hnorm : ‖y - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)
    simp only [two_smul, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, id_eq,
      real_inner_self_eq_norm_sq, zero_apply] at heval
    linarith only [sq_pos_of_ne_zero hnorm, heval]
  · intro y _
    rw [Metric.mem_ball, dist_eq_norm, sub_neg, sq_lt_sq₀ (norm_nonneg _) hr.le]

/-- Use the matching ambient traces at the ball boundary in positive dimension. -/
private theorem exists_smooth_ball_trace_approximation (c : (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr
  : 0 < r)
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O) {u : (EuclideanSpace ℝ (Fin d)) → ℝ} {g :
      (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))}
    (hu : Poisson.MemH1LocOn ⊤ u g)
    (hz : ∀ᵐ x ∂volume, x ∈ Metric.closedBall c r → u x = 0)
    {θ : (EuclideanSpace ℝ (Fin d)) → ℝ} (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ O) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ φ : (EuclideanSpace ℝ (Fin d)) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ O \ Metric.closedBall c r ∧
      h1Seminorm volume (φ - θ * u) (gradient φ - cutoffGradient θ u g) ≤ δ := by
  cases d with
  | zero =>
    obtain ⟨φ, hφ, hφc, hφs, hφδ⟩ := exists_smooth_terminal_approximation
      (density_smooth_ball c hr) hO hu
      (hz.mono fun x hx hxB => hx (Metric.ball_subset_closedBall hxB)) hθ hc hs hδ
    rw [closure_ball c hr.ne'] at hφs
    exact ⟨φ, hφ, hφc, hφs, hφδ⟩
  | succ n =>
    obtain ⟨hu₂, hg₂⟩ := hu.2 _ hc (subset_univ _)
    obtain ⟨_, _, hcut⟩ := cutoff_pair_estimate hθ hc
    obtain ⟨hv, hG, _⟩ := hcut hu₂ hg₂
    have hw : IsWeakGradient (θ * u) (cutoffGradient θ u g) :=
      density_weak_mul (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr hu.1) hθ
    have hvr : MemLp (θ * u) 2
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _)) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hv
    have hGr : MemLp (cutoffGradient θ u g) 2
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) : Set _)) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hG
    have hweak := (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hw).congr_ae
      hvr.coeFn_toLp.symm
    have hweak' := hweak.congr_ae_deriv
      (hGr.coeFn_toLp.symm.mono fun _ hx => congrArg (innerSL ℝ) hx)
    let v := TauCeti.W1p.mk (hvr.toLp _) (hGr.toLp _) hweak'
    have hvv : (TauCeti.W1p.value v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) =ᵐ[volume] θ * u := by
      simpa only [v, TauCeti.W1p.value_mk, Opens.coe_top, Measure.restrict_univ]
        using hvr.coeFn_toLp
    have hvg : (TauCeti.W1p.gradient v : EuclideanSpace ℝ (Fin (n + 1)) → _)
        =ᵐ[volume] cutoffGradient θ u g := by
      simpa only [v, TauCeti.W1p.gradient_mk, Opens.coe_top, Measure.restrict_univ]
        using hGr.coeFn_toLp
    have hvs : ∀ᵐ x ∂volume, x ∉ tsupport θ → TauCeti.W1p.value v x = 0 := by
      filter_upwards [hvv] with x hx hxs
      rw [hx, Pi.mul_apply, image_eq_zero_of_notMem_tsupport hxs, zero_mul]
    have hvz : ∀ᵐ x ∂volume, x ∈ Metric.closedBall c r → TauCeti.W1p.value v x = 0 := by
      filter_upwards [hvv, hz] with x hx hzero hxB
      rw [hx, Pi.mul_apply, hzero hxB, mul_zero]
    obtain ⟨φ, hφ, hφc, hφs, hφδ⟩ := exists_smooth_tests_of_ball_trace c hr v
      hc.isCompact hO hs hvs hvz hδ
    refine ⟨φ, hφ, hφc, hφs, ?_⟩
    unfold h1Seminorm
    have hve : eLpNorm (φ - (TauCeti.W1p.value v : _ → ℝ)) 2 volume =
        eLpNorm (φ - θ * u) 2 volume := eLpNorm_congr_ae (EventuallyEq.rfl.sub hvv)
    have hge : eLpNorm (gradient φ - (TauCeti.W1p.gradient v : _ → _)) 2 volume =
        eLpNorm (gradient φ - cutoffGradient θ u g) 2 volume :=
      eLpNorm_congr_ae (EventuallyEq.rfl.sub hvg)
    rw [← hve, ← hge]
    exact hφδ

private theorem exists_smooth_finite_ball_approximation {ι : Type} [Finite ι]
    (m : ι → (EuclideanSpace ℝ (Fin d))) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hF : Pairwise fun i j => Disjoint
      (Metric.closedBall (m i) (r i)) (Metric.closedBall (m j) (r j)))
    {u : (EuclideanSpace ℝ (Fin d)) → ℝ} {g : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin
      d))} (hu : Poisson.MemH1LocOn ⊤ u g)
    (s : Finset ι) (hz : ∀ i ∈ s, ∀ᵐ x ∂volume, x ∈ Metric.closedBall (m i) (r i) → u x = 0)
    {O : Set (EuclideanSpace ℝ (Fin d))} (hO : IsOpen O) {θ : (EuclideanSpace ℝ (Fin d)) → ℝ} (hθ :
      ContDiff ℝ (⊤ : ℕ∞) θ)
    (hc : HasCompactSupport θ) (hs : tsupport θ ⊆ O) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ φ : (EuclideanSpace ℝ (Fin d)) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ O \ closedBallUnion m r (↑s : Set ι) ∧
      h1Seminorm volume (φ - θ * u) (gradient φ - cutoffGradient θ u g) ≤ δ := by
  classical
  induction s using Finset.induction_on generalizing O θ δ with
  | empty =>
    obtain ⟨hu₂, hg₂⟩ := hu.2 _ hc (subset_univ _)
    obtain ⟨_, _, hcut⟩ := cutoff_pair_estimate hθ hc
    obtain ⟨hv, hG, _⟩ := hcut hu₂ hg₂
    have hw : IsWeakGradient (θ * u) (cutoffGradient θ u g) :=
      density_weak_mul (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr hu.1) hθ
    obtain ⟨φ, hφ, hφc, hφs, hφδ⟩ := exists_mollified_approximation
      (W := ⟨O, hO⟩) hw hv hG hc.mul_right (tsupport_mul_subset_left.trans hs) hδ
    refine ⟨φ, hφ, hφc, ?_, hφδ⟩
    intro x hx
    refine ⟨hφs hx, ?_⟩
    simp only [mem_closedBallUnion, Finset.mem_coe, Finset.notMem_empty,
      false_and, exists_false, not_false_eq_true]
  | @insert i s hi ih =>
    let F := closedBallUnion m r (↑s : Set ι)
    let B := Metric.closedBall (m i) (r i)
    have hFc : IsCompact F := isCompact_closedBallUnion m r _
    have hBc : IsCompact B := isCompact_closedBall _ _
    have hdis : Disjoint B F := by
      apply disjoint_left.mpr
      intro x hx hxF
      obtain ⟨j, hj, hxj⟩ := mem_closedBallUnion.mp hxF
      exact disjoint_left.mp (hF (by rintro rfl; exact hi hj)) hx hxj
    have hIns : closedBallUnion m r (↑(insert i s) : Set ι) = B ∪ F := by
      ext x
      simp only [mem_closedBallUnion, Finset.mem_coe, Finset.mem_insert, mem_union, B, F]
      aesop
    obtain ⟨χ, hχ, _, hχF, _, hχone⟩ :=
      Poisson.smooth_cutoffs.1 B Fᶜ hBc hFc.isClosed.isOpen_compl (disjoint_left.mp hdis)
    have hχB : tsupport (1 - χ) ⊆ Bᶜ := by
      intro x hx hxB
      apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
      filter_upwards [eventually_nhdsSet_iff_forall.mp hχone x hxB] with y hy
      simp only [Pi.sub_apply, Pi.one_apply, hy, sub_self, Pi.zero_apply]
    let a := θ * χ
    let b := θ * (1 - χ)
    have ha : ContDiff ℝ (⊤ : ℕ∞) a := hθ.mul hχ
    have hb : ContDiff ℝ (⊤ : ℕ∞) b := hθ.mul (contDiff_const.sub hχ)
    have hhalf : 0 < δ / 2 := ENNReal.div_pos hδ.ne' (by norm_num)
    obtain ⟨φa, hφa, hφac, hφas, hφaδ⟩ := exists_smooth_ball_trace_approximation
      (m i) (hr i) (hO.sdiff hFc.isClosed) hu
      (hz i (Finset.mem_insert_self _ _)) ha hc.mul_right
      (fun x hx => ⟨hs (tsupport_mul_subset_left hx),
        hχF (tsupport_mul_subset_right hx)⟩) hhalf
    obtain ⟨φb, hφb, hφbc, hφbs, hφbδ⟩ := ih
      (fun j hj => hz j (Finset.mem_insert_of_mem hj)) (hO.sdiff hBc.isClosed)
      hb hc.mul_right (fun x hx => ⟨hs (tsupport_mul_subset_left hx),
        hχB (tsupport_mul_subset_right hx)⟩) hhalf
    refine ⟨φa + φb, hφa.add hφb, hφac.add hφbc, ?_, ?_⟩
    · rw [hIns]
      apply (tsupport_add φa φb).trans
      apply union_subset
      · intro x hx
        obtain ⟨⟨hxO, hxF⟩, hxB⟩ := hφas hx
        exact ⟨hxO, fun hx => hx.elim hxB hxF⟩
      · intro x hx
        obtain ⟨⟨hxO, hxB⟩, hxF⟩ := hφbs hx
        exact ⟨hxO, fun hx => hx.elim hxB hxF⟩
    · have hab : a + b = θ := by
        funext x
        simp only [a, b, Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply]
        ring
      have habg : gradient a + gradient b = gradient θ := by
        rw [← hab]
        funext x
        exact (TauCeti.gradient_add (ha.differentiable (by simp) x)
          (hb.differentiable (by simp) x)).symm
      have hcut : cutoffGradient a u g + cutoffGradient b u g = cutoffGradient θ u g := by
        simp only [cutoffGradient]
        rw [add_add_add_comm, ← add_smul, ← smul_add, hab, habg]
      have hφg : gradient (φa + φb) = gradient φa + gradient φb := by
        funext x
        exact TauCeti.gradient_add (hφa.differentiable (by simp) x)
          (hφb.differentiable (by simp) x)
      rw [hφg, ← hcut, ← hab, add_mul, add_sub_add_comm, add_sub_add_comm]
      exact (h1Seminorm_add_le volume _ _ _ _).trans
        ((add_le_add hφaδ hφbδ).trans_eq (ENNReal.add_halves δ))

/-- The generic dominated-convergence API, in the norm form used for the two components. -/
private theorem density_tendsto_norm_zero {F : Type*} [NormedAddCommGroup F]
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {f : ℕ → (EuclideanSpace ℝ (Fin d)) → F} {b :
      (EuclideanSpace ℝ (Fin d)) → ℝ}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hb : MemLp b 2 μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖f n x‖ ≤ ‖b x‖)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f n x) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0) := by
  have ht := TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto
    (g := fun _ => (0 : F)) ENNReal.ofNat_ne_top (Eventually.of_forall hf) hb (C := 1)
    (Eventually.of_forall fun n => (hbound n).mono fun x hx => by
      simpa only [sub_zero, ENNReal.coe_one, one_mul, ofReal_norm] using
        ENNReal.ofReal_le_ofReal hx) hlim
  simpa only [Pi.sub_def, sub_zero] using ht

private theorem density_cutoff_sequence (μ : Measure (EuclideanSpace ℝ (Fin d))) (u :
  (EuclideanSpace ℝ (Fin d)) → ℝ) (g : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)))
    (hu : MemLp u 2 μ) (hg : MemLp g 2 μ) :
    ∃ θ : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (θ n) ∧ HasCompactSupport (θ n)) ∧
      Tendsto (fun n => h1Seminorm μ (θ n * u - u)
        (cutoffGradient (θ n) u g - g)) atTop (𝓝 0) := by
  -- The cutoff selection follows Tau Ceti's BumpFunction/Exhaustion.lean (Apache-2.0).
  -- Use its compiled Cutoff API directly, without rebuilding that optional module.
  obtain ⟨C, _, hcut⟩ := TauCeti.exists_forall_contDiff_cutoff_ball («E» := (EuclideanSpace ℝ (Fin
    d)))
  choose θ hθ hc hθrange hθone _ hθgrad using fun n : ℕ =>
    hcut (0 : (EuclideanSpace ℝ (Fin d))) (by positivity : (0 : ℝ) ≤ n + 1)
      (by have := Nat.cast_nonneg (α := ℝ) n; linarith : (n : ℝ) + 1 < 2 * (n + 1))
  have hrange (n : ℕ) (x : (EuclideanSpace ℝ (Fin d))) : θ n x ∈ Icc 0 1 := hθrange n ⟨x, rfl⟩
  have hgrad (n : ℕ) (x : (EuclideanSpace ℝ (Fin d))) : ‖gradient (θ n) x‖ ≤ C / ((n : ℝ) + 1) := by
    simpa only [show 2 * ((n : ℝ) + 1) - (n + 1) = n + 1 by ring] using hθgrad n x
  have hevent (x : (EuclideanSpace ℝ (Fin d))) : ∀ᶠ n in atTop, θ n x = 1 := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with n hn
    apply hθone n
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hn.trans (le_add_of_nonneg_right zero_le_one)
  have hC : 0 ≤ C := by
    have h := hgrad 0 (0 : (EuclideanSpace ℝ (Fin d)))
    simp only [Nat.cast_zero, zero_add, div_one] at h
    exact (norm_nonneg _).trans h
  have hr (n : ℕ) (x : (EuclideanSpace ℝ (Fin d))) : ‖θ n x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hrange n x).1]
    exact (hrange n x).2
  have hgb (n : ℕ) (x : (EuclideanSpace ℝ (Fin d))) : ‖gradient (θ n) x‖ ≤ C :=
    (hgrad n x).trans (div_le_self hC (by
      have := Nat.cast_nonneg (α := ℝ) n
      linarith))
  have ht (x : (EuclideanSpace ℝ (Fin d))) : Tendsto (fun n => θ n x) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((hevent x).mono fun _ h => h.symm)
  have hgt (x : (EuclideanSpace ℝ (Fin d))) : Tendsto (fun n => gradient (θ n) x) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun n => norm_nonneg _) (fun n => hgrad n x)
    simpa only [mul_one_div, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  refine ⟨θ, fun n => ⟨hθ n, hc n⟩, ?_⟩
  have hl₁ : Tendsto (fun n => eLpNorm (θ n * u - u) 2 μ) atTop (𝓝 0) := by
    apply density_tendsto_norm_zero
      (fun n => ((hθ n).continuous.aestronglyMeasurable.mul
        hu.aestronglyMeasurable).sub hu.aestronglyMeasurable) (hu.norm.const_mul 2)
    · intro n
      filter_upwards with x
      have hx : ‖θ n x * u x‖ ≤ ‖u x‖ := by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right (hr n x) (norm_nonneg _)).trans_eq (one_mul _)
      calc
        ‖(θ n * u - u) x‖ ≤ ‖θ n x * u x‖ + ‖u x‖ := norm_sub_le _ _
        _ ≤ ‖u x‖ + ‖u x‖ := add_le_add hx le_rfl
        _ = ‖2 * ‖u x‖‖ := by
          rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg (u x)))]
          ring
    · filter_upwards with x
      simpa using ((ht x).mul_const (u x)).sub_const (u x)
  have hl₂ : Tendsto (fun n => eLpNorm (cutoffGradient (θ n) u g - g) 2 μ)
      atTop (𝓝 0) := by
    have hmeas (n : ℕ) : AEStronglyMeasurable (gradient (θ n)) μ :=
      ((hθ n).continuous_gradient (by simp)).aestronglyMeasurable
    apply density_tendsto_norm_zero
      (fun n => (((hθ n).continuous.aestronglyMeasurable.smul
        hg.aestronglyMeasurable).add (hu.aestronglyMeasurable.smul (hmeas n))).sub
          hg.aestronglyMeasurable)
      ((hg.norm.const_mul 2).add (hu.norm.const_mul C))
    · intro n
      filter_upwards with x
      have hx : ‖θ n x • g x‖ ≤ ‖g x‖ := by
        rw [norm_smul]
        exact (mul_le_mul_of_nonneg_right (hr n x) (norm_nonneg _)).trans_eq (one_mul _)
      have hy : ‖u x • gradient (θ n) x‖ ≤ ‖u x‖ * C := by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hgb n x) (norm_nonneg _)
      calc
        ‖(cutoffGradient (θ n) u g - g) x‖ ≤
            (‖θ n x • g x‖ + ‖u x • gradient (θ n) x‖) + ‖g x‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (‖g x‖ + ‖u x‖ * C) + ‖g x‖ := add_le_add (add_le_add hx hy) le_rfl
        _ = ‖2 * ‖g x‖ + C * ‖u x‖‖ := by
          rw [Real.norm_of_nonneg (add_nonneg
            (mul_nonneg (by norm_num) (norm_nonneg (g x)))
            (mul_nonneg hC (norm_nonneg (u x))))]
          ring
    · filter_upwards with x
      simpa only [cutoffGradient, Pi.sub_apply, Pi.add_apply, Pi.smul_apply',
        one_smul, smul_zero, add_zero, sub_self] using
        (((ht x).smul_const (g x)).add ((hgt x).const_smul (u x))).sub_const (g x)
  simpa only [h1Seminorm, add_zero] using hl₁.add hl₂

/-- Smooth compactly supported tests away from the balls are dense in the weighted
zero-on-balls space, in both the value and the weak gradient. -/
theorem exists_smooth_tests_tendsto (U : (EuclideanSpace ℝ (Fin d)) → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞)
  U)
    {ι : Type} [Finite ι] (m : ι → (EuclideanSpace ℝ (Fin d))) (r : ι → ℝ) (hr : ∀ i, 0 < r i)
    (hF : Pairwise fun i j => Disjoint
      (Metric.closedBall (m i) (r i)) (Metric.closedBall (m j) (r j)))
    (ε : Ioc (0 : ℝ) 1) (w : (EuclideanSpace ℝ (Fin d)) → ℝ) (g : (EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d)))
    (hw : MemWeightedH1ZeroOn U ε (closedBallUnion m r univ) w g) :
    ∃ φ : ℕ → (EuclideanSpace ℝ (Fin d)) → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n) ∧
        tsupport (φ n) ⊆ (closedBallUnion m r univ)ᶜ) ∧
      Tendsto (fun n => eLpNorm (φ n - w) 2 (gibbs U ε) +
        eLpNorm (gradient (φ n) - g) 2 (gibbs U ε)) atTop (𝓝 0) := by
  classical
  let := Fintype.ofFinite ι
  have hloc : Poisson.MemH1LocOn ⊤ w g := by
    refine ⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hw.1.1, fun K hK _ => ?_⟩
    obtain ⟨c, hc, hle⟩ := Measure.exists_restrict_le_smul_withDensity_ofReal volume hK
      (continuous_gibbsDensity hU.continuous ε).continuousOn
      (fun x _ => gibbsDensity_pos U ε x)
    rw [← gibbs_eq_withDensity] at hle
    exact ⟨hw.1.2.1.of_measure_le_smul hc hle, hw.1.2.2.of_measure_le_smul hc hle⟩
  have hz (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) :
      ∀ᵐ x ∂volume, x ∈ Metric.closedBall (m i) (r i) → w x = 0 :=
    hw.2.mono fun x hx hxB => hx
      (mem_closedBallUnion.mpr ⟨i, mem_univ _, hxB⟩)
  obtain ⟨θ, hθ, hradial⟩ := density_cutoff_sequence (gibbs U ε) w g hw.1.2.1 hw.1.2.2
  have happ (n : ℕ) (δ : ℝ≥0∞) (hδ : 0 < δ) :
      ∃ φ : (EuclideanSpace ℝ (Fin d)) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
        tsupport φ ⊆ (closedBallUnion m r univ)ᶜ ∧
        h1Seminorm (gibbs U ε) (φ - θ n * w)
          (gradient φ - cutoffGradient (θ n) w g) ≤ δ := by
    obtain ⟨R, hR⟩ := (hθ n).2.isBounded.subset_ball (0 : (EuclideanSpace ℝ (Fin d)))
    let O : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 R
    have hball : Pairwise fun i j => Disjoint
        (Metric.ball (m i) (r i)) (Metric.ball (m j) (r j)) :=
      fun i j hij => (hF hij).mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
    obtain ⟨_, C, _, _, _, hμ⟩ :=
      (weighted_zero_ball_space U hU m r hr hball ε).2 O Metric.isBounded_ball
        Metric.isOpen_ball.measurableSet
    let M : ℝ≥0∞ := (ENNReal.ofReal C) ^ (1 / (2 : ℝ≥0∞)).toReal
    have hM : M ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg
      ENNReal.toReal_nonneg ENNReal.ofReal_ne_top
    have hcompare {F : Type} [NormedAddCommGroup F] (v : (EuclideanSpace ℝ (Fin d)) → F)
        (hv : AEStronglyMeasurable v (gibbs U ε)) (hs : Function.support v ⊆ O) :
        eLpNorm v 2 (gibbs U ε) ≤ M * eLpNorm v 2 volume := by
      rw [← eLpNorm_restrict_eq_of_support_subset hv hs]
      exact (eLpNorm_le_of_measure_le_smul hμ).trans
        (mul_le_mul_of_nonneg_left (eLpNorm_restrict_le v 2 volume O) bot_le)
    obtain ⟨φ, hφ, hφc, hφs, hφδ⟩ := exists_smooth_finite_ball_approximation
      m r hr hF hloc Finset.univ hz Metric.isOpen_ball (hθ n).1 (hθ n).2 hR
      (ENNReal.div_pos hδ.ne' hM)
    have hφO : tsupport φ ⊆ O := fun x hx => (hφs hx).1
    have hzero {f : (EuclideanSpace ℝ (Fin d)) → ℝ} (hf : tsupport f ⊆ O) {x : (EuclideanSpace ℝ
      (Fin d))} (hx : x ∉ O) :
        f x = 0 ∧ gradient f x = 0 := by
      have hx' : x ∉ tsupport f := fun h => hx (hf h)
      exact ⟨image_eq_zero_of_notMem_tsupport hx', TauCeti.gradient_of_notMem_tsupport hx'⟩
    have hv : Function.support (φ - θ n * w) ⊆ O := by
      intro x hx
      by_contra hxO
      have hφ0 := (hzero hφO hxO).1
      have hθ0 := (hzero hR hxO).1
      exact hx (by simp only [Pi.sub_apply, Pi.mul_apply, hφ0, hθ0, zero_mul, sub_zero])
    have hg : Function.support (gradient φ - cutoffGradient (θ n) w g) ⊆ O := by
      intro x hx
      by_contra hxO
      obtain ⟨hθ0, hθg0⟩ := hzero hR hxO
      have hφg0 := (hzero hφO hxO).2
      exact hx (by simp only [Pi.sub_apply, cutoffGradient, Pi.add_apply, Pi.smul_apply',
        hφg0, hθ0, hθg0, zero_smul, smul_zero, zero_add, sub_zero])
    have hvm : AEStronglyMeasurable (φ - θ n * w) (gibbs U ε) :=
      hφ.continuous.aestronglyMeasurable.sub
        ((hθ n).1.continuous.aestronglyMeasurable.mul hw.1.2.1.aestronglyMeasurable)
    have hgm : AEStronglyMeasurable (gradient φ - cutoffGradient (θ n) w g) (gibbs U ε) :=
      (hφ.continuous_gradient (by simp)).aestronglyMeasurable.sub
        (((hθ n).1.continuous.aestronglyMeasurable.smul hw.1.2.2.aestronglyMeasurable).add
          (hw.1.2.1.aestronglyMeasurable.smul
            (((hθ n).1.continuous_gradient (by simp)).aestronglyMeasurable)))
    refine ⟨φ, hφ, hφc, ?_, ?_⟩
    · intro x hx
      change x ∉ closedBallUnion m r univ
      simpa only [Finset.coe_univ] using (hφs hx).2
    · calc
        _ ≤ M * h1Seminorm volume (φ - θ n * w)
            (gradient φ - cutoffGradient (θ n) w g) := by
          rw [h1Seminorm, mul_add]
          exact add_le_add (hcompare _ hvm hv) (hcompare _ hgm hg)
        _ ≤ M * (δ / M) := mul_le_mul_of_nonneg_left hφδ bot_le
        _ ≤ δ := ENNReal.mul_div_le
  let η (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hη (n : ℕ) : 0 < η n := ENNReal.ofReal_pos.mpr (by positivity)
  have hηlim : Tendsto η atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  choose φ hφ hφc hφs hφclose using fun n => happ n (η n) (hη n)
  refine ⟨φ, fun n => ⟨hφ n, hφc n, hφs n⟩, ?_⟩
  have hbound (n : ℕ) : h1Seminorm (gibbs U ε) (φ n - w) (gradient (φ n) - g) ≤
      η n + h1Seminorm (gibbs U ε) (θ n * w - w)
        (cutoffGradient (θ n) w g - g) :=
    (h1Seminorm_sub_le (gibbs U ε) (φ n) (θ n * w) w (gradient (φ n))
      (cutoffGradient (θ n) w g) g).trans (add_le_add (hφclose n) le_rfl)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using hηlim.add hradial)
    (.of_forall fun _ => bot_le) (.of_forall hbound)

end Density

end EyringKramer.Multiwell.Analytic

end
