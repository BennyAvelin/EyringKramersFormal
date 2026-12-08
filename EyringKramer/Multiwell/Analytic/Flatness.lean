/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Localization.Objects
public import EyringKramer.Frozen.Defs.IsSmoothBoundedDomain
public import EyringKramer.Frozen.Defs.Multiwell.IsNetworkMeanHittingTime
public import EyringKramer.Multiwell.Analytic.DirichletData
public import EyringKramer.Multiwell.Foundations.BallUnions
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import EyringKramer.Multiwell.Analytic.RescaledEstimates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Normed.Module.Ball
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import EyringKramer.Localization.DriftEquation
import EyringKramer.Localization.Jensen
import EyringKramer.Localization.ScalarCutoff
import EyringKramer.Lib.Sobolev.WeakDifferential
import EyringKramer.Multiwell.Analytic.AnalyticTime
import EyringKramer.Multiwell.Analytic.ExteriorRegularity
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Analytic.PoissonVariational
import EyringKramer.Multiwell.Analytic.SobolevCalculus
import EyringKramer.Multiwell.Foundations.FrozenBridges
import EyringKramer.Multiwell.Geometry.ConnectingLevels
import EyringKramer.Multiwell.Geometry.RegularLevels
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.Geometry.Targets
import EyringKramer.Poisson.Sobolev
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.ConditionalProbability
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Integral.Bochner.Affine
import TauCeti.Topology.ConnectedComponents

/-! # Starting-cluster localization and logarithmic normalization

The cutoff construction adapts the two-well argument in `EyringKramer.Localization.Cutoffs`.
The Lebesgue average is integration against normalized restricted volume.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Analytic

/-- A compact subset of the starting cluster and the starting ball fit in a smooth lower cut.
A smooth cutoff of the potential in the same cluster is supported away from the absorbing set. -/
theorem exists_starting_cut_and_cutoff {d : ℕ} (U : MorsePotential d) {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKu : K ⊆ P.u.val.val) :
    ∃ s b₀ b₁ b₂ : ℝ, P.h < s ∧ s < b₀ ∧ b₀ < b₁ ∧ b₁ < b₂ ∧ b₂ < L.H ∧
      (∀ x : (EuclideanSpace ℝ (Fin d)), U.U x < L.H → gradient U.U x = 0 → U.U x < s) ∧
      let Q := P.u.val.val ∩ {x | U.U x < b₀};
      IsSmoothBoundedDomain Q ∧ K ∪ A.ball P.m ⊆ Q ∧
        ∃ χ : (EuclideanSpace ℝ (Fin d)) → ℝ,
          ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
          EqOn χ 1 (P.u.val.val ∩ {x | U.U x ≤ b₁}) ∧
          tsupport χ ⊆ P.u.val.val ∩ {x | U.U x < b₂} ∧
          tsupport (gradient χ) ⊆ {x | b₁ ≤ U.U x} ∧ tsupport χ ⊆ (absorbingSet P)ᶜ := by
  classical
  let S (t : ℝ) : Set (EuclideanSpace ℝ (Fin d)) := {x | U.U x < t}
  let C := P.u.val.val
  have hS (t : ℝ) : IsOpen (S t) := isOpen_lt U.smooth.continuous continuous_const
  have hcluster : IsCluster L C := G.vertex_cluster C P.u.val.property
  have hC : C = connectedComponentIn (S L.H) P.m.val := by
    obtain ⟨p, _, hp⟩ := hcluster
    exact hp.trans (connectedComponentIn_eq (hp ▸ P.m_mem))
  have hCH : C ⊆ S L.H := hC ▸ connectedComponentIn_subset _ _
  have hCopen : IsOpen C := hC ▸ (hS L.H).connectedComponentIn
  have hCclosed : closure C ∩ S L.H ⊆ C := by
    rw [hC, closure_connectedComponentIn_inter_self]
  have hmH : U.U P.m.val < L.H := hCH P.m_mem
  obtain ⟨s, hhs, hsH, hcrit, hball, hconn, -⟩ :=
    Geometry.exists_connecting_level A P.h P.h_lt_H
  -- Inserting the starting minimum also allows the observation compact to be empty.
  obtain ⟨z, hz, hzmax⟩ := (hK.insert P.m.val).exists_isMaxOn (insert_nonempty _ _)
    U.smooth.continuous.continuousOn
  have hzH : U.U z < L.H := hCH ((insert_subset_iff.mpr ⟨P.m_mem, hKu⟩) hz)
  obtain ⟨b₀, hb₀, hb₀H⟩ := exists_between (max_lt hsH hzH)
  have hsb₀ : s < b₀ := (le_max_left _ _).trans_lt hb₀
  obtain ⟨b₁, hb₀₁, hb₁H⟩ := exists_between hb₀H
  obtain ⟨b₂, hb₁₂, hb₂H⟩ := exists_between hb₁H
  refine ⟨s, b₀, b₁, b₂, hhs, hsb₀, hb₀₁, hb₁₂, hb₂H,
    fun x hx hg => hcrit x (TauCeti.gradient_eq_zero_iff.mp hg) hx, ?_⟩
  have hmb₀ : U.U P.m.val < b₀ := P.m_height.trans_lt (hhs.trans hsb₀)
  have hQ : C ∩ S b₀ = connectedComponentIn (S b₀) P.m.val := by
    refine Subset.antisymm ?_ (subset_inter ?_ (connectedComponentIn_subset _ _))
    · have hpre := (hconn C hcluster b₀ ⟨hsb₀.le, hb₀H⟩).1.isPreconnected
      exact hpre.subset_connectedComponentIn ⟨P.m_mem, hmb₀⟩ inter_subset_right
    · rw [hC]
      exact connectedComponentIn_mono _ (fun _ hx => hx.trans hb₀H)
  obtain ⟨hcompactQ, hfrontQ, -, -⟩ :=
    Geometry.sublevel_component_geometry U.U U.smooth (Geometry.isCompact_sublevel U)
      b₀ P.m.val hmb₀
  have hreg (x : EuclideanSpace ℝ (Fin d))
      (hx : x ∈ frontier (connectedComponentIn (S b₀) P.m.val)) : fderiv ℝ U.U x ≠ 0 := by
    intro hg
    have hlevel : U.U x = b₀ := hfrontQ x hx
    have hlow := hcrit x hg (hlevel.trans_lt hb₀H)
    rw [hlevel] at hlow
    exact hsb₀.asymm hlow
  have hdomain : IsSmoothBoundedDomain (C ∩ S b₀) := by
    rw [hQ]
    exact ((Geometry.regular_point_and_component_geometry U.U U.smooth).2 b₀ P.m.val hmb₀
      (hcompactQ.isBounded.subset subset_closure) hreg).1
  have hKQ : K ∪ A.ball P.m ⊆ C ∩ S b₀ := by
    apply union_subset
    · exact fun x hx => ⟨hKu hx, (hzmax (mem_insert_of_mem _ hx)).trans_lt
        ((le_max_right _ _).trans_lt hb₀)⟩
    · exact fun x hx => ⟨hC ▸ A.below P.m hmH hx, (hball P.m hmH hx).trans hsb₀⟩
  -- Each absorbing ball is contained in the target cluster of its center.
  have hCexterior : C ⊆ (absorbingSet P)ᶜ := by
    intro x hx hxB
    rw [absorbingSet_eq_closedBallUnion] at hxB
    obtain ⟨m, ⟨v, hv, hmv⟩, hxm⟩ := mem_closedBallUnion.mp hxB
    obtain ⟨q, _, hvq⟩ := G.vertex_cluster v (P.targets_subset hv)
    have hvm : v = connectedComponentIn (S L.H) m.val :=
      hvq.trans (connectedComponentIn_eq (hvq ▸ hmv))
    have hxv := A.below m (connectedComponentIn_subset _ _ (hvm ▸ hmv)) hxm
    have hCv := (hC.trans (connectedComponentIn_eq (hC ▸ hx))).trans
      ((connectedComponentIn_eq hxv).symm.trans hvm.symm)
    apply P.u.property
    change C ∈ P.D
    rwa [hCv]
  obtain ⟨θ, hθsmooth, hθrange, hθone, a, ha₂, hθzero⟩ :=
    EyringKramer.Localization.exists_scalar_cutoff b₁ b₂ hb₁₂
  let χ := C.indicator (θ ∘ U.U)
  let F := closure C ∩ {x | U.U x ≤ a}
  have hF : IsClosed F := isClosed_closure.inter (isClosed_le U.smooth.continuous continuous_const)
  have hFC : F ⊆ C := fun _ hx => hCclosed ⟨hx.1, hx.2.trans_lt (ha₂.trans hb₂H)⟩
  have hsupp : C ∩ Function.support (θ ∘ U.U) ⊆ F := by
    intro x hx
    exact ⟨subset_closure hx.1, le_of_not_gt fun h => hx.2 (hθzero (U.U x) h.le)⟩
  have hχF : tsupport χ ⊆ F := by
    apply closure_minimal _ hF
    change Function.support (C.indicator (θ ∘ U.U)) ⊆ F
    rw [support_indicator]
    exact hsupp
  have hχC : tsupport χ ⊆ C := hχF.trans hFC
  have hone : EqOn χ 1 (C ∩ {x | U.U x ≤ b₁}) := by
    intro x hx
    exact (indicator_of_mem hx.1 _).trans (hθone _ hx.2)
  -- The exterior is independent of noise, so its openness can be read at unit noise.
  have hXopen : IsOpen (absorbingSet P)ᶜ :=
    (shifted_exterior U P ⟨1, zero_lt_one, le_rfl⟩).1
  have hχsmooth : ContDiff ℝ (⊤ : ℕ∞) χ := by
    have hFX : F ⊆ C ∩ (absorbingSet P)ᶜ :=
      fun x hx => ⟨hFC hx, hCexterior (hFC hx)⟩
    have hsuppX : (C ∩ (absorbingSet P)ᶜ) ∩ Function.support (θ ∘ U.U) ⊆ F :=
      fun x hx => hsupp ⟨hx.1.1, hx.2⟩
    have hext := (hθsmooth.comp U.smooth).contDiffOn.contDiff_indicator_of_isClosed
      (hCopen.inter hXopen) hF hFX hsuppX
    simpa only [inter_eq_left.mpr hCexterior] using hext
  refine ⟨hdomain, hKQ, χ, hχsmooth, ?_, ?_, hone, ?_, ?_, hχC.trans hCexterior⟩
  · exact (Geometry.isCompact_sublevel U a).of_isClosed_subset (isClosed_tsupport χ)
      (hχF.trans inter_subset_right)
  · intro x
    by_cases hx : x ∈ C
    · rw [show χ x = θ (U.U x) from indicator_of_mem hx _]
      exact hθrange _
    · rw [show χ x = 0 from indicator_of_notMem hx _]
      exact ⟨le_rfl, zero_le_one⟩
  · exact fun x hx => ⟨hχC hx, (hχF hx).2.trans_lt ha₂⟩
  · apply closure_minimal _ (isClosed_le continuous_const U.smooth.continuous)
    intro x hx
    apply le_of_not_gt
    intro hxb
    obtain ⟨k, hk⟩ : ∃ k : ℝ, χ =ᶠ[𝓝 x] fun _ => k := by
      by_cases hxC : x ∈ C
      · refine ⟨1, ?_⟩
        filter_upwards [hCopen.mem_nhds hxC, (hS b₁).mem_nhds hxb] with y hyC hyb
        exact hone ⟨hyC, (show U.U y < b₁ from hyb).le⟩
      · have hxcl : x ∉ closure C := fun h => hxC (hCclosed ⟨h, hxb.trans hb₁H⟩)
        refine ⟨0, ?_⟩
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxcl] with y hy
        exact indicator_of_notMem (fun hyC => hy (subset_closure hyC)) _
    exact hx (hk.gradient_eq.trans (gradient_fun_const _ _))

/-- A continuous variational Poisson value is smooth in the exterior, where its supplied weak
gradient agrees almost everywhere with the classical gradient. -/
private theorem variational_poisson_contDiffOn_and_ae_eq_gradient {d : ℕ}
    (U : MorsePotential d) (B : Set (EuclideanSpace ℝ (Fin d)))
    (hB : IsMinimumBallTarget U B) (hBo : IsOpen Bᶜ) (ε : Ioc (0 : ℝ) 1)
    (T : EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hT : IsVariationalPoisson U.U B ε T g) (hTc : Continuous T) :
    ContDiffOn ℝ (⊤ : ℕ∞) T Bᶜ ∧ (∀ᵐ x ∂volume, x ∈ Bᶜ → g x = gradient T x) := by
  obtain ⟨S, hST, hSc, _, hSs, _, _⟩ := variational_poisson_exists_classical U B hB ε T g hT
  have hTs : ContDiffOn ℝ (⊤ : ℕ∞) T Bᶜ :=
    (Continuous.ae_eq_iff_eq volume hSc hTc).mp hST ▸ hSs
  refine ⟨hTs, (ae_restrict_iff' hBo.measurableSet).mp ?_⟩
  exact ((hT.1.1.1.hasWeakFDerivOn ⟨Bᶜ, hBo⟩).ae_eq
    (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hTs.of_le (by simp)))).mono
      fun _ hx => (innerSL_inj (𝕜 := ℝ)).mp hx

-- Adapted from the Apache-2.0 reciprocal test in EyringKramer/Localization/Reciprocal.lean.
private theorem reciprocal_test_energy {d : ℕ} (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : IsMinimumBallTarget U B)
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ)
    (hc : HasCompactSupport χ) (hχrange : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hχB : tsupport χ ⊆ Bᶜ) (ε : Ioc (0 : ℝ) 1)
    (T : EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hT : IsVariationalPoisson U.U B ε T g) (hTc : Continuous T) (hT₀ : ∀ x, 0 ≤ T x)
    (a : ℝ) (ha : 0 < a) :
    (∫ x, (χ x)^2 / (T x + a) ∂gibbs U.U ε) + ((ε : ℝ) / 2) *
      (∫ x, (χ x)^2 * ‖(T x + a)⁻¹ • g x‖ ^ 2 ∂gibbs U.U ε) ≤
      2 * (ε : ℝ) * (∫ x, ‖gradient χ x‖ ^ 2 ∂gibbs U.U ε) := by
  obtain ⟨hBo, _, _, hμ⟩ := exterior_gibbs_restrict U B hB ε
  obtain ⟨hTs, hg⟩ := variational_poisson_contDiffOn_and_ae_eq_gradient U B hB hBo ε T g hT hTc
  let ψ := fun x => (χ x)^2 / (T x + a)
  let r := fun x => (T x + a)⁻¹
  let F := fun x => χ x • (r x • g x)
  have hden (x) : 0 < T x + a := add_pos_of_nonneg_of_pos (hT₀ x) ha
  have hψsupp : tsupport ψ ⊆ tsupport χ := by
    apply closure_mono
    intro x hx hzero
    exact hx (by simp only [ψ, hzero, zero_pow (by decide : 2 ≠ 0), zero_div])
  -- The test is smooth on the exterior and locally zero off the cutoff support.
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport χ
    · exact (hχ.contDiffAt.pow 2).div
        ((hTs.contDiffAt (hBo.mem_nhds (hχB hx))).add contDiffAt_const) (hden x).ne'
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hψsupp h)))
  let : IsLocallyFiniteMeasure (gibbs U.U ε) := isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have hψc : HasCompactSupport ψ := hc.of_isClosed_subset (isClosed_tsupport ψ) hψsupp
  have hψ₁ : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hψzero (x) (hx : x ∉ Bᶜ) : ψ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hχB (hψsupp h)))
  have htest : MemWeightedH1ZeroOn U.U ε B ψ (gradient ψ) :=
    ⟨⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
        (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hψ₁.contDiffOn),
      hψ.continuous.memLp_of_hasCompactSupport hψc, hψc.memLp_gradient hψ₁⟩,
      ae_of_all _ fun x hx => hψzero x (fun h => h hx)⟩
  -- The regularized logarithmic gradient times the cutoff remains in weighted L².
  have hFint : Integrable (fun x => ‖F x‖ ^ 2) (gibbs U.U ε) := by
    have hr : Continuous r := (hTc.add continuous_const).inv₀ (fun x => (hden x).ne')
    have hg := hT.1.1.2.2
    have hF : MemLp F 2 (gibbs U.U ε) := by
      apply hg.of_le_mul (c := a⁻¹)
        (hχ.continuous.aestronglyMeasurable.smul
          (hr.aestronglyMeasurable.smul hg.aestronglyMeasurable))
      refine ae_of_all _ fun x => ?_
      have hr₀ : 0 ≤ r x := (inv_pos.mpr (hden x)).le
      have hra : r x ≤ a⁻¹ := inv_le_inv₀ (hden x) ha |>.mpr (le_add_of_nonneg_left (hT₀ x))
      change ‖χ x • (r x • g x)‖ ≤ a⁻¹ * ‖g x‖
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχrange x).1, abs_of_nonneg hr₀]
      exact (mul_le_of_le_one_left (mul_nonneg hr₀ (norm_nonneg _)) (hχrange x).2).trans
        (mul_le_mul_of_nonneg_right hra (norm_nonneg _))
    exact hF.norm.integrable_sq
  have hχint : Integrable (fun x => ‖gradient χ x‖ ^ 2) (gibbs U.U ε) :=
    (hc.memLp_gradient (hχ.of_le (by simp)) (p := 2)).norm.integrable_sq
  have hpair : Integrable (fun x => ⟪g x, gradient ψ x⟫) (gibbs U.U ε) :=
    hT.1.1.2.2.integrable_inner htest.1.2.2
  have hpoint : ∀ᵐ x ∂gibbs U.U ε,
      ⟪g x, gradient ψ x⟫ + 1 / 2 * ‖F x‖ ^ 2 ≤ 2 * ‖gradient χ x‖ ^ 2 := by
    filter_upwards [gibbs_absolutelyContinuous U.U ε hg] with x hxg
    by_cases hx : x ∈ tsupport χ
    · have hTd := (hTs.contDiffAt (hBo.mem_nhds (hχB hx))).differentiableAt (by simp)
      have hχd := hχ.differentiable (by simp) x
      have hinv : gradient r x = -(r x)^2 • gradient T x := by
        have hh := (hasDerivAt_inv (hden x).ne').comp_hasGradientAt
          (g := fun y => T y + a) (x := x) ((hTd.add_const a).hasGradientAt)
        simpa only [r, Function.comp_def, TauCeti.gradient_add_const, inv_neg, inv_pow]
          using hh.gradient
      have hgradψ : gradient ψ x =
          (2 * (χ x * r x)) • gradient χ x - (χ x * r x)^2 • gradient T x := by
        change gradient (fun y => (χ y)^2 * r y) x = _
        simp only [pow_two]
        rw [TauCeti.gradient_fun_mul (f := fun y => χ y * χ y) (g := r)
          (hχd.mul hχd) ((hTd.add_const a).inv (hden x).ne'),
          TauCeti.gradient_fun_mul hχd hχd, hinv]
        simp only [conj_trivial, pow_two]
        module
      have henergy : ⟪g x, gradient ψ x⟫ = 2 * ⟪F x, gradient χ x⟫ - ‖F x‖ ^ 2 := by
        rw [hgradψ, ← hxg (hχB hx)]
        simp only [F, smul_smul, inner_sub_right, inner_smul_right, real_inner_smul_left,
          real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have hyoung := sq_nonneg ‖F x - (2 : ℝ) • gradient χ x‖
      have htwo : ‖(2 : ℝ) • gradient χ x‖ = 2 * ‖gradient χ x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      rw [norm_sub_sq_real, real_inner_smul_right, htwo, mul_pow] at hyoung
      rw [henergy]
      linarith only [hyoung]
    · have hgrad := TauCeti.gradient_of_notMem_tsupport (fun h => hx (hψsupp h))
      simp only [hgrad, F, image_eq_zero_of_notMem_tsupport hx, zero_smul, inner_zero_right,
        norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      positivity
  have hint := integral_mono_ae (hpair.add (hFint.const_mul (1 / 2)))
    (hχint.const_mul 2) hpoint
  simp only [Pi.add_apply] at hint
  rw [integral_add hpair (hFint.const_mul (1 / 2)), integral_const_mul,
    integral_const_mul] at hint
  have hnorm (x) : ‖F x‖ ^ 2 = (χ x)^2 * ‖(T x + a)⁻¹ • g x‖ ^ 2 := by
    simp only [F, r, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hnorm] at hint
  have hweak := hT.2 ψ (gradient ψ) htest
  rw [gibbsEnergy, hμ, setIntegral_eq_integral_of_forall_compl_eq_zero hψzero] at hweak
  have hmul := mul_le_mul_of_nonneg_left hint ε.property.1.le
  rw [mul_add, hweak] at hmul
  dsimp only [ψ] at hmul
  convert hmul using 1 <;> ring

-- Retain all the prescribed cut-level and domain premises of the application statement.
set_option linter.unusedVariables false in
/-- The reciprocal Poisson test controls the weighted logarithmic energy uniformly in the shift. -/
theorem poisson_log_energy_bound {d : ℕ} (U : MorsePotential d) {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) (b₀ b₁ b₂ : ℝ)
    (h01 : b₀ < b₁) (h12 : b₁ < b₂) (h₂ : b₂ < L.H)
    (hQ : IsSmoothBoundedDomain (P.u.val.val ∩ {x | U.U x < b₀}))
    (χ : (EuclideanSpace ℝ (Fin d)) → ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn χ 1 (P.u.val.val ∩ {x | U.U x ≤ b₁}) ∧
      tsupport χ ⊆ P.u.val.val ∩ {x | U.U x < b₂} ∧
      tsupport (gradient χ) ⊆ {x | b₁ ≤ U.U x} ∧ tsupport χ ⊆ (absorbingSet P)ᶜ) :
    ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1) (T : (EuclideanSpace ℝ (Fin d)) → ℝ)
      (g : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))),
      IsVariationalPoisson U.U (absorbingSet P) ε T g → Continuous T →
      (∀ x, 0 ≤ T x) → ∀ (a : ℝ), 0 < a →
      (∫ x, (χ x)^2 / (T x + a) ∂gibbs U.U ε) + ((ε : ℝ) / 2) *
        (∫ x, (χ x)^2 * ‖(T x + a)⁻¹ • g x‖ ^ 2 ∂gibbs U.U ε) ≤
        2 * (ε : ℝ) * (∫ x, ‖gradient χ x‖ ^ 2 ∂gibbs U.U ε) ∧
      2 * (ε : ℝ) * (∫ x, ‖gradient χ x‖ ^ 2 ∂gibbs U.U ε) ≤
        C * (ε : ℝ) * Real.exp (-b₁ / ε) := by
  obtain ⟨hχ, hc, hχrange, _, _, hlevel, hsep⟩ := hχ
  let f := fun x => ‖gradient χ x‖ ^ 2
  have hfc : Continuous f := (hχ.continuous_gradient (by simp)).norm.pow 2
  have hfs : HasCompactSupport f := hc.gradient.mono fun x hx hzero =>
    hx (by simp only [f, hzero, norm_zero, zero_pow (by decide : 2 ≠ 0)])
  let M := ∫ x, f x
  have hM : 0 ≤ M := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨1 + 2 * M, by positivity, fun ε T g hT hTc hT₀ a ha => ⟨?_, ?_⟩⟩
  · exact reciprocal_test_energy U _ (Geometry.absorbingSet_isMinimumBallTarget P)
      χ hχ hc hχrange hsep ε T g hT hTc hT₀ a ha
  · have hρ := continuous_gibbsDensity U.smooth.continuous ε
    -- Bound the weight on the derivative support and integrate against Lebesgue measure.
    have hbound : (∫ x, f x ∂gibbs U.U ε) ≤ Real.exp (-b₁ / ε) * M := by
      rw [gibbs_eq_withDensity,
        integral_withDensity_eq_integral_toReal_smul hρ.measurable.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
      simp only [ENNReal.toReal_ofReal (gibbsDensity_pos U.U ε _).le, smul_eq_mul]
      apply integral_mono ((hρ.mul hfc).integrable_of_hasCompactSupport hfs.mul_left)
        ((hfc.integrable_of_hasCompactSupport hfs).const_mul _)
      intro x
      by_cases hx : x ∈ tsupport (gradient χ)
      · exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right (neg_le_neg (hlevel hx)) ε.property.1.le)) (sq_nonneg _)
      · simp only [Pi.mul_apply, f, image_eq_zero_of_notMem_tsupport hx, norm_zero,
          zero_pow (by decide : 2 ≠ 0), mul_zero, le_refl]
    calc
      2 * (ε : ℝ) * (∫ x, f x ∂gibbs U.U ε) ≤ 2 * (ε : ℝ) * (Real.exp (-b₁ / ε) * M) :=
        mul_le_mul_of_nonneg_left hbound (mul_nonneg (by norm_num) ε.property.1.le)
      _ = (2 * M) * (ε : ℝ) * Real.exp (-b₁ / ε) := by ring
      _ ≤ (1 + 2 * M) * (ε : ℝ) * Real.exp (-b₁ / ε) := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) ε.property.1.le)
          (Real.exp_nonneg _)

-- Retain the dimension and measurability premises of the prescribed application statement.
set_option linter.unusedVariables false in
/-- Exponential Jensen inequality for the negative of a function averaged over a bounded set. -/
theorem exp_neg_average_le_average_exp_neg {d : ℕ} (hd : 1 ≤ d)
    (Q : Set (EuclideanSpace ℝ (Fin d))) (hQ : MeasurableSet Q)
    (hQb : Bornology.IsBounded Q) (hQv : 0 < volume Q)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (hv : IntegrableOn v Q)
    (he : IntegrableOn (fun x => Real.exp (-v x)) Q) :
    Real.exp (-(⨍ x in Q, v x)) ≤ ⨍ x in Q, Real.exp (-v x) := by
  let ν : Measure (EuclideanSpace ℝ (Fin d)) := (volume Q)⁻¹ • volume.restrict Q
  let : IsProbabilityMeasure ν :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hQv.ne' hQb.measure_lt_top.ne
  have hvν : Integrable (fun x => -v x) ν :=
    hv.neg.smul_measure (ENNReal.inv_ne_top.mpr hQv.ne')
  have heν : Integrable (fun x => Real.exp (-v x)) ν :=
    he.smul_measure (ENNReal.inv_ne_top.mpr hQv.ne')
  rw [setAverage_eq', setAverage_eq']
  simpa only [integral_neg] using
    EyringKramer.Localization.exponential_jensen ν (fun x => -v x) hvν heν

-- Adapted from the Apache-2.0 proof in EyringKramer/Localization/LogNormalization.lean.
/-- The regularized Poisson logarithm is close to its average on a smooth starting-cluster cut,
and the reciprocal of its exponential average is exponentially small. -/
theorem poisson_log_average_bound {d : ℕ} (U : MorsePotential d) {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) (b₀ b₁ b₂ : ℝ)
    (h01 : b₀ < b₁) (h12 : b₁ < b₂) (h₂ : b₂ < L.H)
    (hQ : IsSmoothBoundedDomain (P.u.val.val ∩ {x | U.U x < b₀}))
    (χ : (EuclideanSpace ℝ (Fin d)) → ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn χ 1 (P.u.val.val ∩ {x | U.U x ≤ b₁}) ∧
      tsupport χ ⊆ P.u.val.val ∩ {x | U.U x < b₂} ∧
      tsupport (gradient χ) ⊆ {x | b₁ ≤ U.U x} ∧ tsupport χ ⊆ (absorbingSet P)ᶜ) :
    ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1) (T : (EuclideanSpace ℝ (Fin d)) → ℝ)
      (g : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))),
      IsVariationalPoisson U.U (absorbingSet P) ε T g → Continuous T →
      (∀ x, 0 ≤ T x) → ∀ (a : ℝ), 0 < a →
      let Q := P.u.val.val ∩ {x | U.U x < b₀};
      let δ := b₁ - b₀;
      (∫ x in Q, |EyringKramer.Localization.poissonLog T a x -
        Real.log (EyringKramer.Localization.poissonLogScale Q T a)|) ≤
          C * Real.exp (-δ / (2 * ε)) ∧
      (EyringKramer.Localization.poissonLogScale Q T a)⁻¹ ≤
        C * (ε : ℝ) * Real.exp (-δ / ε) := by
  let Q := P.u.val.val ∩ {x | U.U x < b₀}
  change IsSmoothBoundedDomain Q at hQ
  obtain ⟨Cr, hCr, hreciprocal⟩ := poisson_log_energy_bound U P b₀ b₁ b₂ h01 h12 h₂ hQ χ hχ
  obtain ⟨hχ, hχc, _, hχone, _, _, hχB⟩ := hχ
  have hone (x) (hx : x ∈ Q) : χ x = 1 := hχone ⟨hx.1, hx.2.le.trans h01.le⟩
  have hQχ : Q ⊆ tsupport χ := fun x hx =>
    subset_tsupport χ (show χ x ≠ 0 by rw [hone x hx]; exact one_ne_zero)
  have hQclχ : closure Q ⊆ tsupport χ := closure_minimal hQχ (isClosed_tsupport χ)
  have hQcl : IsCompact (closure Q) := hQ.2.2.1.isCompact_closure
  have hQm := hQ.1.measurableSet
  have hQpos : 0 < volume Q := hQ.1.measure_pos volume hQ.2.1.nonempty
  obtain ⟨Cp, hCp, hpoincare⟩ := smooth_domain_poincare_l1_l2 U.dim_pos Q hQ
  let A := Cp * Real.sqrt (2 * Cr)
  let D := (volume.real Q)⁻¹ * Cr
  refine ⟨max A D, lt_of_lt_of_le (show 0 < A by dsimp [A]; positivity)
    (le_max_left _ _), ?_⟩
  intro ε T g hT hTc hTnonneg a ha
  have hε := ε.property.1
  have hB := Geometry.absorbingSet_isMinimumBallTarget P
  have hBo := (exterior_gibbs_restrict U (absorbingSet P) hB ε).1
  obtain ⟨hTs, hg⟩ :=
    variational_poisson_contDiffOn_and_ae_eq_gradient U (absorbingSet P) hB hBo ε T g hT hTc
  let v := EyringKramer.Localization.poissonLog T a
  let r : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (T x + a)⁻¹
  have hden (x) : 0 < T x + a := add_pos_of_nonneg_of_pos (hTnonneg x) ha
  have hr : Continuous r := (hTc.add continuous_const).inv₀ (fun x => (hden x).ne')
  have hvs : ContDiffOn ℝ 2 v (absorbingSet P)ᶜ :=
    ((hTs.of_le (by simp)).add contDiffOn_const).log (fun x _ => (hden x).ne')
  have hgv : ContinuousOn (gradient v) (absorbingSet P)ᶜ :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp_continuousOn
      ((hvs.fderiv_of_isOpen hBo (m := 0) (by decide)).continuousOn)
  obtain ⟨w, hw, hwg⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := ⟨Q, hQ.1⟩) (p := 2) hBo (hvs.of_le (by decide))
      hQcl subset_closure (hQclχ.trans hχB)
  simp only [TopologicalSpace.Opens.coe_mk] at hw hwg
  have hvLp : MemLp v 2 (volume.restrict Q) :=
    (Lp.memLp (TauCeti.W1p.value w)).ae_eq hw
  have hpoincare' : (∫ x in Q, |v x - (⨍ y in Q, v y)|) ≤
      Cp * Real.sqrt (∫ x in Q, ‖gradient v x‖ ^ 2) := by
    have hwavg := average_congr hw
    have hbound := hpoincare w
    rw [hwavg] at hbound
    have hleft := integral_congr_ae (hw.fun_comp (fun z => |z - (⨍ y in Q, v y)|))
    have hright := integral_congr_ae (hwg.fun_comp (fun z => ‖z‖ ^ 2))
    dsimp only [Function.comp_def] at hleft hright
    rw [hleft, hright] at hbound
    exact hbound
  -- The Gibbs density on Q is at least exp (-b₀ / ε).
  let weight := Real.exp (b₀ / (ε : ℝ))
  have hmeasure : volume.restrict Q ≤ ENNReal.ofReal weight • gibbs U.U ε := by
    rw [← withDensity_indicator_one hQm, gibbs_eq_withDensity,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_mono
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Q
    · rw [indicator_of_mem hx]
      change (1 : ℝ≥0∞) ≤ ENNReal.ofReal weight * ENNReal.ofReal (gibbsDensity U.U ε x)
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), gibbsDensity, ← Real.exp_add, ← add_div,
        ENNReal.one_le_ofReal, ← sub_eq_add_neg]
      have hxU : U.U x < b₀ := hx.2
      exact Real.one_le_exp (div_nonneg (sub_nonneg.mpr hxU.le) hε.le)
    · rw [indicator_of_notMem hx]
      exact bot_le
  let : IsLocallyFiniteMeasure (gibbs U.U ε) :=
    isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  have hχsqB : tsupport (fun x => χ x ^ 2) ⊆ (absorbingSet P)ᶜ :=
    (tsupport_comp_subset (g := fun y : ℝ => y ^ 2) (by simp) χ).trans hχB
  have hχsqc : HasCompactSupport (fun x => χ x ^ 2) :=
    hχc.comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  have hcompare (f : EuclideanSpace ℝ (Fin d) → ℝ)
      (hf : ContinuousOn f (absorbingSet P)ᶜ) (hfn : ∀ x, 0 ≤ f x) :
      (∫ x in Q, f x) ≤ weight * ∫ x, χ x ^ 2 * f x ∂gibbs U.U ε := by
    have hχsq : Continuous (fun x => χ x ^ 2) := hχ.continuous.pow 2
    have hfi : Integrable (fun x => χ x ^ 2 * f x) (gibbs U.U ε) := by
      simpa only [smul_eq_mul, mul_comm] using
        hχsq.integrable_smul_of_continuousOn hχsqc hχsqB hf (μ := gibbs U.U ε)
    calc
      (∫ x in Q, f x) = ∫ x in Q, χ x ^ 2 * f x := by
        apply setIntegral_congr_fun hQm
        intro x hx
        change f x = χ x ^ 2 * f x
        rw [hone x hx, one_pow, one_mul]
      _ ≤ weight * ∫ x, χ x ^ 2 * f x ∂gibbs U.U ε := by
        have hw : 0 ≤ weight := Real.exp_nonneg _
        simpa only [integral_smul_measure, ENNReal.toReal_ofReal hw, smul_eq_mul]
          using integral_mono_measure hmeasure
            (Filter.Eventually.of_forall fun x => mul_nonneg (sq_nonneg _) (hfn x))
            (hfi.smul_measure ENNReal.ofReal_ne_top)
  have hgradlog (x) (hx : x ∈ (absorbingSet P)ᶜ) :
      gradient v x = r x • gradient T x := by
    change gradient (fun y => Real.log (T y + a)) x = (T x + a)⁻¹ • gradient T x
    have hTd := (hTs.contDiffAt (hBo.mem_nhds hx)).differentiableAt (by simp)
    have hh := (Real.hasDerivAt_log (x := T x + a) (hden x).ne').comp_hasGradientAt
      (g := fun y => T y + a) (x := x) ((hTd.add_const a).hasGradientAt)
    simpa only [Function.comp_def, TauCeti.gradient_add_const] using hh.gradient
  have hgradint : (∫ x, χ x ^ 2 * ‖(T x + a)⁻¹ • g x‖ ^ 2 ∂gibbs U.U ε) =
      ∫ x, χ x ^ 2 * ‖gradient v x‖ ^ 2 ∂gibbs U.U ε := by
    apply integral_congr_ae
    filter_upwards [gibbs_absolutelyContinuous U.U ε hg] with x hxg
    by_cases hx : x ∈ tsupport χ
    · rw [hxg (hχB hx), hgradlog x (hχB hx)]
    · simp only [image_eq_zero_of_notMem_tsupport hx, zero_pow (by decide : 2 ≠ 0),
        zero_mul]
  let R := ∫ x, χ x ^ 2 * r x ∂gibbs U.U ε
  let G := ∫ x, χ x ^ 2 * ‖gradient v x‖ ^ 2 ∂gibbs U.U ε
  obtain ⟨htest, hcost⟩ := hreciprocal ε T g hT hTc hTnonneg a ha
  rw [hgradint] at htest
  have henergy : R + (ε : ℝ) / 2 * G ≤ Cr * (ε : ℝ) * Real.exp (-b₁ / (ε : ℝ)) := by
    simpa only [R, G, r, div_eq_mul_inv] using htest.trans hcost
  have hRnonneg : 0 ≤ R := integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (hden x).le)
  have hGnonneg : 0 ≤ G := integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hR : R ≤ Cr * (ε : ℝ) * Real.exp (-b₁ / (ε : ℝ)) :=
    (le_add_of_nonneg_right (mul_nonneg (by positivity) hGnonneg)).trans henergy
  have hG : G ≤ 2 * Cr * Real.exp (-b₁ / (ε : ℝ)) := by
    apply le_of_mul_le_mul_left _ (show 0 < (ε : ℝ) / 2 by positivity)
    calc
      (ε : ℝ) / 2 * G ≤ Cr * (ε : ℝ) * Real.exp (-b₁ / (ε : ℝ)) :=
        (le_add_of_nonneg_left hRnonneg).trans henergy
      _ = _ := by ring
  have hweight : weight * Real.exp (-b₁ / (ε : ℝ)) =
      Real.exp (-(b₁ - b₀) / (ε : ℝ)) := by
    dsimp only [weight]
    rw [← Real.exp_add, ← add_div]
    congr 1
    ring
  have hgradBound : (∫ x in Q, ‖gradient v x‖ ^ 2) ≤
      2 * Cr * Real.exp (-(b₁ - b₀) / (ε : ℝ)) := by
    calc
      (∫ x in Q, ‖gradient v x‖ ^ 2) ≤ weight * G :=
        hcompare _ (hgv.norm.pow 2) (fun _ => sq_nonneg _)
      _ ≤ weight * (2 * Cr * Real.exp (-b₁ / (ε : ℝ))) :=
        mul_le_mul_of_nonneg_left hG (Real.exp_nonneg _)
      _ = _ := by rw [mul_left_comm weight (2 * Cr), hweight]
  have hroot : Real.sqrt (Real.exp (-(b₁ - b₀) / (ε : ℝ))) =
      Real.exp (-(b₁ - b₀) / (2 * (ε : ℝ))) := by
    convert (Real.exp_half (-(b₁ - b₀) / (ε : ℝ))).symm using 1
    congr 1
    ring
  constructor
  · rw [EyringKramer.Localization.poissonLogScale, Real.log_exp]
    refine hpoincare'.trans ?_
    calc
      Cp * Real.sqrt (∫ x in Q, ‖gradient v x‖ ^ 2) ≤
          Cp * Real.sqrt (2 * Cr * Real.exp (-(b₁ - b₀) / (ε : ℝ))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgradBound) hCp.le
      _ = A * Real.exp (-(b₁ - b₀) / (2 * (ε : ℝ))) := by
        rw [Real.sqrt_mul (by positivity), hroot, ← mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _)
  · let : IsFiniteMeasure (volume.restrict Q) :=
      isFiniteMeasure_restrict.mpr hQ.2.2.1.measure_lt_top.ne
    have hexp (x : EuclideanSpace ℝ (Fin d)) : Real.exp (-v x) = r x := by
      change Real.exp (-(Real.log (T x + a))) = (T x + a)⁻¹
      rw [Real.exp_neg, Real.exp_log (hden x)]
    have hrint : IntegrableOn r Q :=
      (hr.continuousOn.integrableOn_compact hQcl).mono_set subset_closure
    have hjensen := exp_neg_average_le_average_exp_neg U.dim_pos Q hQm hQ.2.2.1 hQpos
      v (hvLp.integrable (by norm_num)) (by simpa only [hexp] using hrint)
    simp only [hexp, Real.exp_neg] at hjensen
    rw [setAverage_eq volume r Q, smul_eq_mul] at hjensen
    change (EyringKramer.Localization.poissonLogScale Q T a)⁻¹ ≤
      (volume.real Q)⁻¹ * (∫ x in Q, r x) at hjensen
    refine hjensen.trans ?_
    have hrecBound : (∫ x in Q, r x) ≤
        Cr * (ε : ℝ) * Real.exp (-(b₁ - b₀) / (ε : ℝ)) := by
      calc
        (∫ x in Q, r x) ≤ weight * R :=
          hcompare r hr.continuousOn (fun x => inv_nonneg.mpr (hden x).le)
        _ ≤ weight * (Cr * (ε : ℝ) * Real.exp (-b₁ / (ε : ℝ))) :=
          mul_le_mul_of_nonneg_left hR (Real.exp_nonneg _)
        _ = _ := by rw [mul_left_comm weight (Cr * (ε : ℝ)), hweight]
    calc
      (volume.real Q)⁻¹ * (∫ x in Q, r x) ≤
          (volume.real Q)⁻¹ * (Cr * (ε : ℝ) * Real.exp (-(b₁ - b₀) / (ε : ℝ))) :=
        mul_le_mul_of_nonneg_left hrecBound (inv_nonneg.mpr ENNReal.toReal_nonneg)
      _ = D * (ε : ℝ) * Real.exp (-(b₁ - b₀) / (ε : ℝ)) := by dsimp [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le) (Real.exp_nonneg _)


open TopologicalSpace TauCeti
open scoped Laplacian

-- Adapted from Localization/LocalEstimates.lean, using the multiwell local estimates.
private theorem flat_harnack {d : ℕ} (hd : 1 ≤ d) (M : ℝ) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (u : EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ), 0 ≤ r → Continuous b → Continuous u →
      (∀ x, 0 ≤ u x) →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4, ‖b x‖ ≤ M) →
      ContDiffOn ℝ 2 u (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4) →
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4,
        -(Δ u x) + ⟪b x, gradient u x⟫ = r) →
      ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        u x ≤ C * (sInf (u '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) + r) := by
  obtain ⟨p, hp, L, hL, hHarnack⟩ := weak_drift_weak_harnack hd M hM
  obtain ⟨A, hA, hUpper⟩ := (weak_drift_local_upper_bounds hd M hM).2.1 p hp
  refine ⟨A * (L + 1), mul_pos hA (add_pos hL zero_lt_one), ?_⟩
  intro b u r hr hb hu hu0 hbound hud heq
  have hw := EyringKramer.Localization.isWeakDriftSolution_of_contDiffOn
    (W := ⟨Metric.ball 0 4, Metric.isOpen_ball⟩)
    hb.continuousOn hud heq
  have hbnd := ae_restrict_of_forall_mem (μ := volume) Metric.isOpen_ball.measurableSet hbound
  have hfnd : ∀ᵐ _z ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4),
      |r| ≤ r := ae_of_all _ fun _ => (abs_of_nonneg hr).le
  have hup := (hUpper b (fun _ => r) u (gradient u) r hr hb.aestronglyMeasurable
    aestronglyMeasurable_const hbnd hfnd hw).2
  have hlow := (hHarnack b (fun _ => r) u (gradient u) r hr hb.aestronglyMeasurable
    aestronglyMeasurable_const hbnd hfnd hw (ae_of_all _ hu0)).2
  simp only [max_eq_left (hu0 _)] at hup
  let μ₁ := volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hinf : ∀ᵐ z ∂μ₁, essInf u μ₁ ≤ u z :=
    ae_essInf_le (Filter.isBoundedUnder_of_eventually_ge (ae_of_all μ₁ hu0))
  have hne : (u '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1).Nonempty :=
    ⟨u 0, 0, Metric.mem_ball_self zero_lt_one, rfl⟩
  have hi : essInf u μ₁ ≤ sInf (u '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    apply le_csInf hne
    rintro z ⟨y, hy, rfl⟩
    exact ContinuousOn.le_of_ae_le Metric.isOpen_ball continuousOn_const
      hu.continuousOn hinf y hy
  have hi0 : 0 ≤ sInf (u '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    apply le_csInf hne
    rintro z ⟨y, -, rfl⟩
    exact hu0 y
  intro x hx
  have hxup := ContinuousOn.le_of_ae_le Metric.isOpen_ball hu.continuousOn
    continuousOn_const hup x hx
  calc
    u x ≤ A * ((eLpNorm u (ENNReal.ofReal p) (volume.restrict (Metric.ball 0 2))).toReal +
        r) := hxup
    _ ≤ A * (L * (sInf (u '' Metric.ball 0 1) + r) + r) := by
      gcongr
      exact hlow.trans (mul_le_mul_of_nonneg_left (add_le_add hi (le_refl r)) hL.le)
    _ ≤ A * (L + 1) * (sInf (u '' Metric.ball 0 1) + r) := by
      rw [mul_assoc, add_mul, one_mul]
      gcongr
      exact le_add_of_nonneg_left hi0


/-- Rescaled Harnack and logarithmic normalization bound the solution on interior compacts. -/
theorem normalized_poisson_harnack_bound {d : ℕ} (U : MorsePotential d) {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) (b₀ b₁ b₂ : ℝ)
    (h01 : b₀ < b₁) (h12 : b₁ < b₂) (h₂ : b₂ < L.H)
    (hQ : IsSmoothBoundedDomain (P.u.val.val ∩ {x | U.U x < b₀}))
    (χ : (EuclideanSpace ℝ (Fin d)) → ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn χ 1 (P.u.val.val ∩ {x | U.U x ≤ b₁}) ∧
      tsupport χ ⊆ P.u.val.val ∩ {x | U.U x < b₂} ∧
      tsupport (gradient χ) ⊆ {x | b₁ ≤ U.U x} ∧ tsupport χ ⊆ (absorbingSet P)ᶜ)
    (Q' : Set (EuclideanSpace ℝ (Fin d))) (hQ' : IsCompact (closure Q'))
    (hQQ' : closure Q' ⊆ P.u.val.val ∩ {x | U.U x < b₀}) :
    ∃ M C₀ C ε₀ : ℝ, 0 ≤ M ∧ 0 < C₀ ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ (ε : Ioc (0 : ℝ) 1) (T : (EuclideanSpace ℝ (Fin d)) → ℝ)
        (g : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))),
        IsVariationalPoisson U.U (absorbingSet P) ε T g → Continuous T →
        (∀ x, 0 ≤ T x) → (ε : ℝ) ≤ ε₀ → ∀ (a : ℝ), 0 < a →
        let Q := P.u.val.val ∩ {x | U.U x < b₀};
        let F := EyringKramer.Localization.normalizedPoisson Q T a;
        let k := EyringKramer.Localization.poissonLogScale Q T a;
        (∀ x₀ : (EuclideanSpace ℝ (Fin d)), Metric.ball x₀ (4 * (ε : ℝ)) ⊆ Q →
          let f := fun y : (EuclideanSpace ℝ (Fin d)) => F (x₀ + (ε : ℝ) • y);
          (∀ y ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin d))) 4,
            ‖gradient U.U (x₀ + (ε : ℝ) • y)‖ ≤ M ∧
            -Δ f y + ⟪gradient U.U (x₀ + (ε : ℝ) • y), gradient f y⟫ = (ε : ℝ) / k) ∧
          (∀ y ∈ Metric.ball (0 : (EuclideanSpace ℝ (Fin d))) 1,
            f y ≤ C₀ * (sInf (f '' Metric.ball (0 : (EuclideanSpace ℝ (Fin d))) 1) +
              (ε : ℝ) / k)) ∧
          sInf (f '' Metric.ball (0 : (EuclideanSpace ℝ (Fin d))) 1) ≤ Real.exp 1) ∧
        ∀ x ∈ Q', F x ≤ C := by
  classical
  let Q := P.u.val.val ∩ {x | U.U x < b₀}
  have hQo : IsOpen Q := hQ.1
  have hQc : IsCompact (closure Q) := hQ.2.2.1.isCompact_closure
  have hQχ : closure Q ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    apply subset_tsupport
    change χ x ≠ 0
    rw [hχ.2.2.2.1 ⟨hx.1, hx.2.le.trans h01.le⟩]
    exact one_ne_zero
  have hQB : Q ⊆ (absorbingSet P)ᶜ := (subset_closure.trans hQχ).trans hχ.2.2.2.2.2.2
  obtain ⟨M, hM⟩ := hQc.exists_bound_of_continuousOn
    (U.smooth.continuous_gradient (by simp)).continuousOn
  let M' := max M 0
  have hM' : 0 ≤ M' := le_max_right _ _
  obtain ⟨H, hH, hharnack⟩ := flat_harnack U.dim_pos M' hM'
  obtain ⟨A₀, hA₀, hnorm⟩ := poisson_log_average_bound U P b₀ b₁ b₂ h01 h12 h₂ hQ χ hχ
  let B₁ := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
  let D := (volume.real B₁)⁻¹ * A₀
  let gap := (b₁ - b₀) / 2
  have hgap : 0 < gap := half_pos (sub_pos.mpr h01)
  have hexp (t : ℝ) : -gap * t⁻¹ = -(b₁ - b₀) / (2 * t) := by
    rw [← div_div, neg_div, div_eq_mul_inv]
  have hdecay : Tendsto
      (fun t : ℝ => D * t⁻¹ ^ d * Real.exp (-(b₁ - b₀) / (2 * t)))
      (𝓝[>] 0) (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (d : ℝ) gap hgap).comp
      tendsto_inv_nhdsGT_zero).const_mul D
    simpa only [Function.comp_apply, Real.rpow_natCast, hexp, mul_zero, mul_assoc] using h
  obtain ⟨η, hη, hsmall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hdecay.eventually (gt_mem_nhds zero_lt_one))
  obtain ⟨ρ, hρ, hthick⟩ := hQ'.exists_thickening_subset_open hQo hQQ'
  refine ⟨M', H, H * (Real.exp 1 + A₀), min η (ρ / 4), hM', hH,
    mul_pos hH (add_pos (Real.exp_pos _) hA₀), lt_min hη (by positivity), ?_⟩
  intro ε T g hT hTc hT0 hε a ha
  let F := EyringKramer.Localization.normalizedPoisson Q T a
  let k := EyringKramer.Localization.poissonLogScale Q T a
  have hk : 0 < k := Real.exp_pos _
  have hden (x) : 0 < T x + a := add_pos_of_nonneg_of_pos (hT0 x) ha
  have hFc : Continuous F := (hTc.add continuous_const).div_const k
  have hF0 (x) : 0 ≤ F x := div_nonneg (hden x).le hk.le
  obtain ⟨S, hST, hSc, -, hSs, -, hSeq⟩ := variational_poisson_exists_classical U
    (absorbingSet P) (Geometry.absorbingSet_isMinimumBallTarget P) ε T g hT
  have hST' : S = T := (Continuous.ae_eq_iff_eq volume hSc hTc).mp hST
  rw [hST'] at hSs hSeq
  have hBo : IsOpen (absorbingSet P)ᶜ := (isClosed_absorbingSet P).isOpen_compl
  have hlocal (x₀ : EuclideanSpace ℝ (Fin d))
      (hball : Metric.ball x₀ (4 * (ε : ℝ)) ⊆ Q) :
      let f := fun y : EuclideanSpace ℝ (Fin d) => F (x₀ + (ε : ℝ) • y);
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4,
        ‖gradient U.U (x₀ + (ε : ℝ) • y)‖ ≤ M' ∧
          -Δ f y + ⟪gradient U.U (x₀ + (ε : ℝ) • y), gradient f y⟫ = (ε : ℝ) / k) ∧
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
        f y ≤ H * (sInf (f '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) +
          (ε : ℝ) / k)) ∧
      sInf (f '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) ≤ Real.exp 1 := by
    let f := fun y : EuclideanSpace ℝ (Fin d) => F (x₀ + (ε : ℝ) • y)
    let b := fun y : EuclideanSpace ℝ (Fin d) => gradient U.U (x₀ + (ε : ℝ) • y)
    have hxQ (y) (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4) :
        x₀ + (ε : ℝ) • y ∈ Q := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos ε.property.1, mul_comm 4]
      exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) ε.property.1
    have hb (y) (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4) : ‖b y‖ ≤ M' :=
      (hM _ (subset_closure (hxQ y hy))).trans (le_max_left _ _)
    have heq (y) (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4) :
        -Δ f y + ⟪b y, gradient f y⟫ = (ε : ℝ) / k := by
      exact EyringKramer.Localization.normalizedPoisson_rescaled_eq_of_generator
        U.U ε Q T a x₀ y
        ((hSs.contDiffAt (hBo.mem_nhds (hQB (hxQ y hy)))).of_le (by simp))
        (neg_eq_iff_eq_neg.mp (hSeq _ (hQB (hxQ y hy))))
    have hmap : MapsTo (fun y => x₀ + (ε : ℝ) • y)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4) (absorbingSet P)ᶜ :=
      fun y hy => hQB (hxQ y hy)
    have hN : ContDiffOn ℝ 2 F (absorbingSet P)ᶜ :=
      ((hSs.of_le (by simp)).add contDiffOn_const).div_const k
    have hac : Continuous (fun y : EuclideanSpace ℝ (Fin d) => x₀ + (ε : ℝ) • y) := by
      fun_prop
    have hfc : Continuous f := hFc.comp hac
    have hfd : ContDiffOn ℝ 2 f (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4) :=
      hN.comp (by fun_prop) hmap
    have hbc : Continuous b :=
      (U.smooth.continuous_gradient (by simp)).comp
        hac
    refine ⟨fun y hy => ⟨hb y hy, heq y hy⟩,
      hharnack b f ((ε : ℝ) / k) (div_nonneg ε.property.1.le hk.le) hbc hfc
        (fun y => hF0 _) hb hfd heq, ?_⟩
    -- This estimate uses the global logarithmic integral for every eligible ball.
    let B := Metric.ball x₀ (ε : ℝ)
    let v := fun x => |Real.log (F x)|
    have hv (x) : v x = |EyringKramer.Localization.poissonLog T a x - Real.log k| := by
      change |Real.log ((T x + a) / k)| = _
      rw [Real.log_div (hden x).ne' hk.ne']
      rfl
    have hvc : Continuous v := (hFc.log (fun x => (div_pos (hden x) hk).ne')).abs
    have hvQ : IntegrableOn v Q :=
      (hvc.continuousOn.integrableOn_compact hQc).mono_set subset_closure
    have hBQ : B ⊆ Q := (Metric.ball_subset_ball (by linarith only [ε.property.1])).trans hball
    have hI : (∫ x in B, v x) ≤ A₀ * Real.exp (-(b₁ - b₀) / (2 * (ε : ℝ))) := by
      calc
        (∫ x in B, v x) ≤ ∫ x in Q, v x :=
          integral_mono_measure (Measure.restrict_mono hBQ le_rfl)
            (Eventually.of_forall fun x => abs_nonneg _) hvQ
        _ ≤ _ := by simpa only [hv] using (hnorm ε T g hT hTc hT0 a ha).1
    have hvolume : volume.real B = (ε : ℝ) ^ d * volume.real B₁ := by
      rw [measureReal_def, volume.addHaar_ball_of_pos x₀ ε.property.1,
        finrank_euclideanSpace_fin, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg ε.property.1.le _), ← measureReal_def]
    have havg : (⨍ x in B, v x) ≤
        D * (ε : ℝ)⁻¹ ^ d * Real.exp (-(b₁ - b₀) / (2 * (ε : ℝ))) := by
      rw [setAverage_eq, smul_eq_mul]
      calc
        (volume.real B)⁻¹ * (∫ x in B, v x) ≤
            (volume.real B)⁻¹ * (A₀ * Real.exp (-(b₁ - b₀) / (2 * (ε : ℝ)))) :=
          mul_le_mul_of_nonneg_left hI (inv_nonneg.mpr ENNReal.toReal_nonneg)
        _ = _ := by rw [hvolume, mul_inv, ← inv_pow]; dsimp [D]; ring
    obtain ⟨z, hz, hzv⟩ := exists_le_setAverage
      (Metric.measure_ball_pos volume x₀ ε.property.1).ne' measure_ball_lt_top.ne
      (hvQ.mono_set hBQ)
    have hsmall' := hsmall (show (ε : ℝ) ∈ Ioc 0 η from
      ⟨ε.property.1, hε.trans (min_le_left _ _)⟩)
    have hzvalue : F z ≤ Real.exp 1 :=
      Real.le_exp_of_log_le ((le_abs_self _).trans ((hzv.trans havg).trans hsmall'.le))
    let y := (ε : ℝ)⁻¹ • (z - x₀)
    have hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [mem_ball_zero_iff]
      exact (norm_inv_smul_lt_one_iff ε.property.1).2 (by
        simpa only [Metric.mem_ball, dist_eq_norm] using hz)
    have hxy : x₀ + (ε : ℝ) • y = z := by
      dsimp only [y]
      rw [smul_smul, mul_inv_cancel₀ ε.property.1.ne', one_smul, add_sub_cancel]
    have hbelow : BddBelow (f '' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      ⟨0, by rintro w ⟨t, -, rfl⟩; exact hF0 _⟩
    exact (csInf_le hbelow ⟨y, hy, rfl⟩).trans (by simpa only [f, hxy] using hzvalue)
  refine ⟨hlocal, ?_⟩
  intro x hx
  have hball : Metric.ball x (4 * (ε : ℝ)) ⊆ Q := by
    intro z hz
    have hερ : 4 * (ε : ℝ) ≤ ρ := by
      have hh := hε.trans (min_le_right η (ρ / 4))
      linarith only [hh]
    exact hthick (Metric.mem_thickening_iff.mpr
      ⟨x, subset_closure hx, (Metric.mem_ball.mp hz).trans_le hερ⟩)
  obtain ⟨-, hupper, hinf⟩ := hlocal x hball
  have hupper' := hupper 0 (Metric.mem_ball_self zero_lt_one)
  simp only [smul_zero, add_zero] at hupper'
  have hinv : k⁻¹ ≤ A₀ := by
    calc
      k⁻¹ ≤ A₀ * (ε : ℝ) * Real.exp (-(b₁ - b₀) / (ε : ℝ)) :=
        (hnorm ε T g hT hTc hT0 a ha).2
      _ ≤ A₀ * 1 * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left ε.property.2 hA₀.le)
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (sub_nonneg.mpr h01.le)) ε.property.1.le))
        (Real.exp_nonneg _) (mul_nonneg hA₀.le zero_le_one)
      _ = A₀ := by rw [mul_one, mul_one]
  have hforce : (ε : ℝ) / k ≤ A₀ := by
    rw [div_eq_mul_inv]
    exact (mul_le_mul ε.property.2 hinv (inv_nonneg.mpr hk.le) zero_le_one).trans_eq
      (one_mul _)
  exact hupper'.trans (mul_le_mul_of_nonneg_left (add_le_add hinf hforce) hH.le)

/-- The normalized Poisson solution is exponentially close to one in interior L². -/
theorem normalized_poisson_sub_one_l2_le {d : ℕ} (U : MorsePotential d) {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) (b₀ b₁ b₂ : ℝ)
    (h01 : b₀ < b₁) (h12 : b₁ < b₂) (h₂ : b₂ < L.H)
    (hQ : IsSmoothBoundedDomain (P.u.val.val ∩ {x | U.U x < b₀}))
    (χ : (EuclideanSpace ℝ (Fin d)) → ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn χ 1 (P.u.val.val ∩ {x | U.U x ≤ b₁}) ∧
      tsupport χ ⊆ P.u.val.val ∩ {x | U.U x < b₂} ∧
      tsupport (gradient χ) ⊆ {x | b₁ ≤ U.U x} ∧ tsupport χ ⊆ (absorbingSet P)ᶜ)
    (Q' : Set (EuclideanSpace ℝ (Fin d))) (hQ' : IsCompact (closure Q'))
    (hQQ' : closure Q' ⊆ P.u.val.val ∩ {x | U.U x < b₀}) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ (ε : Ioc (0 : ℝ) 1) (T : (EuclideanSpace ℝ (Fin d)) → ℝ)
      (g : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))),
      IsVariationalPoisson U.U (absorbingSet P) ε T g → Continuous T →
      (∀ x, 0 ≤ T x) → (ε : ℝ) ≤ ε₀ → ∀ (a : ℝ), 0 < a →
      let Q := P.u.val.val ∩ {x | U.U x < b₀};
      let δ := b₁ - b₀;
      (eLpNorm (fun x => EyringKramer.Localization.normalizedPoisson Q T a x - 1) 2
        (volume.restrict Q')).toReal ≤ C * Real.exp (-δ / (4 * ε)) := by
  let Q := P.u.val.val ∩ {x | U.U x < b₀}
  obtain ⟨_, _, H, ε₀, _, _, hH, hε₀, hbound⟩ :=
    normalized_poisson_harnack_bound U P b₀ b₁ b₂ h01 h12 h₂ hQ χ hχ (closure Q')
      (by rwa [closure_closure]) (by rwa [closure_closure])
  obtain ⟨D, hD, hmean⟩ := poisson_log_average_bound U P b₀ b₁ b₂ h01 h12 h₂ hQ χ hχ
  let B := H + 1
  have hB : 0 < B := add_pos hH zero_lt_one
  refine ⟨Real.sqrt (B ^ 2 * D), Real.sqrt_pos.mpr (mul_pos (pow_pos hB _) hD), ε₀, hε₀, ?_⟩
  intro ε T g hT hTc hT0 hε a ha
  let F := EyringKramer.Localization.normalizedPoisson Q T a
  let k := EyringKramer.Localization.poissonLogScale Q T a
  have hk : 0 < k := Real.exp_pos _
  have hden (x) : 0 < T x + a := add_pos_of_nonneg_of_pos (hT0 x) ha
  have hF : Continuous F := (hTc.add continuous_const).div_const k
  have hFpos (x) : 0 < F x := div_pos (hden x) hk
  have hlog (x) : Real.log (F x) = EyringKramer.Localization.poissonLog T a x - Real.log k :=
    Real.log_div (hden x).ne' hk.ne'
  have hupper : ∀ x ∈ closure Q', F x ≤ H := (hbound ε T g hT hTc hT0 hε a ha).2
  have hpointwise (x) (hx : x ∈ closure Q') : (F x - 1) ^ 2 ≤ B ^ 2 * |Real.log (F x)| := by
    have hFB : F x ≤ B := (hupper x hx).trans (le_add_of_nonneg_right zero_le_one)
    have hdiff : |F x - 1| ≤ B := abs_le.mpr
      ⟨by dsimp only [B]; linarith only [hFpos x, hH], (sub_le_self _ zero_le_one).trans hFB⟩
    have hlogB : 0 ≤ Real.log B := Real.log_nonneg (le_add_of_nonneg_left hH.le)
    have hLip : |F x - 1| ≤ B * |Real.log (F x)| := by
      simpa only [Real.exp_log (hFpos x), Real.exp_zero, Real.exp_log hB, sub_zero] using
        Real.abs_exp_sub_exp_le (Real.log_le_log (hFpos x) hFB) hlogB
    calc
      (F x - 1) ^ 2 = |F x - 1| * |F x - 1| := by rw [← sq_abs, pow_two]
      _ ≤ B * (B * |Real.log (F x)|) := mul_le_mul hdiff hLip (abs_nonneg _) hB.le
      _ = B ^ 2 * |Real.log (F x)| := by rw [pow_two, mul_assoc]
  have hlogc : Continuous (fun x => |Real.log (F x)|) :=
    (hF.log (fun x => (hFpos x).ne')).abs
  have hlogi : IntegrableOn (fun x => |Real.log (F x)|) Q :=
    (hlogc.continuousOn.integrableOn_compact hQ.2.2.1.isCompact_closure).mono_set subset_closure
  have hμ : volume.restrict Q' ≤ volume.restrict (closure Q') :=
    Measure.restrict_mono_set _ subset_closure
  have hμQ : volume.restrict Q' ≤ volume.restrict Q :=
    hμ.trans (Measure.restrict_mono_set _ hQQ')
  have hdev : Continuous (fun x => F x - 1) := hF.sub continuous_const
  have hsquare : IntegrableOn (fun x => (F x - 1) ^ 2) Q' :=
    ((hdev.pow 2).continuousOn.integrableOn_compact hQ').mono_set subset_closure
  have hI : (∫ x in Q', (F x - 1) ^ 2) ≤
      (B ^ 2 * D) * Real.exp (-(b₁ - b₀) / (2 * (ε : ℝ))) := calc
    _ ≤ ∫ x in Q', B ^ 2 * |Real.log (F x)| :=
      integral_mono_ae hsquare ((Integrable.mono_measure hlogi hμQ).const_mul _)
        (ae_mono hμ (ae_restrict_of_forall_mem isClosed_closure.measurableSet hpointwise))
    _ = B ^ 2 * ∫ x in Q', |Real.log (F x)| := integral_const_mul _ _
    _ ≤ B ^ 2 * ∫ x in Q, |Real.log (F x)| :=
      mul_le_mul_of_nonneg_left
        (integral_mono_measure hμQ (ae_of_all _ fun x => abs_nonneg _) hlogi) (sq_nonneg _)
    _ ≤ B ^ 2 * (D * Real.exp (-(b₁ - b₀) / (2 * (ε : ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa only [hlog] using (hmean ε T g hT hTc hT0 a ha).1
    _ = _ := (mul_assoc _ _ _).symm
  change (eLpNorm (fun x => F x - 1) 2 (volume.restrict Q')).toReal ≤ _
  rw [toReal_eLpNorm, lpNorm_two_eq_sqrt_integral_norm_sq hdev.aestronglyMeasurable]
  simp_rw [Real.norm_eq_abs, sq_abs]
  refine (Real.sqrt_le_sqrt hI).trans_eq ?_
  rw [Real.sqrt_mul (mul_nonneg (sq_nonneg _) hD.le), ← Real.exp_half]
  congr 2
  ring

/-- The normalized solution is uniformly flat on the observation compact, and its logarithmic
scale has a finite positive right limit as the regularizing shift decreases to zero. -/
theorem normalized_poisson_uniform_and_scale_limit {d : ℕ} (U : MorsePotential d)
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (b₀ b₁ b₂ : ℝ) (h01 : b₀ < b₁) (h12 : b₁ < b₂) (h₂ : b₂ < L.H)
    (hQ : IsSmoothBoundedDomain (P.u.val.val ∩ {x | U.U x < b₀}))
    (χ : (EuclideanSpace ℝ (Fin d)) → ℝ)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      EqOn χ 1 (P.u.val.val ∩ {x | U.U x ≤ b₁}) ∧
      tsupport χ ⊆ P.u.val.val ∩ {x | U.U x < b₂} ∧
      tsupport (gradient χ) ⊆ {x | b₁ ≤ U.U x} ∧ tsupport χ ⊆ (absorbingSet P)ᶜ)
    (Q' : Set (EuclideanSpace ℝ (Fin d))) (hQ' : IsCompact (closure Q'))
    (hQQ' : closure Q' ⊆ P.u.val.val ∩ {x | U.U x < b₀})
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (_hKu : K ⊆ P.u.val.val)
    (hKQ' : K ∪ {P.m.val} ⊆ interior Q') :
    ∃ C > 0, ∃ ε₀ > 0, ∀ (ε : Ioc (0 : ℝ) 1)
      (T : (EuclideanSpace ℝ (Fin d)) → ℝ)
      (g : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))),
      IsVariationalPoisson U.U (absorbingSet P) ε T g → Continuous T →
      (∀ x, 0 ≤ T x) → (ε : ℝ) ≤ ε₀ →
      let Q := P.u.val.val ∩ {x | U.U x < b₀};
      let δ := b₁ - b₀;
      (∀ (a : ℝ), 0 < a → ∀ x ∈ K ∪ {P.m.val},
        |EyringKramer.Localization.normalizedPoisson Q T a x - 1| ≤
          C * ((ε : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-δ / (4 * ε)) +
            (ε : ℝ) / EyringKramer.Localization.poissonLogScale Q T a)) ∧
      ∃ k : ℝ, 0 < k ∧ Tendsto (EyringKramer.Localization.poissonLogScale Q T)
        (𝓝[>] 0) (𝓝 k) := by
  let Q := P.u.val.val ∩ {x | U.U x < b₀}
  let W := interior Q'
  let S := K ∪ {P.m.val}
  have hW : IsOpen W := isOpen_interior
  have hWc : IsCompact (closure W) :=
    hQ'.of_isClosed_subset isClosed_closure (closure_mono interior_subset)
  have hWQ : closure W ⊆ Q := (closure_mono interior_subset).trans hQQ'
  have hSc : IsCompact S := hK.union (isCompact_singleton)
  obtain ⟨ρ, hρ, hthick⟩ := hSc.exists_thickening_subset_open hW hKQ'
  obtain ⟨M, _, _, η, hM, _, _, hη, hrescale⟩ :=
    normalized_poisson_harnack_bound U P b₀ b₁ b₂ h01 h12 h₂ hQ χ hχ W hWc hWQ
  obtain ⟨D, hD, θ, hθ, hl2⟩ :=
    normalized_poisson_sub_one_l2_le U P b₀ b₁ b₂ h01 h12 h₂ hQ χ hχ W hWc hWQ
  obtain ⟨B, hB, hupper⟩ := (weak_drift_local_upper_bounds U.dim_pos M hM).2.2
  obtain ⟨A₀, hA₀, hmean⟩ := poisson_log_average_bound U P b₀ b₁ b₂ h01 h12 h₂ hQ χ hχ
  refine ⟨B * (D + 1), mul_pos hB (add_pos hD zero_lt_one),
    min η (min θ (ρ / 4)), lt_min hη (lt_min hθ (by positivity)), ?_⟩
  intro ε T g hT hTc hT0 hε
  have hεη : (ε : ℝ) ≤ η := hε.trans (min_le_left _ _)
  have hεθ : (ε : ℝ) ≤ θ :=
    hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hερ : 4 * (ε : ℝ) ≤ ρ := by
    have := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith only [this]
  have hQB : Q ⊆ (absorbingSet P)ᶜ := by
    intro x hx
    apply hχ.2.2.2.2.2.2
    apply subset_tsupport
    change χ x ≠ 0
    rw [hχ.2.2.2.1 ⟨hx.1, hx.2.le.trans h01.le⟩]
    exact one_ne_zero
  obtain ⟨R, hRT, hRc, -, hRs, -, -⟩ := variational_poisson_exists_classical U
    (absorbingSet P) (Geometry.absorbingSet_isMinimumBallTarget P) ε T g hT
  have hRT' : R = T := (Continuous.ae_eq_iff_eq volume hRc hTc).mp hRT
  rw [hRT'] at hRs
  constructor
  · intro a ha x₀ hx₀
    let k := EyringKramer.Localization.poissonLogScale Q T a
    let N := EyringKramer.Localization.normalizedPoisson Q T a
    let v := fun y : EuclideanSpace ℝ (Fin d) => N (x₀ + (ε : ℝ) • y)
    let u := fun y => v y - 1
    let b := fun y : EuclideanSpace ℝ (Fin d) => gradient U.U (x₀ + (ε : ℝ) • y)
    let F := (ε : ℝ) / k
    have hF : 0 ≤ F := div_nonneg ε.property.1.le (Real.exp_pos _).le
    have hac : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) => x₀ + (ε : ℝ) • y) := by
      fun_prop
    have hNc : Continuous N := (hTc.add continuous_const).div_const k
    have hvc : Continuous v := hNc.comp hac.continuous
    have huc : Continuous u := hvc.sub continuous_const
    have hb : Continuous b := (U.smooth.continuous_gradient (by simp)).comp hac.continuous
    have hball : Metric.ball x₀ (4 * (ε : ℝ)) ⊆ W := by
      intro x hx
      apply hthick
      exact Metric.mem_thickening_iff.mpr ⟨x₀, hx₀, (Metric.mem_ball.mp hx).trans_le hερ⟩
    have hxW (y) (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4) :
        x₀ + (ε : ℝ) • y ∈ W := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos ε.property.1, mul_comm 4]
      exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) ε.property.1
    have hmap : MapsTo (fun y => x₀ + (ε : ℝ) • y)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4) (absorbingSet P)ᶜ :=
      fun y hy => hQB (hWQ (subset_closure (hxW y hy)))
    have hvd : ContDiffOn ℝ 2 v (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4) :=
      (((hRs.of_le (by simp)).add contDiffOn_const).div_const k).comp hac.contDiffOn hmap
    have hud : ContDiffOn ℝ 2 u (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4) :=
      hvd.sub contDiffOn_const
    have heq := (hrescale ε T g hT hTc hT0 hεη a ha).1 x₀
      (hball.trans (subset_closure.trans hWQ))
    have hueq : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 4,
        -(Δ u y) + ⟪b y, gradient u y⟫ = F := by
      intro y hy
      have hvy := hvd.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
      have hΔ : Δ u y = Δ v y := by
        change (Δ (v - (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ)))) y = Δ v y
        rw [hvy.laplacian_sub contDiffAt_const, InnerProductSpace.laplacian_const,
          Pi.zero_apply, sub_zero]
      have hgrad : gradient u y = gradient v y := by
        change gradient (fun z => v z + -(1 : ℝ)) y = _
        exact gradient_add_const _
      rw [hΔ, hgrad]
      exact (heq.1 y hy).2
    have hu2 : MemLp u 2 (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)) :=
      huc.continuousOn.memLp_restrict_of_subset_isCompact (isCompact_closedBall 0 2)
        Metric.isOpen_ball.measurableSet Metric.ball_subset_closedBall 2
    have hw := EyringKramer.Localization.isWeakDriftSolution_of_contDiffOn
      (W := ⟨Metric.ball 0 4, Metric.isOpen_ball⟩) hb.continuousOn hud hueq
    have hsigned := hupper b (fun _ => F) u (gradient u) F hF
      hb.aestronglyMeasurable aestronglyMeasurable_const
      (ae_restrict_of_forall_mem Metric.isOpen_ball.measurableSet
        (fun y hy => (heq.1 y hy).1))
      (ae_of_all _ fun _ => (abs_of_nonneg hF).le) hw
    have hsign (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
        σ * u 0 ≤ B * ((eLpNorm u 2 (volume.restrict (Metric.ball 0 2))).toReal + F) := by
      obtain ⟨_, _, hup⟩ := hsigned σ hσ
      norm_num only [ENNReal.ofReal_ofNat] at hup
      have hnorm : (eLpNorm (fun y => max (σ * u y) 0) 2
          (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2))).toReal ≤
          (eLpNorm u 2 (volume.restrict (Metric.ball 0 2))).toReal := by
        apply ENNReal.toReal_mono hu2.eLpNorm_ne_top
        apply eLpNorm_mono ((huc.const_mul σ).max continuous_const).aestronglyMeasurable
        intro y
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
        rcases hσ with rfl | rfl
        · simpa only [one_mul] using max_le (le_abs_self (u y)) (abs_nonneg (u y))
        · simpa only [neg_one_mul] using max_le (neg_le_abs (u y)) (abs_nonneg (u y))
      have hcenter := ContinuousOn.le_of_ae_le Metric.isOpen_ball
        ((huc.const_mul σ).max continuous_const).continuousOn continuousOn_const hup
        0 (Metric.mem_ball_self zero_lt_one)
      exact (le_max_left _ _).trans
        (hcenter.trans (mul_le_mul_of_nonneg_left (add_le_add hnorm le_rfl) hB.le))
    have hpoint : |u 0| ≤ B *
        ((eLpNorm u 2 (volume.restrict (Metric.ball 0 2))).toReal + F) := by
      apply abs_le.mpr
      constructor
      · have hminus := hsign (-1) (Or.inr rfl)
        rw [neg_one_mul] at hminus
        exact neg_le.mp hminus
      · simpa only [one_mul] using hsign 1 (Or.inl rfl)
    have hmem : MemLp (fun x => N x - 1) 2 (volume.restrict W) :=
      (hNc.sub continuous_const).continuousOn.memLp_restrict_of_subset_isCompact hWc
        hW.measurableSet subset_closure 2
    -- Apply the affine integral formula to the squared deviation on this observation ball.
    let B₂ := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2
    let E := (ε : ℝ) • (LinearMap.id :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    have hdet : LinearMap.det E = (ε : ℝ) ^ d := by
      simp only [E, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace,
        Fintype.card_fin, mul_one]
    have himage : (fun y => x₀ + E y) '' B₂ ⊆ W := by
      rintro _ ⟨y, hy, rfl⟩
      exact hxW y (Metric.ball_subset_ball (by norm_num) hy)
    have hchange := E.integral_image_affine x₀ (fun x => ‖N x - 1‖ ^ 2) B₂ volume
    simp only [hdet, abs_of_pos (pow_pos ε.property.1 d), smul_eq_mul,
      integral_const_mul] at hchange
    have hI : (ε : ℝ) ^ d * (∫ y in B₂, ‖u y‖ ^ 2) ≤ ∫ x in W, ‖N x - 1‖ ^ 2 := by
      calc
        _ = ∫ x in (fun y => x₀ + E y) '' B₂, ‖N x - 1‖ ^ 2 := hchange.symm
        _ ≤ _ := setIntegral_mono_set (hmem.integrable_norm_pow two_ne_zero)
          (ae_of_all _ fun x => sq_nonneg _) (Eventually.of_forall himage)
    have hI' : (∫ y in B₂, ‖u y‖ ^ 2) ≤
        ((ε : ℝ) ^ d)⁻¹ * ∫ x in W, ‖N x - 1‖ ^ 2 := by
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ (pow_pos ε.property.1 d)).mpr (by
        simpa only [mul_comm] using hI)
    have hUnorm : eLpNorm u 2 (volume.restrict B₂) =
        ENNReal.ofReal (Real.sqrt (∫ y in B₂, ‖u y‖ ^ 2)) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div] using
        hu2.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    have hNnorm : eLpNorm (fun x => N x - 1) 2 (volume.restrict W) =
        ENNReal.ofReal (Real.sqrt (∫ x in W, ‖N x - 1‖ ^ 2)) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.sqrt_eq_rpow, one_div] using
        hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    have hroot : Real.sqrt (((ε : ℝ) ^ d)⁻¹) = (ε : ℝ) ^ (-(d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, Real.inv_rpow (pow_pos ε.property.1 d).le,
        ← Real.rpow_natCast, ← Real.rpow_mul ε.property.1.le, ← Real.rpow_neg ε.property.1.le]
      congr 1
      ring
    have hscale : (eLpNorm u 2 (volume.restrict B₂)).toReal ≤
        (ε : ℝ) ^ (-(d : ℝ) / 2) *
          (eLpNorm (fun x => N x - 1) 2 (volume.restrict W)).toReal := by
      rw [hUnorm, hNnorm, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
        ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
      refine (Real.sqrt_le_sqrt hI').trans_eq ?_
      rw [Real.sqrt_mul (inv_pos.mpr (pow_pos ε.property.1 d)).le, hroot]
    have hnorm := hl2 ε T g hT hTc hT0 hεθ a ha
    have hfinal : |u 0| ≤ B * (D * ((ε : ℝ) ^ (-(d : ℝ) / 2) *
        Real.exp (-(b₁ - b₀) / (4 * (ε : ℝ)))) + F) := by
      apply hpoint.trans
      apply mul_le_mul_of_nonneg_left _ hB.le
      apply add_le_add _ le_rfl
      exact hscale.trans ((mul_le_mul_of_nonneg_left hnorm
        (Real.rpow_nonneg ε.property.1.le _)).trans_eq (by ring))
    have hnonneg : 0 ≤ (ε : ℝ) ^ (-(d : ℝ) / 2) *
        Real.exp (-(b₁ - b₀) / (4 * (ε : ℝ))) :=
      mul_nonneg (Real.rpow_nonneg ε.property.1.le _) (Real.exp_pos _).le
    change |N x₀ - 1| ≤ _
    have hu0 : u 0 = N x₀ - 1 := by simp only [u, v, smul_zero, add_zero]
    rw [hu0] at hfinal
    apply hfinal.trans
    change B * (D * _ + F) ≤ B * (D + 1) * (_ + F)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hB.le
    nlinarith only [hnonneg, hF, mul_nonneg hD.le hF]
  · -- The fixed-noise scale argument adapts Localization/LogLimit.lean (Apache-2.0).
    have hQpos : volume Q ≠ 0 := (hQ.1.measure_pos volume hQ.2.1.nonempty).ne'
    have hQc : IsCompact (closure Q) := hQ.2.2.1.isCompact_closure
    let ν := ProbabilityTheory.cond volume Q
    have havg (f : EuclideanSpace ℝ (Fin d) → ℝ) :
        (⨍ x in Q, f x) = ∫ x, f x ∂ν := setAverage_eq' volume f Q
    have hint (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : Continuous f) : Integrable f ν :=
      ((hf.continuousOn.integrableOn_compact hQc).mono_set subset_closure).smul_measure
        (ENNReal.inv_ne_top.mpr hQpos)
    have hden (a : ℝ) (ha : 0 < a) (x : EuclideanSpace ℝ (Fin d)) : 0 < T x + a :=
      add_pos_of_nonneg_of_pos (hT0 x) ha
    have hlog (a : ℝ) (ha : 0 < a) :
        Integrable (EyringKramer.Localization.poissonLog T a) ν :=
      hint _ ((hTc.add continuous_const).log fun x => (hden a ha x).ne')
    let scale := EyringKramer.Localization.poissonLogScale Q T
    have hpos (a : ℝ) : 0 < scale a := Real.exp_pos _
    have hmono : MonotoneOn scale (Ioi 0) := by
      intro a₁ ha₁ a₂ ha₂ hle
      unfold scale EyringKramer.Localization.poissonLogScale
      rw [havg, havg]
      exact Real.exp_le_exp.mpr <| integral_mono_ae (hlog a₁ ha₁) (hlog a₂ ha₂)
        (Eventually.of_forall fun x =>
          Real.log_le_log (hden a₁ ha₁ x) (add_le_add_right hle _))
    let M₀ := A₀ * (ε : ℝ) * Real.exp (-(b₁ - b₀) / (ε : ℝ))
    have hM₀ : 0 < M₀ := mul_pos (mul_pos hA₀ ε.property.1) (Real.exp_pos _)
    have hlower : M₀⁻¹ ∈ lowerBounds (scale '' Ioi 0) := by
      rintro _ ⟨a, ha, rfl⟩
      exact (inv_le_comm₀ (hpos a) hM₀).mp (hmean ε T g hT hTc hT0 a ha).2
    have hne : (scale '' Ioi 0).Nonempty :=
      (show (Ioi (0 : ℝ)).Nonempty from ⟨1, zero_lt_one⟩).image scale
    refine ⟨sInf (scale '' Ioi 0), (inv_pos.mpr hM₀).trans_le (le_csInf hne hlower), ?_⟩
    exact hmono.tendsto_nhdsGT ⟨M₀⁻¹, hlower⟩

open EyringKramer.Localization (normalizedPoisson poissonLogScale)

-- The final ratio argument adapts Localization/RelativeFlatness.lean (Apache-2.0).
/-- On each compact subset of the starting cluster, the mean hitting time divided by its
value at the starting minimum differs from one by an exponentially small error. -/
theorem network_mean_hitting_time_relative_flatness {d : ℕ} (U : MorsePotential d)
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKu : K ⊆ P.u.val.val)
    (hB : IsMinimumBallTarget U (absorbingSet P)) :
    ∃ C > 0, ∃ c > 0, ∃ ε₀ > 0, ∀ (ε : Ioc (0 : ℝ) 1)
      (T : (EuclideanSpace ℝ (Fin d)) → ℝ), IsNetworkMeanHittingTime U hB ε T →
      (ε : ℝ) ≤ ε₀ → ∀ x ∈ K, |T x / T P.m.val - 1| ≤ C * Real.exp (-c / ε) := by
  let S := K ∪ {P.m.val}
  have hS : IsCompact S := hK.union isCompact_singleton
  have hSu : S ⊆ P.u.val.val := union_subset hKu (singleton_subset_iff.mpr P.m_mem)
  obtain ⟨_, b₀, b₁, b₂, _, _, h01, h12, h₂, _, hQ, hSQ, χ, hχ⟩ :=
    exists_starting_cut_and_cutoff U P S hS hSu
  let Q := P.u.val.val ∩ {x | U.U x < b₀}
  obtain ⟨Q', hQ'o, hSQ', hQQ', hQ'⟩ :=
    exists_open_between_and_isCompact_closure hS hQ.1 (subset_union_left.trans hSQ)
  obtain ⟨C, hC, η, hη, huniform⟩ :=
    normalized_poisson_uniform_and_scale_limit U P b₀ b₁ b₂ h01 h12 h₂ hQ χ hχ
      Q' hQ' hQQ' K hK hKu (hQ'o.interior_eq.symm ▸ hSQ')
  obtain ⟨Cr, hCr, hmean⟩ := poisson_log_average_bound U P b₀ b₁ b₂ h01 h12 h₂ hQ χ hχ
  let δ := b₁ - b₀
  let c := δ / 8
  have hδ : 0 < δ := sub_pos.mpr h01
  have hc : 0 < c := div_pos hδ (by norm_num)
  obtain ⟨Cp, hCp, hloss⟩ := inv_rpow_mul_exp_le ((d : ℝ) / 2) (by positivity) c hc
  let D := C * (Cp + Cr)
  have hD : 0 < D := mul_pos hC (add_pos hCp hCr)
  have htwoD : 0 < 2 * D := mul_pos (by norm_num) hD
  refine ⟨4 * D, mul_pos (by norm_num) hD, c, hc, min η (c / (2 * D)),
    lt_min hη (div_pos hc htwoD), ?_⟩
  intro ε T hT hε x hx
  obtain ⟨J, hJ, _⟩ := variational_poisson_existsUnique U (absorbingSet P) hB ε
  let g := jetGradient J.val
  obtain ⟨v, hvJ, hv⟩ :=
    variational_poisson_is_network_time U (absorbingSet P) hB ε (jetValue J.val) g hJ
  have hTv : T = v := (network_mean_hitting_time_existsUnique U (absorbingSet P) hB ε).unique hT hv
  obtain ⟨⟨hvc, hvB, _, _, hv0⟩, _⟩ := (isNetworkMeanHittingTime_iff hB ε v).mp hv
  have hvweak : IsVariationalPoisson U.U (absorbingSet P) ε v g :=
    ⟨⟨⟨hJ.1.1.1.congr_ae hvJ.symm EventuallyEq.rfl,
        hJ.1.1.2.1.ae_eq ((ae_eq_gibbs_iff U.smooth.continuous.measurable ε).mpr hvJ.symm),
        hJ.1.1.2.2⟩, ae_of_all _ hvB⟩, hJ.2⟩
  obtain ⟨hdev, k, hk, hklim⟩ :=
    huniform ε v g hvweak hvc hv0 (hε.trans (min_le_left _ _))
  have hpow : (ε : ℝ) ^ (-(d : ℝ) / 2) * Real.exp (-δ / (4 * (ε : ℝ))) ≤
      Cp * Real.exp (-c / (ε : ℝ)) := by
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
      show -δ / (4 * (ε : ℝ)) = -(δ / 4) / (ε : ℝ) by ring]
    exact (hloss ε).2 (δ / 4) c (by dsimp only [c]; ring)
  have hforce (a : ℝ) (ha : 0 < a) :
      (ε : ℝ) / poissonLogScale Q v a ≤ Cr * Real.exp (-c / (ε : ℝ)) := calc
    _ ≤ (poissonLogScale Q v a)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.exp_pos _).le) ε.property.2
    _ ≤ Cr * (ε : ℝ) * Real.exp (-δ / (ε : ℝ)) := (hmean ε v g hvweak hvc hv0 a ha).2
    _ ≤ Cr * Real.exp (-δ / (ε : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hCr.le ε.property.2) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by dsimp only [c]; linarith only [hδ]) ε.property.1.le)) hCr.le
  have hflat (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ S) :
      |v y / k - 1| ≤ D * Real.exp (-c / (ε : ℝ)) := by
    have ha0 : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun a => |normalizedPoisson Q v a y - 1|) (𝓝[>] 0) (𝓝 |v y / k - 1|) := by
      simpa only [normalizedPoisson, add_zero, Pi.div_apply] using
        (((tendsto_const_nhds.add ha0).div hklim hk.ne').sub tendsto_const_nhds).abs
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with a ha
    calc
      _ ≤ C * (Cp * Real.exp (-c / (ε : ℝ)) + Cr * Real.exp (-c / (ε : ℝ))) :=
        (hdev a ha y hy).trans (mul_le_mul_of_nonneg_left (add_le_add hpow (hforce a ha)) hC.le)
      _ = _ := by dsimp only [D]; ring
  have hsmall : D * Real.exp (-c / (ε : ℝ)) ≤ 1 / 2 := by
    have hnoise : 2 * D ≤ c / (ε : ℝ) := by
      rw [le_div_iff₀ ε.property.1, mul_comm]
      exact (le_div_iff₀ htwoD).mp (hε.trans (min_le_right _ _))
    have hexp : 2 * D ≤ Real.exp (c / (ε : ℝ)) :=
      hnoise.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith only [hexp]
  have hcenter : (1 / 2 : ℝ) ≤ v P.m.val / k := by
    linarith only [(abs_le.mp (hflat P.m.val (Or.inr (mem_singleton _)))).1, hsmall]
  have hcenter_pos : 0 < v P.m.val / k := lt_of_lt_of_le (by norm_num) hcenter
  rw [hTv]
  calc
    |v x / v P.m.val - 1| = |v x / k - v P.m.val / k| / (v P.m.val / k) := by
      rw [← div_div_div_cancel_right₀ hk.ne' (v x) (v P.m.val), div_sub_one hcenter_pos.ne',
        abs_div, abs_of_pos hcenter_pos]
    _ ≤ |v x / k - v P.m.val / k| / (1 / 2) :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hcenter
    _ ≤ (|v x / k - 1| + |v P.m.val / k - 1|) / (1 / 2) := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      rw [abs_sub_comm (v P.m.val / k) 1]
      exact abs_sub_le _ _ _
    _ ≤ (D * Real.exp (-c / (ε : ℝ)) + D * Real.exp (-c / (ε : ℝ))) / (1 / 2) :=
      div_le_div_of_nonneg_right
        (add_le_add (hflat x (Or.inl hx)) (hflat P.m.val (Or.inr (mem_singleton _)))) (by norm_num)
    _ = _ := by ring

end EyringKramer.Multiwell.Analytic
