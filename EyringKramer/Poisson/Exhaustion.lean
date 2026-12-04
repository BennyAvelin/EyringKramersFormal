/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Objects
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz
import EyringKramer.Lib.Sobolev.CompactPatch
import EyringKramer.Lib.Sobolev.WeakDifferential
import EyringKramer.Poisson.Boundary
import EyringKramer.Poisson.Coercivity
import EyringKramer.Poisson.Density
import EyringKramer.Poisson.Elliptic
import EyringKramer.Poisson.Hilbert
import EyringKramer.Poisson.Regularity
import EyringKramer.Poisson.RegularityGeometry
import EyringKramer.Poisson.RegularityGenerator
import EyringKramer.Poisson.Sobolev
import EyringKramer.Poisson.Variational
import EyringKramer.Setting.Assumptions
import EyringKramer.Setting.SmoothDomainBoundary
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Analysis.PDE.Regularity.Interior.Basic
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity.Compact

/-!
# Poisson solutions on the bounded exhaustion

The Dirichlet problem is solved on balls with the absorbing terminal removed. The continuous
zero extensions have a uniform energy bound and a weakly convergent subsequence. Comparison
and interior estimates identify the pointwise limit and give minimality of the continuous weak
solution.
-/

public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace Metric
open scoped Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Poisson

variable {d : ℕ}

local notation "𝓔" => EuclideanSpace ℝ (Fin d)

private theorem isOpen_exhaustionDomain {V : EKPotential d} (Tm : Terminals V) (R : ℝ) :
    IsOpen (exhaustionDomain Tm R) := by
  obtain ⟨_, _, hB⟩ := Tm.exists_domain_B
  exact isOpen_ball.sdiff (hB ▸ isClosed_closure)

private theorem isBounded_exhaustionDomain {V : EKPotential d} (Tm : Terminals V) (R : ℝ) :
    Bornology.IsBounded (exhaustionDomain Tm R) :=
  isBounded_ball.subset (show exhaustionDomain Tm R ⊆ ball 0 R from sdiff_subset)

/-- Compress exterior paths radially, fixing both endpoints inside a smaller concentric ball. -/
private theorem isConnected_ball_sdiff_of_isConnected_compl
    {B : Set 𝓔} (hBc : IsClosed B) (hconn : IsConnected Bᶜ)
    {R : ℝ} (hR : 0 < R) (hB : B ⊆ ball 0 R) : IsConnected (ball 0 R \ B) := by
  have hmap {s : ℝ} (hs : s ∈ Ioo 0 R) (hBs : B ⊆ ball 0 s) :
      TauCeti.radialRetraction s '' Bᶜ ⊆ ball 0 R \ B := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨closedBall_subset_ball hs.2 (TauCeti.radialRetraction_mem_closedBall hs.1.le w), ?_⟩
    by_cases hws : ‖w‖ ≤ s
    · rwa [TauCeti.radialRetraction_of_norm_le hws]
    · intro hwB
      have hlt := mem_ball_zero_iff.mp (hBs hwB)
      rw [TauCeti.norm_radialRetraction hs.1.le, min_eq_right (lt_of_not_ge hws).le] at hlt
      exact (lt_irrefl s) hlt
  obtain ⟨r, hr, hBr⟩ := exists_pos_lt_subset_ball hR hBc hB
  obtain ⟨z, hz⟩ := hconn.nonempty
  apply IsPathConnected.isConnected
  refine isPathConnected_iff.mpr ⟨⟨_, hmap hr hBr (mem_image_of_mem _ hz)⟩, ?_⟩
  intro x hx y hy
  have hxy : ({x} ∪ {y} : Set 𝓔) ⊆ ball 0 R :=
    union_subset (singleton_subset_iff.mpr hx.1) (singleton_subset_iff.mpr hy.1)
  obtain ⟨s, hs, hBs⟩ := exists_pos_lt_subset_ball hR
    (hBc.union (isClosed_singleton.union isClosed_singleton)) (union_subset hB hxy)
  have hpath := hBc.isOpen_compl.isConnected_iff_isPathConnected.mp hconn
  have hproj := (hpath.joinedIn x hx.2 y hy.2).map
    (TauCeti.lipschitzWith_radialRetraction hs.1.le).continuous.continuousOn
  have hpx := TauCeti.radialRetraction_of_norm_le (mem_ball_zero_iff.mp (hBs
    (Or.inr (Or.inl (mem_singleton x))))).le
  have hpy := TauCeti.radialRetraction_of_norm_le (mem_ball_zero_iff.mp (hBs
    (Or.inr (Or.inr (mem_singleton y))))).le
  rw [hpx, hpy] at hproj
  exact hproj.mono (hmap hs (subset_union_left.trans hBs))

private theorem isSmoothBoundedDomain_exhaustionDomain {V : EKPotential d}
    (Tm : Terminals V) (R : ℝ) (hR : 0 < R) (hB : Tm.B ⊆ ball 0 R) :
    IsSmoothBoundedDomain (exhaustionDomain Tm R) := by
  obtain ⟨_, ⟨Db, hDb, hBcl⟩, _, _, _, _, _, hconn⟩ := terminals_assumptions Tm
  have hBc : IsClosed Tm.B := hBcl ▸ isClosed_closure
  refine ⟨isOpen_exhaustionDomain Tm R,
    isConnected_ball_sdiff_of_isConnected_compl hBc hconn hR hB,
    isBounded_exhaustionDomain Tm R, ?_⟩
  intro p hp
  rcases frontier_inter_subset (ball (0 : 𝓔) R) Tm.Bᶜ hp with hpball | hpB
  · have hpfront : p ∈ frontier (ball (0 : 𝓔) R) := hpball.1
    rw [isOpen_ball.frontier_eq] at hpfront
    have hpnotball := hpfront.2
    have hpnotzero : p ∉ ({0} : Set 𝓔) := by
      intro hpzero
      exact hpnotball ((mem_singleton_iff.mp hpzero).symm ▸ mem_ball_self hR)
    let φ : 𝓔 → ℝ := fun x => ‖x‖ ^ 2 - R ^ 2
    refine ⟨Tm.Bᶜ ∩ {0}ᶜ, (hBc.isOpen_compl.inter isOpen_compl_singleton).mem_nhds
      ⟨fun hp' => hpnotball (hB hp'), hpnotzero⟩, φ,
      (contDiff_norm_sq ℝ).sub contDiff_const, ?_, ?_⟩
    · intro x hx hzero
      have hgrad : gradient φ x = (2 : ℝ) • x := by
        simpa only [φ, sub_eq_add_neg, TauCeti.gradient_add_const, neg_zero, add_zero]
          using TauCeti.gradient_norm_sq_sub (0 : 𝓔) x
      exact hx.2 (mem_singleton_iff.mpr ((smul_eq_zero.mp
        (hgrad.symm.trans (TauCeti.gradient_eq_zero_iff.mpr hzero))).resolve_left two_ne_zero))
    · intro x hx
      change (x ∈ ball (0 : 𝓔) R ∧ x ∉ Tm.B) ↔ φ x < 0
      rw [and_iff_left (show x ∉ Tm.B from hx.1), mem_ball_zero_iff]
      exact (sub_neg.trans (sq_lt_sq₀ (norm_nonneg _) hR.le)).symm
  · have hpDb : p ∈ frontier Db := by
      simpa only [hBcl, hDb.frontier_exterior] using hpB.2
    have hpball : p ∈ ball (0 : 𝓔) R :=
      hB (hBc.frontier_subset ((frontier_compl Tm.B) ▸ hpB.2))
    obtain ⟨O, hO, hpO, ψ, hψ, hgrad, hside⟩ := smooth_domain_exterior_chart hDb hpDb
    refine ⟨O ∩ ball 0 R, (hO.inter isOpen_ball).mem_nhds ⟨hpO, hpball⟩,
      ψ, hψ, fun x hx hf => hgrad x hx.1 (TauCeti.gradient_eq_zero_iff.mpr hf), ?_⟩
    intro x hx
    change (x ∈ ball (0 : 𝓔) R ∧ x ∉ Tm.B) ↔ ψ x < 0
    rw [and_iff_right hx.2, hBcl]
    exact hside x hx.1

private theorem existsUnique_exhaustionSolution (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) (R : ℝ) (hR : 0 < R) (hB : Tm.B ⊆ ball 0 R) :
    ∃! u : C(𝓔, ℝ), IsExhaustionSolution Tm ε R u := by
  classical
  let D := exhaustionDomain Tm R
  have hD : IsSmoothBoundedDomain D := isSmoothBoundedDomain_exhaustionDomain Tm R hR hB
  let W : Opens 𝓔 := ⟨D, hD.1⟩
  have hd : 1 ≤ d := (by decide : 1 ≤ 2).trans V.isEKPotential.two_le_dim
  obtain ⟨u, huc, hu, hup, hu0, huL, ⟨w, hw⟩, huniq⟩ :=
    smooth_dirichlet_solvable hd ε ε.property.1 W hD univ isOpen_univ (subset_univ _)
      (gradient V.U) (fun _ => 1) (V.isEKPotential.smooth.gradient_right (by simp)).contDiffOn
      contDiffOn_const
  let U : C(𝓔, ℝ) := ⟨D.indicator u, continuous_indicator hu0 huc⟩
  have heq : EqOn U u D := fun x hx => indicator_of_mem hx u
  have hzero (x : 𝓔) (hx : x ∉ D) : U x = 0 := indicator_of_notMem hx u
  have hfront (x : 𝓔) (hx : x ∈ frontier D) : x ∉ D := by
    rw [← hD.1.interior_eq]
    exact hx.2
  refine ⟨U, ⟨hu.congr heq, ?_, hzero, ?_, ⟨hD.1, w, ?_⟩⟩, ?_⟩
  · intro x hx
    have hnear : (U : 𝓔 → ℝ) =ᶠ[𝓝 x] u := eventuallyEq_of_mem (hD.1.mem_nhds hx) heq
    simpa only [ekGenerator, (InnerProductSpace.laplacian_congr_nhds hnear).eq_of_nhds,
      hnear.gradient_eq]
      using (neg_eq_iff_eq_neg.mp (huL x hx))
  · intro p hp
    obtain ⟨O, hO, hpO, f, hf, hfu⟩ := hup p hp
    refine ⟨O, hO, hpO, f, hf, fun x hx => (hfu hx).trans ?_⟩
    rcases hx.2 with hxD | hxF
    · exact (heq hxD).symm
    · exact (hu0 x hxF).trans (hzero x (hfront x hxF)).symm
  · exact hw.trans ((ae_restrict_iff' hD.1.measurableSet).mpr
      (Eventually.of_forall fun x hx => (heq hx).symm))
  · intro v hv
    have hvEq := huniq v v.continuous.continuousOn (hv.1.of_le (by simp))
      (fun x hx => hv.2.2.1 x (hfront x hx))
      (fun x hx => neg_eq_iff_eq_neg.mpr (hv.2.1 x hx))
    apply ContinuousMap.ext
    intro x
    by_cases hx : x ∈ D
    · exact (hvEq (subset_closure hx)).trans (heq hx).symm
    · rw [hv.2.2.1 x hx, hzero x hx]

private theorem nonneg_on_exhaustionDomain (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) (R : ℝ) (w : 𝓔 → ℝ) (hw : Continuous w)
    (hw2 : ContDiffOn ℝ 2 w (exhaustionDomain Tm R))
    (hwL : ∀ x ∈ exhaustionDomain Tm R, ekGenerator V ε w x ≤ 0)
    (hw0 : ∀ x ∈ frontier (exhaustionDomain Tm R), 0 ≤ w x) :
    ∀ x ∈ exhaustionDomain Tm R, 0 ≤ w x := by
  intro x hx
  have hbounded := isBounded_exhaustionDomain Tm R
  obtain ⟨C, hC⟩ := hbounded.isCompact_closure.exists_bound_of_continuousOn
    (V.isEKPotential.smooth.continuous_gradient (by simp)).continuousOn
  have hd : 1 ≤ d := (by decide : 1 ≤ 2).trans V.isEKPotential.two_le_dim
  exact (classical_minimum_principle hd ε ε.property.1 _ (isOpen_exhaustionDomain Tm R)
    ⟨x, hx⟩ hbounded (gradient V.U)
    (fun _ _ => ⟨univ, univ_mem, C, fun y hy => hC y (subset_closure hy.2)⟩)
    w hw2 hw.continuousOn hwL).2 hw0 x hx

private theorem exhaustionSolution_nonneg (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) {R : ℝ} {u : C(𝓔, ℝ)} (hu : IsExhaustionSolution Tm ε R u) :
    ∀ x, 0 ≤ u x := by
  have hD := isOpen_exhaustionDomain Tm R
  intro x
  by_cases hx : x ∈ exhaustionDomain Tm R
  · refine nonneg_on_exhaustionDomain V Tm ε R u u.continuous (hu.1.of_le (by simp))
      (fun y hy => (hu.2.1 y hy).trans_le (neg_nonpos.mpr zero_le_one))
      (fun y hy => ?_) x hx
    rw [hD.frontier_eq] at hy
    rw [hu.2.2.1 y hy.2]
  · rw [hu.2.2.1 x hx]

private theorem ekGenerator_sub (V : EKPotential d) (ε : Ioc (0 : ℝ) 1)
    {u v : 𝓔 → ℝ} {x : 𝓔} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    ekGenerator V ε (u - v) x = ekGenerator V ε u x - ekGenerator V ε v x := by
  simp only [ekGenerator, hu.laplacian_sub hv,
    TauCeti.gradient_sub (hu.differentiableAt (by decide)) (hv.differentiableAt (by decide)),
    inner_sub_right]
  ring

private theorem exhaustionSolution_le_of_nonneg (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) {R : ℝ} {u v : C(𝓔, ℝ)} (hu : IsExhaustionSolution Tm ε R u)
    (hv2 : ContDiffOn ℝ 2 v (exhaustionDomain Tm R))
    (hvL : ∀ x ∈ exhaustionDomain Tm R, ekGenerator V ε v x = -1)
    (hv0 : ∀ x, 0 ≤ v x) : ∀ x, u x ≤ v x := by
  have hD := isOpen_exhaustionDomain Tm R
  have hu2 : ContDiffOn ℝ 2 u (exhaustionDomain Tm R) := hu.1.of_le (by simp)
  intro x
  by_cases hx : x ∈ exhaustionDomain Tm R
  · apply sub_nonneg.mp
    refine nonneg_on_exhaustionDomain V Tm ε R _ (v.continuous.sub u.continuous)
      (hv2.sub hu2) (fun y hy => ?_) (fun y hy => ?_) x hx
    · have hva := hv2.contDiffAt (hD.mem_nhds hy)
      have hua := hu2.contDiffAt (hD.mem_nhds hy)
      change ekGenerator V ε ((v : 𝓔 → ℝ) - (u : 𝓔 → ℝ)) y ≤ 0
      rw [ekGenerator_sub V ε hva hua, hvL y hy, hu.2.1 y hy, sub_self]
    · rw [hD.frontier_eq] at hy
      change 0 ≤ v y - u y
      rw [hu.2.2.1 y hy.2, sub_zero]
      exact hv0 y
  · rw [hu.2.2.1 x hx]
    exact hv0 x

/-- For every positive radius whose open ball encloses the target, there is a unique
`IsExhaustionSolution`. These solutions are nonnegative, increase with the radius, and
lie below every continuous weak Poisson solution. -/
theorem exhaustion_solutions (V : EKPotential d) (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1) :
    (∀ R : ℝ, 0 < R → Tm.B ⊆ Metric.ball 0 R → ∃! u : C(𝓔, ℝ),
      IsExhaustionSolution Tm ε R u) ∧
    (∀ (R : ℝ) (u : C(𝓔, ℝ)), IsExhaustionSolution Tm ε R u → ∀ x, 0 ≤ u x) ∧
    (∀ (R S : ℝ) (u v : C(𝓔, ℝ)), R ≤ S → IsExhaustionSolution Tm ε R u →
      IsExhaustionSolution Tm ε S v → ∀ x, u x ≤ v x) ∧
    ∀ (R : ℝ) (u T : C(𝓔, ℝ)) (g : 𝓔 → 𝓔), IsExhaustionSolution Tm ε R u →
      IsWeakPoissonSolution Tm ε T g → ∀ x, u x ≤ T x := by
  refine ⟨existsUnique_exhaustionSolution V Tm ε,
    fun _ _ hu => exhaustionSolution_nonneg V Tm ε hu, ?_, ?_⟩
  · intro R S u v hRS hu hv
    have hsub : exhaustionDomain Tm R ⊆ exhaustionDomain Tm S :=
      sdiff_subset_sdiff_left (ball_subset_ball hRS)
    exact exhaustionSolution_le_of_nonneg V Tm ε hu ((hv.1.of_le (by simp)).mono hsub)
      (fun x hx => hv.2.1 x (hsub hx)) (exhaustionSolution_nonneg V Tm ε hv)
  · intro R u T g hu hT
    obtain ⟨S, hST, _, hS⟩ := weak_poisson_classical_representative V Tm ε T g hT
    obtain ⟨_, _, hS2, hSL, hS0⟩ := (isNonnegPoissonSolution_iff Tm ε S).mp hS
    have hEq : (S : 𝓔 → ℝ) = T :=
      (S.continuous.ae_eq_iff_eq volume T.continuous).mp hST
    have hsub : exhaustionDomain Tm R ⊆ Tm.Bᶜ := fun _ hx => hx.2
    intro x
    rw [← congrFun hEq x]
    exact exhaustionSolution_le_of_nonneg V Tm ε hu (hS2.mono hsub)
      (fun y hy => hSL y (hsub hy)) hS0 x

private theorem exhaustionSolution_memVB (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) {R : ℝ} (hR : 0 < R) (hB : Tm.B ⊆ ball 0 R)
    {u : C(𝓔, ℝ)} (hu : IsExhaustionSolution Tm ε R u) :
    MemVB Tm ε u ((exhaustionDomain Tm R).indicator (gradient u)) := by
  classical
  let D := exhaustionDomain Tm R
  let g := D.indicator (gradient u)
  obtain ⟨hO, w, hw⟩ := hu.2.2.2.2
  have hg := TauCeti.W1p.gradient_ae_eq_of_contDiffOn
    (w : TauCeti.W1p volume ⟨D, hO⟩ 2) (hu.1.of_le (by simp)) hw
  obtain ⟨v, hv, hvg⟩ := zero_extension_sobolev ⟨D, hO⟩
    (isSmoothBoundedDomain_exhaustionDomain Tm R hR hB) w
  have hDu : D.indicator (u : 𝓔 → ℝ) = u :=
    indicator_eq_self.mpr (Function.support_subset_iff'.mpr hu.2.2.1)
  have hvu : TauCeti.W1p.value v =ᵐ[volume] u := by
    rw [← hDu]
    exact hv.trans ((ae_eq_restrict_iff_indicator_ae_eq hO.measurableSet).mp hw)
  have hvg' : TauCeti.W1p.gradient v =ᵐ[volume] g :=
    hvg.trans ((ae_eq_restrict_iff_indicator_ae_eq hO.measurableSet).mp hg)
  have hweak : TauCeti.HasWeakFDerivOn volume ⊤ (u : 𝓔 → ℝ)
      (fun x => innerSL ℝ (g x)) :=
    ((TauCeti.W1p.hasWeakFDerivOn v).congr_ae (by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hvu)).congr_ae_deriv (by
      filter_upwards [ae_restrict_of_ae hvg'] with x hx
      exact congrArg (innerSL ℝ) hx)
  have hvLp := (TauCeti.W1p.memLp_value v).ae_eq hvu
  have hgLp := (TauCeti.W1p.memLp_gradient v).ae_eq hvg'
  let O : Set 𝓔 := ball 0 (R + 1)
  let K : Set 𝓔 := closedBall 0 R
  have hKu : ∀ x ∉ K, u x = 0 := by
    intro x hx
    exact hu.2.2.1 x (fun hxD => hx (ball_subset_closedBall hxD.1))
  have hKg : ∀ x ∉ K, g x = 0 := by
    intro x hx
    exact indicator_of_notMem (show x ∉ D from
      fun hxD => hx (ball_subset_closedBall hxD.1)) _
  have hKO : K ⊆ O := closedBall_subset_ball (lt_add_one R)
  have hOu : O.indicator (u : 𝓔 → ℝ) = u :=
    indicator_eq_self.mpr (Function.support_subset_iff'.mpr
      fun x hx => hKu x (fun hxK => hx (hKO hxK)))
  have hOg : O.indicator g = g :=
    indicator_eq_self.mpr (Function.support_subset_iff'.mpr
      fun x hx => hKg x (fun hxK => hx (hKO hxK)))
  have hf : MemH1On u (fun x => innerSL ℝ (g x)) O :=
    ⟨(hasWeakDifferentialOn_iff_hasWeakFDerivOn isOpen_ball).mpr
      (hweak.mono (show (⟨O, isOpen_ball⟩ : Opens 𝓔) ≤ ⊤ from le_top)),
      hvLp.restrict O, (hgLp.continuousLinearMap_comp (innerSL ℝ)).restrict O⟩
  have hpatch := weighted_h1_glue_compact_patch O K isOpen_ball isBounded_ball
    (isCompact_closedBall _ _) hKO 0 u 0 g isWeakGradient_zero
    (fun _ _ => MemLp.zero) (fun _ _ => MemLp.zero) (HasCompactSupport.zero)
    hf (fun x hx => hKu x hx.2) (gibbsDensity V ε)
    ((V.isEKPotential.smooth.neg.div_const (ε : ℝ)).exp) (gibbsDensity_pos V ε)
  have hmem : MemWeightedH1 V ε u g := by
    simpa only [zero_add, sub_zero, hOu, hOg, MemWeightedH1, gibbs_eq_withDensity] using
      And.intro hpatch.1 (And.intro hpatch.2.1 hpatch.2.2.1)
  exact ⟨hmem, Eventually.of_forall fun x hx =>
    hu.2.2.1 x (fun hxD => hxD.2 (interior_subset hx))⟩

private theorem exhaustionSolution_setIntegral_test (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) {R : ℝ} (hR : 0 < R) (hB : Tm.B ⊆ ball 0 R) {u : C(𝓔, ℝ)}
    (hu : IsExhaustionSolution Tm ε R u) {hO : IsOpen (exhaustionDomain Tm R)}
    (φ : TestFunction ⟨exhaustionDomain Tm R, hO⟩ ℝ ⊤) :
    (∫ x in exhaustionDomain Tm R,
      ((ε : ℝ) * gibbsDensity V ε x) * ⟪gradient u x, gradient (φ : 𝓔 → ℝ) x⟫) =
      ∫ x in exhaustionDomain Tm R, gibbsDensity V ε x * φ x := by
  classical
  let W : Opens 𝓔 := ⟨exhaustionDomain Tm R, hO⟩
  let ρ := gibbsDensity V ε
  let a := fun x => (ε : ℝ) * ρ x
  let A := fun x => a x • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hcompact : IsCompact (closure (W : Set 𝓔)) :=
    (isBounded_exhaustionDomain Tm R).isCompact_closure
  have hρ : ContDiff ℝ (⊤ : ℕ∞) ρ :=
    (V.isEKPotential.smooth.neg.div_const (ε : ℝ)).exp
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := contDiff_const.mul hρ
  have hf : MemLp ρ 2 (volume.restrict (W : Set 𝓔)) :=
    hρ.continuous.continuousOn.memLp_restrict_of_subset_isCompact hcompact
      hO.measurableSet subset_closure 2
  obtain ⟨_, w, hw⟩ := hu.2.2.2.2
  have hg := TauCeti.W1p.gradient_ae_eq_of_contDiffOn
    (w : TauCeti.W1p volume W 2) (hu.1.of_le (by simp)) hw
  have hgrad : ContDiffOn ℝ (⊤ : ℕ∞) (gradient u) W :=
    (InnerProductSpace.toDual ℝ 𝓔).symm.contDiff.comp_contDiffOn
      (hu.1.fderiv_of_isOpen hO (by simp))
  have hdiv (x : 𝓔) (hx : x ∈ W) :
      TauCeti.PDE.divMatrixGradient A u x = -ρ x := by
    have hfd : DifferentiableAt ℝ (fderiv ℝ (u : 𝓔 → ℝ)) x :=
      ((hu.1.fderiv_of_isOpen hO
        (by simp : (1 : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞))).differentiableOn
          one_ne_zero).differentiableAt (hO.mem_nhds hx)
    rw [show A = (fun y => ((ε : ℝ) * gibbsDensity V ε y) •
      (1 : Matrix (Fin d) (Fin d) ℝ)) from rfl,
      gibbs_divMatrixGradient_eq_gibbsDensity_mul_ekGenerator V ε hfd, hu.2.1 x hx, mul_neg_one]
  let X : 𝓔 → 𝓔 := fun x => a x • gradient u x
  have hX : ContDiffOn ℝ (⊤ : ℕ∞) X W := ha.contDiffOn.smul hgrad
  let F := TauCeti.smulTestField hX φ
  have hD := isSmoothBoundedDomain_exhaustionDomain Tm R hR hB
  have hC1 : HasC1Boundary (W : Set 𝓔) := hasC1Boundary_of_isSmoothBoundedDomain hD
  obtain ⟨ν, hν⟩ := hC1.exists_outwardNormal
  have hGG := gauss_green (W : Set 𝓔) hC1 ν hν F (F.contDiff.of_le (by simp)).contDiffOn
  have hzero : (∫ x in W, ∑ i : Fin d,
      (fderiv ℝ (F : 𝓔 → 𝓔) x (EuclideanSpace.single i 1)) i) = 0 := by
    rw [hGG]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hxW : x ∉ (W : Set 𝓔) := by
      rw [W.isOpen.frontier_eq] at hx
      exact hx.2
    simp only [F.zero_on_compl hxW, Pi.zero_apply, inner_zero_left]
  have hdivX (x : 𝓔) (hx : x ∈ W) :
      LinearMap.trace ℝ 𝓔 (fderiv ℝ X x).toLinearMap = -ρ x := by
    have hXd := (hX.contDiffAt (hO.mem_nhds hx)).differentiableAt (by simp)
    rw [TauCeti.trace_fderiv_eq_sum_fderiv_apply_single hXd]
    have he := hdiv x hx
    rw [TauCeti.PDE.divMatrixGradient_def] at he
    convert he using 1
    apply Finset.sum_congr rfl
    intro i _
    have hi : (fun y => TauCeti.PDE.matrixBilinearForm (A y)
        (EuclideanSpace.basisFun (Fin d) ℝ i) (gradient u y)) = fun y => X y i := by
      funext y
      simp only [A, TauCeti.PDE.matrixBilinearForm_smul_one_apply,
        EuclideanSpace.basisFun_apply, PiLp.ofLp_single, single_dotProduct, one_mul,
        X, PiLp.smul_apply, smul_eq_mul]
    rw [hi, EuclideanSpace.basisFun_apply]
    exact ((EuclideanSpace.proj i).differentiableAt.comp x hXd).lineDeriv_eq_fderiv.symm
  have hdivF (x : 𝓔) (hx : x ∈ W) :
      (∑ i : Fin d, (fderiv ℝ (F : 𝓔 → 𝓔) x (EuclideanSpace.single i 1)) i) =
        a x * ⟪gradient u x, gradient (φ : 𝓔 → ℝ) x⟫ - ρ x * φ x := by
    have hsum : (∑ i : Fin d,
        (fderiv ℝ (F : 𝓔 → 𝓔) x (EuclideanSpace.single i 1)) i) =
          TestFunction.divergenceCLM F x := by
      rw [TestFunction.divergenceCLM_apply,
        LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
      simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
        conj_trivial, one_mul]
      rfl
    rw [hsum, TauCeti.divergenceCLM_smulTestField hX φ hx, hdivX x hx]
    simp only [X, real_inner_smul_right, real_inner_comm (gradient (φ : 𝓔 → ℝ) x)]
    ring
  have hleft : IntegrableOn
      (fun x => a x * ⟪gradient u x, gradient (φ : 𝓔 → ℝ) x⟫) W := by
    have hmem := (Lp.memLp (TauCeti.W1p.gradient (w : TauCeti.W1p volume W 2))).ae_eq hg
    have hφmem : MemLp (gradient (φ : 𝓔 → ℝ)) 2 volume :=
      (φ.contDiff.continuous_gradient (by simp)).memLp_of_hasCompactSupport
        (φ.hasCompactSupport.gradient (𝕜 := ℝ))
    exact ((integral_and_form_cauchy_schwarz.{0, 0, 0}.1 (volume.restrict (W : Set 𝓔))
      (gradient u) (gradient (φ : 𝓔 → ℝ)) hmem (hφmem.restrict _)).1).mul_of_top_right
        (ha.continuous.continuousOn.memLp_top_restrict_of_subset_isCompact hcompact
          hO.measurableSet subset_closure)
  have hright : IntegrableOn (fun x => ρ x * φ x) W := by
    have hφmem : MemLp (φ : 𝓔 → ℝ) 2 volume :=
      φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    exact hf.integrable_mul (hφmem.restrict _)
  change (∫ x in W, a x * ⟪gradient u x, gradient (φ : 𝓔 → ℝ) x⟫) =
    ∫ x in W, ρ x * φ x
  apply sub_eq_zero.mp
  rw [← integral_sub hleft hright]
  calc
    _ = ∫ x in W, ∑ i : Fin d,
        (fderiv ℝ (F : 𝓔 → 𝓔) x (EuclideanSpace.single i 1)) i :=
      (setIntegral_congr_fun hO.measurableSet hdivF).symm
    _ = 0 := hzero

private theorem exhaustionSolution_energy_eq_integral (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) {R : ℝ} (hR : 0 < R) (hB : Tm.B ⊆ ball 0 R) {u : C(𝓔, ℝ)}
    (hu : IsExhaustionSolution Tm ε R u) :
    energyForm V ε ((exhaustionDomain Tm R).indicator (gradient u))
      ((exhaustionDomain Tm R).indicator (gradient u)) = ∫ x, u x ∂gibbs V ε := by
  classical
  obtain ⟨hO, w, hw⟩ := hu.2.2.2.2
  let W : Opens 𝓔 := ⟨exhaustionDomain Tm R, hO⟩
  let ρ := gibbsDensity V ε
  let a := fun x => (ε : ℝ) * ρ x
  let A := fun x => a x • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hcompact : IsCompact (closure (W : Set 𝓔)) :=
    (isBounded_exhaustionDomain Tm R).isCompact_closure
  have hρ : ContDiff ℝ (⊤ : ℕ∞) ρ :=
    (V.isEKPotential.smooth.neg.div_const (ε : ℝ)).exp
  have ha : ContDiff ℝ (⊤ : ℕ∞) a := contDiff_const.mul hρ
  have hA : Continuous A := ha.continuous.smul continuous_const
  have hcoeff := TauCeti.PDE.memLp_energyIntegrand_of_continuousOn (mu := volume)
    (Omega := W) (b := 0) (c := 0) hcompact hA.continuousOn
      continuousOn_const continuousOn_const
  have hf : MemLp ρ 2 (volume.restrict (W : Set 𝓔)) :=
    hρ.continuous.continuousOn.memLp_restrict_of_subset_isCompact hcompact
      hO.measurableSet subset_closure 2
  have hg := TauCeti.W1p.gradient_ae_eq_of_contDiffOn
    (w : TauCeti.W1p volume W 2) (hu.1.of_le (by simp)) hw
  have htest (φ : TestFunction W ℝ ⊤) :
      TauCeti.PDE.energyFormH1 A 0 0 (w : TauCeti.W1p volume W 2)
        (TauCeti.W1p.ofTestFunctionₗ volume W 2 φ) = ∫ x in W, (hf.toLp ρ) x * φ x := by
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
    calc
      _ = ∫ x in W, a x * ⟪gradient u x, gradient (φ : 𝓔 → ℝ) x⟫ := by
        apply integral_congr_ae
        filter_upwards [hg, TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ]
          with x hx hφx
        rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hφx, hx,
          TauCeti.PDE.matrixBilinearForm_smul_one_apply]
        rfl
      _ = _ := exhaustionSolution_setIntegral_test V Tm ε hR hB hu φ
      _ = _ := integral_congr_ae (hf.coeFn_toLp.mono fun x hx => congrArg (· * φ x) hx.symm)
  have hself := ((TauCeti.PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
    hcoeff (hf.toLp ρ) (w : TauCeti.W1p volume W 2)).mpr htest) w
  have hidentity :
      (∫ x in W, a x * ⟪gradient u x, gradient u x⟫) = ∫ x in W, ρ x * u x := by
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral] at hself
    calc
      _ = ∫ x in W, TauCeti.PDE.matrixBilinearForm (A x)
          (TauCeti.W1p.gradient (w : TauCeti.W1p volume W 2) x)
          (TauCeti.W1p.gradient (w : TauCeti.W1p volume W 2) x) := by
        apply integral_congr_ae
        filter_upwards [hg] with x hx
        rw [hx, TauCeti.PDE.matrixBilinearForm_smul_one_apply]
        rfl
      _ = _ := hself
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp, hw] with x hfx hwx
        rw [hfx, hwx]
  simp only [energyForm, gibbs_eq_withDensity, smul_eq_mul,
    TauCeti.MeasureTheory.integral_withDensity_ofReal
      (continuous_gibbsDensity V ε).aemeasurable
      (Eventually.of_forall fun x => (gibbsDensity_pos V ε x).le)]
  calc
    _ = (ε : ℝ) * ∫ x in W, ρ x * ⟪gradient u x, gradient u x⟫ := by
      congr 1
      rw [← integral_indicator (show MeasurableSet (W : Set 𝓔) from hO.measurableSet)]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ (W : Set 𝓔)
      · change x ∈ exhaustionDomain Tm R at hx
        simp only [W, Opens.coe_mk, indicator_of_mem hx, ρ]
      · change x ∉ exhaustionDomain Tm R at hx
        simp only [W, Opens.coe_mk, indicator_of_notMem hx, inner_zero_left, mul_zero]
    _ = ∫ x in W, a x * ⟪gradient u x, gradient u x⟫ := by
      rw [← integral_const_mul]
      simp only [a, mul_assoc]
    _ = ∫ x in W, ρ x * u x := hidentity
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => by rw [hu.2.2.1 x hx, mul_zero])

/-- At fixed noise, there is a positive target-only coercivity constant `M`. The zero extensions
of the exhaustion solutions belong to the target Dirichlet space with gradient extended by
zero and have energy at most `μ_ε(ℝᵈ) M` for every positive radius enclosing the target,
where `μ_ε` is the Gibbs measure. -/
theorem exhaustion_energy_bound (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) :
    ∃ M : ℝ, 0 < M ∧ (∀ (u : 𝓔 → ℝ) (g : 𝓔 → 𝓔),
      MemVB Tm ε u g → (∫ x, (u x) ^ 2 ∂gibbs V ε) ≤ M * energyForm V ε g g) ∧
      ∀ (R : ℝ), 0 < R → Tm.B ⊆ Metric.ball 0 R → ∀ u : C(𝓔, ℝ),
        IsExhaustionSolution Tm ε R u →
          MemVB Tm ε u ((exhaustionDomain Tm R).indicator (gradient u)) ∧
          energyForm V ε ((exhaustionDomain Tm R).indicator (gradient u))
            ((exhaustionDomain Tm R).indicator (gradient u)) ≤
              (gibbs V ε Set.univ).toReal * M := by
  obtain ⟨M, hM, hcoerc⟩ := target_coercivity V Tm ε
  refine ⟨M, hM, hcoerc, ?_⟩
  intro R hR hB u hu
  have hmem := exhaustionSolution_memVB V Tm ε hR hB hu
  refine ⟨hmem, ?_⟩
  let g := (exhaustionDomain Tm R).indicator (gradient u)
  let E := energyForm V ε g g
  have henergy : E = ∫ x, u x ∂gibbs V ε :=
    exhaustionSolution_energy_eq_integral V Tm ε hR hB hu
  have hE : 0 ≤ E :=
    mul_nonneg (noise_pos ε).le (integral_nonneg fun x => real_inner_self_nonneg)
  let instFiniteGibbsForEnergy : IsFiniteMeasure (gibbs V ε) := ⟨gibbs_mass_finite V ε⟩
  have hcs₀ := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 (gibbs V ε)
    (fun _ => (1 : ℝ)) (u : 𝓔 → ℝ) (memLp_const 1) hmem.1.2.1).2
  have hsq : 0 ≤ ∫ x, (u x) ^ 2 ∂gibbs V ε :=
    integral_nonneg fun x => sq_nonneg (u x)
  have habs : |∫ x, u x ∂gibbs V ε| ≤
      Real.sqrt ((gibbs V ε Set.univ).toReal) *
        Real.sqrt (∫ x, (u x) ^ 2 ∂gibbs V ε) := calc
    _ ≤ ∫ x, |u x| ∂gibbs V ε := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (u : 𝓔 → ℝ)
    _ ≤ _ := by
      simpa only [RCLike.inner_apply, conj_trivial, mul_one, norm_one, one_pow,
        integral_const, smul_eq_mul, measureReal_def, Real.norm_eq_abs, sq_abs] using hcs₀
  have hcs : E ^ 2 ≤ (gibbs V ε Set.univ).toReal * (∫ x, (u x) ^ 2 ∂gibbs V ε) := by
    rw [henergy]
    calc
      _ = |∫ x, u x ∂gibbs V ε| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt ((gibbs V ε Set.univ).toReal) *
            Real.sqrt (∫ x, (u x) ^ 2 ∂gibbs V ε)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt hsq]
  have hbound := mul_le_mul_of_nonneg_left (hcoerc u g hmem)
    (ENNReal.toReal_nonneg : 0 ≤ (gibbs V ε Set.univ).toReal)
  change E ≤ (gibbs V ε Set.univ).toReal * M
  rcases hE.eq_or_lt with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg ENNReal.toReal_nonneg hM.le
  · apply le_of_mul_le_mul_right _ hpos
    calc
      E * E = E ^ 2 := (pow_two E).symm
      _ ≤ (gibbs V ε Set.univ).toReal * (∫ x, (u x) ^ 2 ∂gibbs V ε) := hcs
      _ ≤ (gibbs V ε Set.univ).toReal * (M * E) := hbound
      _ = ((gibbs V ε Set.univ).toReal * M) * E := (mul_assoc _ _ _).symm

private theorem exhaustionSolution_energy_test (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) {R : ℝ} (hR : 0 < R) (hB : Tm.B ⊆ ball 0 R) {u : C(𝓔, ℝ)}
    (hu : IsExhaustionSolution Tm ε R u) {φ : 𝓔 → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ exhaustionDomain Tm R) :
    energyForm V ε ((exhaustionDomain Tm R).indicator (gradient u)) (gradient φ) =
      ∫ x, φ x ∂gibbs V ε := by
  let D := exhaustionDomain Tm R
  let ψ : TestFunction ⟨D, isOpen_exhaustionDomain Tm R⟩ ℝ ⊤ := ⟨φ, hφ, hc, hs⟩
  have he := exhaustionSolution_setIntegral_test V Tm ε hR hB hu ψ
  change (∫ x in D, ((ε : ℝ) * gibbsDensity V ε x) *
    ⟪gradient u x, gradient φ x⟫) = ∫ x in D, gibbsDensity V ε x * φ x at he
  simp only [energyForm, gibbs_eq_withDensity,
    TauCeti.MeasureTheory.integral_withDensity_ofReal
      (continuous_gibbsDensity V ε).aemeasurable
      (Eventually.of_forall fun x => (gibbsDensity_pos V ε x).le), smul_eq_mul]
  rw [← integral_const_mul]
  calc
    _ = ∫ x in D, ((ε : ℝ) * gibbsDensity V ε x) * ⟪gradient u x, gradient φ x⟫ := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
        (f := fun x => (ε : ℝ) * (gibbsDensity V ε x *
          ⟪D.indicator (gradient u) x, gradient φ x⟫))
        (fun x hx => by rw [indicator_of_notMem hx, inner_zero_left, mul_zero, mul_zero])]
      exact setIntegral_congr_fun (isOpen_exhaustionDomain Tm R).measurableSet
        (fun x hx => by rw [indicator_of_mem hx, mul_assoc])
    _ = ∫ x in D, gibbsDensity V ε x * φ x := he
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)))

/-- Along a sequence of radii tending to infinity, the jets representing the zero extensions of
the exhaustion solutions have a subsequence converging weakly in the target Dirichlet space.
The limit is a weak Poisson solution and agrees Lebesgue-almost everywhere in value and
gradient with every weak Poisson solution. -/
theorem exhaustion_weak_limit (V : EKPotential d) (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1) :
    ∃ R : ℕ → ℝ, StrictMono R ∧ Tendsto R atTop atTop ∧ ∃ u : ℕ → C(𝓔, ℝ),
      (∀ n, IsExhaustionSolution Tm ε (R n) (u n)) ∧ ∃ J : ℕ → spaceVB Tm ε,
        (∀ n, jetValue (J n : H1Jet V ε) =ᵐ[volume] u n ∧
          jetGradient (J n : H1Jet V ε) =ᵐ[volume]
            (exhaustionDomain Tm (R n)).indicator (gradient (u n))) ∧
        ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ W : spaceVB Tm ε,
          (∀ L : spaceVB Tm ε →L[ℝ] ℝ,
            Tendsto (fun n => L (J (s n))) atTop (𝓝 (L W))) ∧
          IsWeakPoissonSolution Tm ε (jetValue (W : H1Jet V ε)) (jetGradient (W : H1Jet V ε)) ∧
          ∀ (T : 𝓔 → ℝ) (g : 𝓔 → 𝓔), IsWeakPoissonSolution Tm ε T g →
            jetValue (W : H1Jet V ε) =ᵐ[volume] T ∧
              jetGradient (W : H1Jet V ε) =ᵐ[volume] g := by
  classical
  obtain ⟨D, hD, hB⟩ := Tm.exists_domain_B
  obtain ⟨r, hr⟩ := hD.2.2.1.isCompact_closure.isBounded.subset_ball (0 : 𝓔)
  let R (n : ℕ) : ℝ := (n : ℝ) + max r 1
  have hRmono : StrictMono R := by
    intro m n h
    exact (add_lt_add_iff_right (max r 1)).mpr (Nat.cast_lt.mpr h)
  have hRlim : Tendsto R atTop atTop :=
    tendsto_atTop_add_const_right atTop (max r 1) tendsto_natCast_atTop_atTop
  have hRge (n : ℕ) : max r 1 ≤ R n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hRpos (n : ℕ) : 0 < R n := zero_lt_one.trans_le ((le_max_right r 1).trans (hRge n))
  have hRB (n : ℕ) : Tm.B ⊆ ball 0 (R n) :=
    (hB ▸ hr).trans (ball_subset_ball ((le_max_left r 1).trans (hRge n)))
  choose u hu using fun n => ((exhaustion_solutions V Tm ε).1 (R n) (hRpos n) (hRB n)).exists
  obtain ⟨M, hM, hcoerc, henergy⟩ := exhaustion_energy_bound V Tm ε
  have hbound n := henergy (R n) (hRpos n) (hRB n) (u n) (hu n)
  let J (n : ℕ) : spaceVB Tm ε := by
    have hm := (hbound n).1
    refine ⟨toH1Jet hm.1, toH1Jet_mem hm.1, ?_⟩
    filter_upwards [jetValue_toH1Jet hm.1, hm.2] with x hx hzero hxB
    exact hx.trans (hzero hxB)
  have hJ (n : ℕ) : jetValue (J n : H1Jet V ε) =ᵐ[volume] u n ∧
      jetGradient (J n : H1Jet V ε) =ᵐ[volume]
        (exhaustionDomain Tm (R n)).indicator (gradient (u n)) :=
    ⟨jetValue_toH1Jet (hbound n).1.1, jetGradient_toH1Jet (hbound n).1.1⟩
  let μ := gibbs V ε
  let instFiniteGibbsForWeakLimit : IsFiniteMeasure μ := ⟨gibbs_mass_finite V ε⟩
  let C := (μ Set.univ).toReal * M
  have hclosed := weighted_weak_gradient_closed (gibbsDensity V ε)
    (continuous_gibbsDensity V ε) (gibbsDensity_pos V ε)
  have instCompleteTargetDirichletForLimit : CompleteSpace (spaceVB Tm ε) :=
    (hclosed.2 V Tm ε).2.2.1
  have hbounded : Bornology.IsBounded (range J) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt ((M + (ε : ℝ)⁻¹) * C), ?_⟩
    rintro _ ⟨n, rfl⟩
    let j := (J n : H1Jet V ε)
    let g := jetGradient j
    have he : energyForm V ε g g ≤ C := by
      let gₙ := (exhaustionDomain Tm (R n)).indicator (gradient (u n))
      calc
        energyForm V ε g g = energyForm V ε gₙ gₙ := by
          unfold energyForm
          refine congrArg ((ε : ℝ) * ·) (integral_congr_ae ?_)
          exact ((ae_gibbs_iff V ε).2 (hJ n).2).mono
            fun x hx => congrArg (fun y : 𝓔 => ⟪y, y⟫) hx
        _ ≤ C := (hbound n).2
    have hn : ‖J n‖ ^ 2 = (∫ x, jetValue j x ^ 2 ∂μ) + ∫ x, ‖g x‖ ^ 2 ∂μ :=
      hclosed.1.2.2.1 j
    have hg : (∫ x, ‖g x‖ ^ 2 ∂μ) = (ε : ℝ)⁻¹ * energyForm V ε g g := by
      change (∫ x, ‖g x‖ ^ 2 ∂gibbs V ε) = _
      simp only [energyForm, real_inner_self_eq_norm_sq, ← mul_assoc,
        inv_mul_cancel₀ (noise_pos ε).ne', one_mul]
    apply Real.le_sqrt_of_sq_le
    rw [hn, hg, add_mul]
    exact add_le_add ((hcoerc _ _ (memVB_jet (J n).property)).trans
      (mul_le_mul_of_nonneg_left he hM.le))
      (mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (noise_pos ε).le))
  obtain ⟨s, hs, W, hweak⟩ := hilbert_weak_subsequence J hbounded
  refine ⟨R, hRmono, hRlim, u, hu, J, hJ, s, hs, W, hweak, ?_⟩
  let gW := jetGradient (W : H1Jet V ε)
  have htest (φ : 𝓔 → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
      (hsupp : tsupport φ ⊆ Tm.Bᶜ) : energyForm V ε gW (gradient φ) = ∫ x, φ x ∂μ := by
    let ν := μ.restrict ((⊤ : Opens 𝓔) : Set 𝓔)
    have hφg : MemLp (gradient φ) 2 ν := by
      rw [show ν = μ from gibbs_restrict_top V ε]
      exact (hφ.continuous_gradient (by simp)).memLp_of_hasCompactSupport
        (hc.gradient (𝕜 := ℝ))
    let P : spaceVB Tm ε →L[ℝ] Lp 𝓔 2 ν :=
      TauCeti.Sobolev1JetLp.gradientL.comp (spaceVB Tm ε).subtypeL
    let L : spaceVB Tm ε →L[ℝ] ℝ := (ε : ℝ) • (innerSL ℝ (hφg.toLp _)).comp P
    have hL (K : spaceVB Tm ε) : L K =
        energyForm V ε (jetGradient (K : H1Jet V ε)) (gradient φ) := by
      simp only [L, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        L2.inner_def, energyForm, smul_eq_mul, ← integral_gibbs_restrict_top V ε]
      congr 1
      have hP : P K = TauCeti.Sobolev1JetLp.gradient (K : H1Jet V ε) := by
        simp only [P, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
          TauCeti.Sobolev1JetLp.gradientL_apply]
      apply integral_congr_ae
      filter_upwards [hφg.coeFn_toLp] with x hx
      rw [hx, hP]
      exact real_inner_comm _ _
    obtain ⟨a, ha⟩ := hc.isBounded.subset_ball (0 : 𝓔)
    have hlarge := (hRlim.comp hs.tendsto_atTop).eventually_ge_atTop a
    have hevent : (fun n => L (J (s n))) =ᶠ[atTop] fun _ => ∫ x, φ x ∂μ := by
      filter_upwards [hlarge] with n hn
      have hdom : tsupport φ ⊆ exhaustionDomain Tm (R (s n)) := fun x hx =>
        ⟨ball_subset_ball hn (ha hx), hsupp hx⟩
      rw [hL]
      calc
        _ = energyForm V ε ((exhaustionDomain Tm (R (s n))).indicator (gradient (u (s n))))
            (gradient φ) := by
          unfold energyForm
          congr 1
          exact integral_congr_ae (((ae_gibbs_iff V ε).2 (hJ (s n)).2).mono
            fun x hx => congrArg (fun y : 𝓔 => ⟪y, gradient φ x⟫) hx)
        _ = _ := exhaustionSolution_energy_test V Tm ε (hRpos (s n)) (hRB (s n))
          (hu (s n)) hφ hc hdom
    rw [← hL W]
    exact tendsto_nhds_unique (hweak L) (tendsto_const_nhds.congr' hevent.symm)
  have hsol : IsWeakPoissonSolution Tm ε (jetValue (W : H1Jet V ε)) gW := by
    refine ⟨memVB_jet W.property, ?_⟩
    intro v w hv
    obtain ⟨φ, hφ, hlim⟩ :=
      zero_trace_smooth_density V Tm ε Tm.B (Or.inr rfl) v w hv.1 hv.2
    have hvlim : Tendsto (fun n => eLpNorm (v - φ n) 2 μ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => zero_le) fun n => ?_
      rw [eLpNorm_sub_comm]
      exact le_self_add
    have hwlim : Tendsto (fun n => eLpNorm (w - gradient (φ n)) 2 μ) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun _ => zero_le) fun n => ?_
      rw [eLpNorm_sub_comm]
      exact le_add_self
    have hgrad n : MemLp (gradient (φ n)) 2 μ :=
      ((hφ n).1.continuous_gradient (by simp)).memLp_of_hasCompactSupport
        ((hφ n).2.1.gradient (𝕜 := ℝ))
    have hvalue n : MemLp (φ n) 2 μ :=
      (hφ n).1.continuous.memLp_of_hasCompactSupport (hφ n).2.1
    have hload : Tendsto (fun n => ∫ x, φ n x ∂μ) atTop (𝓝 (∫ x, v x ∂μ)) := by
      simpa only [RCLike.inner_apply, conj_trivial, one_mul] using
        TauCeti.tendsto_integral_inner_of_tendsto_eLpNorm_sub (𝕜 := ℝ) (q := 2)
          hv.1.2.1 hvalue (memLp_const (1 : ℝ)) hvlim
    have hform : Tendsto (fun n => energyForm V ε gW (gradient (φ n))) atTop
        (𝓝 (energyForm V ε gW w)) := by
      have hcomm (a : 𝓔 → 𝓔) :
          (∫ x, ⟪a x, gW x⟫ ∂μ) = ∫ x, ⟪gW x, a x⟫ ∂μ :=
        integral_congr_ae (Eventually.of_forall fun x => real_inner_comm _ _)
      simpa only [energyForm, hcomm] using
        (TauCeti.tendsto_integral_inner_of_tendsto_eLpNorm_sub (𝕜 := ℝ)
          (μ := μ) (g := gW) hv.1.2.2 hgrad
          (memLp_jetGradient (W : H1Jet V ε)) hwlim).const_mul (ε : ℝ)
    exact tendsto_nhds_unique hform
      (hload.congr fun n => (htest (φ n) (hφ n).1 (hφ n).2.1 (hφ n).2.2).symm)
  obtain ⟨T, g, _, hunique⟩ := weak_poisson_exists_unique V Tm ε
  refine ⟨hsol, fun S k hS => ?_⟩
  obtain ⟨hWT, hWg⟩ := hunique _ _ hsol
  obtain ⟨hST, hkg⟩ := hunique S k hS
  exact ⟨hWT.trans hST.symm, hWg.trans hkg.symm⟩

private theorem exists_local_bound_of_ekGenerator_eq_zero (V : EKPotential d)
    (ε : Ioc (0 : ℝ) 1) (W : Opens 𝓔) {x : 𝓔} (hx : x ∈ W) :
    ∃ O : Opens 𝓔, IsCompact (closure (O : Set 𝓔)) ∧ ∃ C : ℝ, 0 < C ∧
      ∀ q : 𝓔 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) q W →
        (∀ y ∈ W, ekGenerator V ε q y = 0) →
        ‖q x‖ ≤ C * Real.sqrt (∫ y in O, q y ^ 2) := by
  let a := fun y => (ε : ℝ) * gibbsDensity V ε y
  let M := fun y => a y • (1 : Matrix (Fin d) (Fin d) ℝ)
  have ha : ContDiff ℝ (⊤ : ℕ∞) a :=
    contDiff_const.mul ((V.isEKPotential.smooth.neg.div_const (ε : ℝ)).exp)
  obtain ⟨O, hxO, hO, _, C, hC, hbound⟩ := scalar_elliptic_interior_regularity W a
    ha.contDiffOn (fun y _ => mul_pos (noise_pos ε) (gibbsDensity_pos V ε y))
    {x} isCompact_singleton (singleton_subset_iff.mpr hx) 0
  refine ⟨O, hO, C, hC, fun q hq hgen => ?_⟩
  have hgrad : ContDiffOn ℝ (⊤ : ℕ∞) (gradient q) W :=
    (InnerProductSpace.toDual ℝ 𝓔).symm.contDiff.comp_contDiffOn
      (hq.fderiv_of_isOpen W.isOpen (by simp))
  have hweak : IsWeakEllipticSolution W a 0 q (gradient q) := by
    refine ⟨⟨TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hq.of_le (by simp)), ?_⟩, ?_⟩
    · intro K hK hKW
      exact ⟨(hq.continuousOn.mono hKW).memLp_restrict_of_subset_isCompact hK
        hK.measurableSet Subset.rfl 2,
        (hgrad.continuousOn.mono hKW).memLp_restrict_of_subset_isCompact hK
          hK.measurableSet Subset.rfl 2⟩
    · intro φ hφ hc hs
      let ψ : TestFunction W ℝ ⊤ := ⟨φ, hφ, hc, hs⟩
      have hflux (i : Fin d) : ContDiffOn ℝ 1
          (fun y => TauCeti.PDE.matrixBilinearForm (M y)
            (EuclideanSpace.basisFun (Fin d) ℝ i) (gradient q y)) W := by
        simpa only [M, TauCeti.PDE.matrixBilinearForm_smul_one_apply,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
          (ha.contDiffOn.mul (hgrad.inner ℝ
            (contDiffOn_const (c := EuclideanSpace.basisFun (Fin d) ℝ i)))).of_le
              (show (1 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by simp)
      have hdiv (y : 𝓔) (hy : y ∈ W) : TauCeti.PDE.divMatrixGradient M q y = 0 := by
        have hfd := ((hq.fderiv_of_isOpen W.isOpen
          (by simp : (1 : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞))).differentiableOn
            one_ne_zero).differentiableAt (W.isOpen.mem_nhds hy)
        change TauCeti.PDE.divMatrixGradient
          (fun z => ((ε : ℝ) * gibbsDensity V ε z) • (1 : Matrix (Fin d) (Fin d) ℝ)) q y = 0
        rw [gibbs_divMatrixGradient_eq_gibbsDensity_mul_ekGenerator V ε hfd, hgen y hy, mul_zero]
      have hright : (∫ y, φ y * TauCeti.PDE.divMatrixGradient M q y) = 0 := by
        rw [← integral_zero (α := 𝓔) (μ := volume) (G := ℝ)]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        change φ y * TauCeti.PDE.divMatrixGradient M q y = 0
        by_cases hy : y ∈ W
        · rw [hdiv y hy, mul_zero]
        · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h)), zero_mul]
      have he := TauCeti.PDE.integral_matrixBilinearForm_gradient_eq_neg_integral_divMatrixGradient
        (mu := volume) hflux ψ
      change (∫ y, TauCeti.PDE.matrixBilinearForm (M y) (gradient φ y) (gradient q y)) =
        -(∫ y, φ y * TauCeti.PDE.divMatrixGradient M q y) at he
      simp only [Pi.zero_apply, zero_mul, integral_zero]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        rw [TauCeti.gradient_of_notMem_tsupport (fun h => hy (hs h)),
          inner_zero_right, mul_zero])]
      simpa only [M, TauCeti.PDE.matrixBilinearForm_smul_one_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hright, neg_zero] using he
  obtain ⟨v, hv, hvq, hest⟩ := hbound 0 q (gradient q) contDiffOn_const hweak
  have heq := Measure.eqOn_open_of_ae_eq hvq W.isOpen hv.continuousOn hq.continuousOn hx
  have hne : (closure (O : Set 𝓔)).Nonempty :=
    ⟨x, subset_closure (hxO (mem_singleton x))⟩
  simpa only [norm_iteratedFDeriv_zero, heq, iteratedFDeriv_zero, Pi.zero_apply, norm_zero,
    hne.image_const, csSup_singleton, Finset.sum_const_zero, add_zero]
    using hest x (mem_singleton x)

/-- For radii at least a positive `Rzero` whose open ball contains the target, the exhaustion
solutions are pointwise nondecreasing. As the radius tends to infinity they converge to the
continuous weak Poisson solution at each point outside the absorbing terminal. -/
theorem exhaustion_pointwise_limit (V : EKPotential d) (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1)
    (T : C(𝓔, ℝ)) (g : 𝓔 → 𝓔) (hT : IsWeakPoissonSolution Tm ε T g)
    (Rzero : ℝ) (hRzero : 0 < Rzero) (hB : Tm.B ⊆ Metric.ball 0 Rzero)
    (u : {R : ℝ // Rzero ≤ R} → C(𝓔, ℝ))
    (hu : ∀ R, IsExhaustionSolution Tm ε R.val (u R)) :
    (∀ R S, R.val ≤ S.val → ∀ x, u R x ≤ u S x) ∧
      ∀ x ∈ Tm.Bᶜ,
        Tendsto (fun R : {R : ℝ // Rzero ≤ R} => u R x) atTop (𝓝 (T x)) := by
  obtain ⟨hexists, hnonneg, hcompare, hle⟩ := exhaustion_solutions V Tm ε
  have hmono (R S : {R : ℝ // Rzero ≤ R}) (hRS : R.val ≤ S.val) (x : 𝓔) :
      u R x ≤ u S x := hcompare R.val S.val (u R) (u S) hRS (hu R) (hu S) x
  refine ⟨hmono, ?_⟩
  obtain ⟨r, _, hr, w, hw, J, hJ, s, hs, W, hweak, _, huniq⟩ :=
    exhaustion_weak_limit V Tm ε
  let v (n : ℕ) := w (s n)
  have hrad : Tendsto (fun n => r (s n)) atTop atTop := hr.comp hs.tendsto_atTop
  have hv0 (n : ℕ) (y : 𝓔) : 0 ≤ v n y := hnonneg _ _ (hw (s n)) y
  have hvT (n : ℕ) (y : 𝓔) : v n y ≤ T y := hle _ _ T g (hw (s n)) hT y
  let μ := gibbs V ε
  let ν := μ.restrict ((⊤ : Opens 𝓔) : Set 𝓔)
  have hν : ν = μ := gibbs_restrict_top V ε
  have hTLp : MemLp (T : 𝓔 → ℝ) 2 μ := hT.1.1.2.1
  have hTLpν : MemLp (T : 𝓔 → ℝ) 2 ν := hν.symm ▸ hTLp
  have hvLp (n : ℕ) : MemLp (v n : 𝓔 → ℝ) 2 μ :=
    (memLp_jetValue (J (s n) : H1Jet V ε)).ae_eq ((ae_gibbs_iff V ε).2 (hJ (s n)).1)
  let P : spaceVB Tm ε →L[ℝ] Lp ℝ 2 ν :=
    TauCeti.Sobolev1JetLp.valueL.comp (spaceVB Tm ε).subtypeL
  let L : spaceVB Tm ε →L[ℝ] ℝ := (innerSL ℝ (hTLpν.toLp _)).comp P
  have hL (K : spaceVB Tm ε) :
      L K = ∫ y, jetValue (K : H1Jet V ε) y * T y ∂μ := by
    simp only [L, P, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      TauCeti.Sobolev1JetLp.valueL_apply, innerSL_apply_apply, L2.inner_def,
      RCLike.inner_apply, conj_trivial, ← hν]
    apply integral_congr_ae
    filter_upwards [hTLpν.coeFn_toLp] with y hy
    rw [hy]
    rfl
  have hLT : L W = ∫ y, T y * T y ∂μ := by
    rw [hL]
    exact integral_congr_ae (((ae_gibbs_iff V ε).2 (huniq T g hT).1).mono
      fun y hy => congrArg (· * T y) hy)
  have hpair : Tendsto (fun n => ∫ y, v n y * T y ∂μ) atTop
      (𝓝 (∫ y, T y * T y ∂μ)) := by
    rw [← hLT]
    apply (hweak L).congr
    intro n
    rw [hL]
    exact integral_congr_ae (((ae_gibbs_iff V ε).2 (hJ (s n)).1).mono
      fun y hy => congrArg (· * T y) hy)
  -- Comparison bounds the squared error by the pairing of the error with T.
  let q (n : ℕ) : 𝓔 → ℝ := (T : 𝓔 → ℝ) - v n
  have hqLp (n : ℕ) : MemLp (q n) 2 μ := hTLp.sub (hvLp n)
  have hsq : Tendsto (fun n => ∫ y, q n y ^ 2 ∂μ) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => ∫ y, T y * T y ∂μ) atTop
        (𝓝 (∫ y, T y * T y ∂μ)) := tendsto_const_nhds
    have hgap := hconst.sub hpair
    rw [sub_self] at hgap
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgap
      (fun _ => integral_nonneg fun _ => sq_nonneg _) fun n => ?_
    change _ ≤ (∫ y, ((T : 𝓔 → ℝ) * T) y ∂μ) -
      ∫ y, ((v n : 𝓔 → ℝ) * T) y ∂μ
    rw [← integral_sub (hTLp.integrable_mul hTLp) ((hvLp n).integrable_mul hTLp)]
    refine integral_mono (hqLp n).integrable_sq
      ((hTLp.integrable_mul hTLp).sub ((hvLp n).integrable_mul hTLp)) fun y => ?_
    change (T y - v n y) ^ 2 ≤ T y * T y - v n y * T y
    rw [← sub_mul, pow_two]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (hv0 n y)) (sub_nonneg.mpr (hvT n y))
  obtain ⟨S, hST, _, hS, _, _, hSgen⟩ := weak_poisson_smooth_representative V Tm ε T g hT
  have heq : (S : 𝓔 → ℝ) = T := (S.continuous.ae_eq_iff_eq volume T.continuous).mp hST
  rw [heq] at hS hSgen
  intro x hx
  let A := ‖x‖ + 1
  let U : Opens 𝓔 := ⟨exhaustionDomain Tm A, isOpen_exhaustionDomain Tm A⟩
  have hxU : x ∈ U := ⟨mem_ball_zero_iff.mpr (lt_add_one ‖x‖), hx⟩
  obtain ⟨O, hO, C, _, hbound⟩ := exists_local_bound_of_ekGenerator_eq_zero V ε U hxU
  obtain ⟨c, hc, hmeasure⟩ := Measure.exists_restrict_le_smul_withDensity_ofReal volume hO
    (continuous_gibbsDensity V ε).continuousOn (fun y _ => gibbsDensity_pos V ε y)
  rw [← gibbs_eq_withDensity] at hmeasure
  have hlocal : Tendsto (fun n => ∫ y in O, q n y ^ 2) atTop (𝓝 0) := by
    have hscale := hsq.const_mul c.toReal
    rw [mul_zero] at hscale
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscale
      (fun _ => integral_nonneg fun _ => sq_nonneg _) fun n => ?_
    have hsub : (O : Set 𝓔) ⊆ closure (O : Set 𝓔) := subset_closure
    have hdom := (Measure.restrict_mono (μ := volume) hsub le_rfl).trans hmeasure
    have hi := integral_mono_measure hdom (Eventually.of_forall fun y => sq_nonneg (q n y))
      ((hqLp n).integrable_sq.smul_measure hc)
    simpa only [integral_smul_measure, smul_eq_mul] using hi
  have hpoint : Tendsto (fun n => v n x) atTop (𝓝 (T x)) := by
    have hscale := (Real.continuous_sqrt.continuousAt.tendsto.comp hlocal).const_mul C
    rw [Real.sqrt_zero, mul_zero] at hscale
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscale
      (Eventually.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [hrad.eventually_ge_atTop A] with n hn
    have hsub : (U : Set 𝓔) ⊆ exhaustionDomain Tm (r (s n)) :=
      sdiff_subset_sdiff_left (ball_subset_ball hn)
    have hTs := hS.mono (show (U : Set 𝓔) ⊆ Tm.Bᶜ from fun _ hy => hy.2)
    have hvs := (hw (s n)).1.mono hsub
    have hgen : ∀ y ∈ U, ekGenerator V ε (q n) y = 0 := by
      intro y hy
      have hyU := U.isOpen.mem_nhds hy
      change ekGenerator V ε ((T : 𝓔 → ℝ) - v n) y = 0
      rw [ekGenerator_sub V ε ((hTs.of_le (by simp)).contDiffAt hyU)
        ((hvs.of_le (by simp)).contDiffAt hyU), hSgen y hy.2, (hw (s n)).2.1 y (hsub hy),
        sub_self]
    simpa only [Function.comp_apply, q, Pi.sub_apply, Real.norm_eq_abs, Real.dist_eq,
      abs_sub_comm (v n x) (T x)] using hbound (q n) (hTs.sub hvs) hgen
  -- Identify the weak-limit producer's solutions with the supplied family at common radii.
  let ρ (n : ℕ) : {R : ℝ // Rzero ≤ R} := ⟨max Rzero (r (s n)), le_max_left _ _⟩
  have hagree : (fun n => v n x) =ᶠ[atTop] fun n => u (ρ n) x := by
    filter_upwards [hrad.eventually_ge_atTop Rzero] with n hn
    have hρ : (ρ n).val = r (s n) := max_eq_right hn
    have hv : IsExhaustionSolution Tm ε (ρ n).val (v n) := hρ.symm ▸ hw (s n)
    obtain ⟨f, _, hf⟩ := hexists (ρ n).val (hRzero.trans_le (ρ n).property)
      (hB.trans (ball_subset_ball (ρ n).property))
    exact congrArg (fun z : C(𝓔, ℝ) => z x) ((hf _ hv).trans (hf _ (hu (ρ n))).symm)
  have hseq := hpoint.congr' hagree
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨n, hn⟩ := (hseq.eventually_const_lt ha).exists
    filter_upwards [eventually_ge_atTop (ρ n)] with R hR
    exact hn.trans_le (hmono (ρ n) R hR x)
  · exact Eventually.of_forall fun R => (hle _ _ T g (hu R) hT x).trans_lt hb

/-- A continuous weak Poisson solution is pointwise bounded above by every nonnegative
classical solution satisfying `IsNonnegPoissonSolution`. -/
theorem weak_poisson_minimal (V : EKPotential d) (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1)
    (T : C(𝓔, ℝ)) (g : 𝓔 → 𝓔) (hT : IsWeakPoissonSolution Tm ε T g) :
    ∀ S : 𝓔 → ℝ, IsNonnegPoissonSolution Tm ε S → ∀ x, T x ≤ S x := by
  classical
  intro S hS
  obtain ⟨hSc, _, hS2, hSL, hS0⟩ := (isNonnegPoissonSolution_iff Tm ε S).mp hS
  let v : C(𝓔, ℝ) := ⟨S, hSc⟩
  obtain ⟨D, hD, hB⟩ := Tm.exists_domain_B
  obtain ⟨r, hr⟩ := hD.2.2.1.isCompact_closure.isBounded.subset_ball (0 : 𝓔)
  let Rzero := max r 1
  have hRzero : 0 < Rzero := zero_lt_one.trans_le (le_max_right r 1)
  have hBR : Tm.B ⊆ ball 0 Rzero :=
    (hB ▸ hr).trans (ball_subset_ball (le_max_left r 1))
  let instNonemptyExhaustionRadii : Nonempty {R : ℝ // Rzero ≤ R} := ⟨⟨Rzero, le_rfl⟩⟩
  obtain ⟨hexists, _⟩ := exhaustion_solutions V Tm ε
  choose u hu using fun R : {R : ℝ // Rzero ≤ R} =>
    (hexists R.val (hRzero.trans_le R.property)
      (hBR.trans (ball_subset_ball R.property))).exists
  have hlim := (exhaustion_pointwise_limit V Tm ε T g hT Rzero hRzero hBR u hu).2
  intro x
  by_cases hx : x ∈ Tm.B
  · obtain ⟨Q, hQT, _, _, _, hQB, _⟩ :=
      weak_poisson_smooth_representative V Tm ε T g hT
    have hEq : (Q : 𝓔 → ℝ) = T :=
      (Q.continuous.ae_eq_iff_eq volume T.continuous).mp hQT
    rw [← congrFun hEq x, hQB x hx]
    exact hS0 x
  · refine le_of_tendsto' (hlim x hx) fun R => ?_
    have hsub : exhaustionDomain Tm R.val ⊆ Tm.Bᶜ := fun _ hy => hy.2
    exact exhaustionSolution_le_of_nonneg V Tm ε (hu R) (v := v) (hS2.mono hsub)
      (fun y hy => hSL y (hsub hy)) hS0 x

end EyringKramer.Poisson

end
