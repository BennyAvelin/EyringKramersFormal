/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Objects
public import EyringKramer.Multiwell.Analytic.SmoothTrace
import EyringKramer.Multiwell.Analytic.SmoothOpenCharts
import EyringKramer.Multiwell.Analytic.SmoothBallGeometry
import EyringKramer.Poisson.Sobolev
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Topology.Frontier

/-!
# Density from matching traces at a ball

A whole-space Sobolev value supported in a large ball and zero in a smaller ball has
zero trace on the bounded annulus. Matching the ambient traces on its two boundary
spheres and applying the zero-trace kernel gives compact smooth exterior tests.
-/

public noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace Metric TauCeti
open scoped Distributions ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Analytic

variable {n : ℕ}

private local instance (priority := 1100) traceDensityContinuousSMul : ContinuousSMul ℝ
  (EuclideanSpace ℝ (Fin (n + 1))) :=
  inferInstance

private theorem trace_density_annulus (c : (EuclideanSpace ℝ (Fin (n + 1)))) {r R : ℝ} (hr : 0 < r)
  (hrR : r < R) :
    IsSmoothBoundedOpen (ball c R \ closedBall c r) ∧
      frontier (ball c R \ closedBall c r) = frontier (ball c R) ∪ frontier (ball c r) := by
  have hsub : closedBall c r ⊆ ball c R := closedBall_subset_ball hrR
  have hf := isOpen_ball.frontier_sdiff_of_isClosed isClosed_closedBall hsub
  have hfront : frontier (ball c R \ closedBall c r) =
      frontier (ball c R) ∪ frontier (ball c r) := by
    rw [hf, frontier_closedBall c hr.ne', frontier_ball c hr.ne']
  refine ⟨⟨isOpen_ball.sdiff isClosed_closedBall, isBounded_ball.subset sdiff_subset,
    fun x hx => ?_⟩, hfront⟩
  rw [hfront] at hx
  rcases hx with hx | hx
  · have hxnot : x ∉ closedBall c r := by
      intro h
      apply hx.2
      simpa only [isOpen_ball.interior_eq] using hsub h
    obtain ⟨O, hO, hxO, ψ, hψ, hg, hs⟩ :=
      (isSmoothBoundedOpen_ball c (hr.trans hrR)).2.2 x hx
    refine ⟨O \ closedBall c r, hO.sdiff isClosed_closedBall, ⟨hxO, hxnot⟩,
      ψ, hψ, fun y hy => hg y hy.1, ?_⟩
    intro y hy
    exact (and_iff_left hy.2).trans (hs y hy.1)
  · have hxc : x ≠ c := by
      intro h
      subst x
      apply hx.2
      simpa only [isOpen_ball.interior_eq] using (mem_ball_self hr : c ∈ ball c r)
    have hxR : x ∈ ball c R := hsub (closure_ball_subset_closedBall hx.1)
    refine ⟨ball c R ∩ {c}ᶜ, isOpen_ball.inter isOpen_compl_singleton, ⟨hxR, hxc⟩,
      (fun y => r ^ 2 - ‖y - c‖ ^ 2),
      contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ), ?_, ?_⟩
    · intro y hy
      have he : gradient (fun z : (EuclideanSpace ℝ (Fin (n + 1))) => r ^ 2 - ‖z - c‖ ^ 2) y = -((2
        : ℝ) • (y - c)) := by
        simp only [sub_eq_add_neg, TauCeti.gradient_const_add]
        exact (TauCeti.gradient_neg (f := fun z : (EuclideanSpace ℝ (Fin (n + 1))) => ‖z - c‖ ^
          2)).trans
          (congrArg Neg.neg (TauCeti.gradient_norm_sq_sub c y))
      rw [he, neg_ne_zero]
      exact smul_ne_zero two_ne_zero (sub_ne_zero.mpr hy.2)
    · intro y hy
      change (y ∈ ball c R ∧ y ∉ closedBall c r) ↔ r ^ 2 - ‖y - c‖ ^ 2 < 0
      rw [and_iff_right hy.1, mem_closedBall, dist_eq_norm, not_le, sub_neg,
        sq_lt_sq₀ hr.le (norm_nonneg _)]

/-- Matching traces on both spheres put a compactly supported zero-ball value in the
zero-boundary Sobolev space of the intervening annulus. -/
private theorem trace_density_annulus_zero (c : (EuclideanSpace ℝ (Fin (n + 1)))) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (w : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2)
    (hz : ∀ᵐ x ∂volume, x ∈ closedBall c r → W1p.value w x = 0)
    (hs : ∀ᵐ x ∂volume, x ∉ ball c R → W1p.value w x = 0) :
    W1p.restrictL (le_top : (⟨ball c R \ closedBall c r,
      isOpen_ball.sdiff isClosed_closedBall⟩ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) ≤ ⊤) w ∈
      w1p0Submodule volume ⟨ball c R \ closedBall c r,
        isOpen_ball.sdiff isClosed_closedBall⟩ 2 := by
  let A : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball c R \ closedBall c r, isOpen_ball.sdiff
    isClosed_closedBall⟩
  let B : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball c r, isOpen_ball⟩
  let C : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball c (R + 1) \ closedBall c R,
    isOpen_ball.sdiff isClosed_closedBall⟩
  have hA := (trace_density_annulus c hr hrR).1
  have hB := isSmoothBoundedOpen_ball c hr
  have hC := (trace_density_annulus c (hr.trans hrR) (lt_add_one R)).1
  have hfA := (trace_density_annulus c hr hrR).2
  have hfC := (trace_density_annulus c (hr.trans hrR) (lt_add_one R)).2
  obtain ⟨T, hT, hkernel, _, _⟩ := smooth_trace_zero_iff_and_extend
    (by omega : 1 ≤ n + 1) A hA
  have trace_eq (S : W1p volume A 2 →L[ℝ]
      Lp ℝ 2 ((μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (frontier (A : Set
        (EuclideanSpace ℝ (Fin (n + 1)))))))
      (hS : ∀ (v : W1p volume A 2) (f : (EuclideanSpace ℝ (Fin (n + 1))) → ℝ), ContinuousOn f
        (closure (A : Set (EuclideanSpace ℝ (Fin (n + 1))))) →
        W1p.value v =ᵐ[volume.restrict (A : Set (EuclideanSpace ℝ (Fin (n + 1))))] f →
        S v =ᵐ[(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (frontier (A : Set
          (EuclideanSpace ℝ (Fin (n + 1)))))] f) :
      T (W1p.restrictL le_top w) = S (W1p.restrictL le_top w) := by
    have hdense := W1p.denseRange_ofTestFunctionₗ_top
      (mu := volume) (p := 2) («E» := (EuclideanSpace ℝ (Fin (n + 1)))) ENNReal.ofNat_ne_top
    refine hdense.induction_on w
      (isClosed_eq (T.comp (W1p.restrictL le_top)).continuous
        (S.comp (W1p.restrictL le_top)).continuous) ?_
    intro φ
    apply Lp.ext
    exact (hT _ φ φ.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)).trans
      ((hS _ φ φ.continuous.continuousOn
        (W1p.value_restrictL_ofTestFunctionₗ_ae le_top φ)).symm)
  have hzB : W1p.value w =ᵐ[volume.restrict (B : Set (EuclideanSpace ℝ (Fin (n + 1))))] 0 := by
    filter_upwards [ae_restrict_of_ae hz, ae_restrict_mem isOpen_ball.measurableSet]
      with x hx hxB
    exact hx (ball_subset_closedBall hxB)
  have hzC : W1p.value w =ᵐ[volume.restrict (C : Set (EuclideanSpace ℝ (Fin (n + 1))))] 0 := by
    filter_upwards [ae_restrict_of_ae hs,
      ae_restrict_mem (isOpen_ball.sdiff isClosed_closedBall).measurableSet] with x hx hxC
    exact hx (fun hxR => hxC.2 (ball_subset_closedBall hxR))
  obtain ⟨S, _, hS, _, _, hzero⟩ := smooth_trace_agrees_across_interface
    (by omega : 1 ≤ n + 1) A B hA hB (frontier (ball c r))
    (by rw [show (A : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball c R \ closedBall c r from rfl,
      hfA]
        exact fun _ hx => ⟨Or.inr hx, hx⟩)
  have hin : T (W1p.restrictL le_top w) =ᵐ[(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n +
    1)))).restrict
      (frontier (ball c r))] 0 := by
    rw [trace_eq S hS]
    exact hzero w hzB
  obtain ⟨S, _, hS, _, _, hzero⟩ := smooth_trace_agrees_across_interface
    (by omega : 1 ≤ n + 1) A C hA hC (frontier (ball c R))
    (by change frontier (ball c R) ⊆
          frontier (ball c R \ closedBall c r) ∩ frontier (ball c (R + 1) \ closedBall c R)
        rw [hfA, hfC]
        exact fun _ hx => ⟨Or.inl hx, Or.inr hx⟩)
  have hout : T (W1p.restrictL le_top w) =ᵐ[(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n +
    1)))).restrict
      (frontier (ball c R))] 0 := by
    rw [trace_eq S hS]
    exact hzero w hzC
  have hzero : T (W1p.restrictL le_top w) = 0 := by
    apply Lp.eq_zero_iff_ae_eq_zero.mpr
    change ∀ᵐ x ∂(μHE[n] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict (frontier (ball c R \
      closedBall c r)),
      T (W1p.restrictL le_top w) x = 0
    rw [hfA, ae_restrict_union_iff]
    exact ⟨hout, hin⟩
  have hm := (hkernel (W1p.restrictL le_top w) 0).mp (by simpa only [sub_zero] using hzero)
  simpa only [sub_zero] using hm

/-- Compact ambient Sobolev values zero on a ball admit smooth tests away from that ball.
The two trace exports supply the boundary condition and the annular test approximation. -/
theorem exists_smooth_tests_of_ball_trace (c : (EuclideanSpace ℝ (Fin (n + 1)))) {r : ℝ} (hr : 0 <
  r)
    (w : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2) {K O : Set (EuclideanSpace ℝ
      (Fin (n + 1)))}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hs : ∀ᵐ x ∂volume, x ∉ K → W1p.value w x = 0)
    (hz : ∀ᵐ x ∂volume, x ∈ closedBall c r → W1p.value w x = 0)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ φ : (EuclideanSpace ℝ (Fin (n + 1))) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ O \ closedBall c r ∧
      eLpNorm (φ - (W1p.value w : (EuclideanSpace ℝ (Fin (n + 1))) → ℝ)) 2 volume +
        eLpNorm (gradient φ - (W1p.gradient w : (EuclideanSpace ℝ (Fin (n + 1))) → (EuclideanSpace ℝ
          (Fin (n + 1))))) 2 volume ≤ δ := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball c
  let R := max R₀ r + 1
  have hrR : r < R := (le_max_right R₀ r).trans_lt (lt_add_one _)
  have hKR : K ⊆ ball c R := hR₀.trans
    (ball_subset_ball ((le_max_left R₀ r).trans (le_add_of_nonneg_right zero_le_one)))
  let A : Opens (EuclideanSpace ℝ (Fin (n + 1))) := ⟨ball c R \ closedBall c r, isOpen_ball.sdiff
    isClosed_closedBall⟩
  have hA := (trace_density_annulus c hr hrR).1
  have hsR : ∀ᵐ x ∂volume, x ∉ ball c R → W1p.value w x = 0 :=
    hs.mono fun x hx hxR => hx (fun hxK => hxR (hKR hxK))
  have hmem := trace_density_annulus_zero c hr hrR w hz hsR
  obtain ⟨_, _, _, hseq, _⟩ := smooth_trace_zero_iff_and_extend
    (by omega : 1 ≤ n + 1) A hA
  obtain ⟨ψ, hψ⟩ := (hseq (W1p.restrictL le_top w)).mp hmem
  let z (j : ℕ) : W1p0 volume A 2 :=
    ⟨W1p.ofTestFunctionₗ volume A 2 (ψ j), W1p.ofTestFunctionₗ_mem_w1p0Submodule (ψ j)⟩
  let z₀ : W1p0 volume A 2 := ⟨W1p.restrictL le_top w, hmem⟩
  have hzlim : Tendsto z atTop (𝓝 z₀) := tendsto_subtype_rng.mpr hψ
  have hex : Continuous (fun v : W1p0 volume A 2 =>
      (W1p0.extendByZeroL le_top v : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2)) :=
    continuous_subtypeVal.comp (W1p0.extendByZeroL le_top).continuous
  have hex₀ : (W1p0.extendByZeroL le_top z₀ : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n +
    1)))) 2) = w := by
    apply W1p.ext_value
    apply Lp.ext
    have hv := W1p0.value_extendByZeroL_top_ae z₀
    have hres := (ae_restrict_iff' A.isOpen.measurableSet).mp
      (W1p.value_restrictL_ae (le_top : A ≤ ⊤) w)
    simp only [Opens.coe_top, Measure.restrict_univ] at hv hres ⊢
    filter_upwards [hv, hres, hz, hsR] with x hx hres hz hsR
    rw [hx]
    by_cases hxA : x ∈ (A : Set (EuclideanSpace ℝ (Fin (n + 1))))
    · rw [indicator_of_mem hxA, hres hxA]
    · rw [indicator_of_notMem hxA]
      by_cases hxB : x ∈ closedBall c r
      · exact (hz hxB).symm
      · exact (hsR (fun hxR => hxA ⟨hxR, hxB⟩)).symm
  have helim : Tendsto (fun j => (W1p0.extendByZeroL le_top (z j) :
      W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2)) atTop (𝓝 w) := by
    rw [← hex₀]
    exact (hex.tendsto z₀).comp hzlim
  obtain ⟨σ, M, hσ, _, hσone, hσc, hσO, hM, hσM, hσg⟩ :=
    hK.exists_contDiff_cutoff_with_bounds hO hKO
  let L := W1p.contDiffSMulL (mu := volume) (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))))
    (p := 2)
    σ hσ hM (fun x _ => hσM x) (fun x _ => hσg x)
  have hLw : L w = w := by
    apply W1p.ext_value
    apply Lp.ext
    have hv := W1p.value_contDiffSMul_ae hσ hM (fun x _ => hσM x)
      (fun x _ => hσg x) w
    simp only [Opens.coe_top, Measure.restrict_univ] at hv ⊢
    filter_upwards [hv, hs] with x hx hxK
    rw [show W1p.value (L w) x = σ x * W1p.value w x from by
      simpa only [L, W1p.contDiffSMulL_apply, smul_eq_mul] using hx]
    by_cases hx : x ∈ K
    · rw [show σ x = 1 from hσone.trans interior_subset hx, one_mul]
    · rw [hxK hx, mul_zero]
  let Φ (j : ℕ) : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ) :=
    ⟨σ * (ψ j : (EuclideanSpace ℝ (Fin (n + 1))) → ℝ), hσ.mul (ψ j).contDiff,
      hσc.mul_right, subset_univ _⟩
  have hjet (j : ℕ) : L (W1p0.extendByZeroL le_top (z j)) =
      W1p.ofTestFunctionₗ volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2 (Φ j) := by
    have he : (W1p0.extendByZeroL le_top (z j) : W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n +
      1)))) 2) =
        W1p.ofTestFunctionₗ volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))) 2
          (TestFunction.monoCLM ℝ (ψ j)) := by
      apply Subtype.ext
      rw [W1p0.coe_extendByZeroL]
      exact Sobolev1JetLp.extendByZeroₗᵢ_ofTestFunctionₗ le_top (ψ j)
    rw [he]
    change W1p.contDiffSMulL σ hσ hM _ _ _ = _
    rw [W1p.contDiffSMulL_apply]
    exact W1p.contDiffSMul_ofTestFunctionₗ hσ hM (fun x _ => hσM x)
      (fun x _ => hσg x) (TestFunction.monoCLM ℝ (ψ j)) (Φ j) (by
        simp only [Φ, TestFunction.coe_monoCLM_of_le le_rfl (le_top : A ≤ ⊤)]
        rfl)
  have hlim : Tendsto (fun j => W1p.ofTestFunctionₗ volume (⊤ : Opens (EuclideanSpace ℝ (Fin (n +
    1)))) 2 (Φ j))
      atTop (𝓝 w) := by
    have ht := (L.continuous.tendsto w).comp helim
    simp only [Function.comp_def, hjet, hLw] at ht
    exact ht
  have hvlim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
    ((W1p.valueL (mu := volume) (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) (p :=
      2)).continuous.tendsto w
      |>.comp hlim)
  have hglim := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
    ((W1p.gradientL (mu := volume) (Omega := (⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1))))) (p :=
      2)).continuous.tendsto w
      |>.comp hlim)
  simp only [Opens.coe_top, Measure.restrict_univ] at hvlim hglim
  have hvlim' : Tendsto (fun j => eLpNorm ((Φ j : (EuclideanSpace ℝ (Fin (n + 1))) → ℝ) - (W1p.value
    w : (EuclideanSpace ℝ (Fin (n + 1))) → ℝ)) 2 volume)
      atTop (𝓝 0) := by
    apply hvlim.congr
    intro j
    simp only [Function.comp_apply]
    rw [W1p.valueL_apply, W1p.valueL_apply]
    exact eLpNorm_congr_ae
      ((W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (Φ j)).sub .rfl)
  have hglim' : Tendsto (fun j => eLpNorm (gradient (Φ j : (EuclideanSpace ℝ (Fin (n + 1))) → ℝ) -
    (W1p.gradient w : (EuclideanSpace ℝ (Fin (n + 1))) → (EuclideanSpace ℝ (Fin (n + 1)))))
      2 volume) atTop (𝓝 0) := by
    apply hglim.congr
    intro j
    simp only [Function.comp_apply]
    rw [W1p.gradientL_apply, W1p.gradientL_apply]
    exact eLpNorm_congr_ae
      ((W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (Φ j)).sub .rfl)
  have ht := hvlim'.add hglim'
  simp only [add_zero] at ht
  obtain ⟨j, hj⟩ := (ENNReal.tendsto_nhds_zero.mp ht δ hδ).exists
  refine ⟨Φ j, (Φ j).contDiff, (Φ j).hasCompactSupport, ?_, hj⟩
  intro x hx
  have hxσ : x ∈ tsupport σ := tsupport_mul_subset_left hx
  have hxψ : x ∈ tsupport (ψ j : (EuclideanSpace ℝ (Fin (n + 1))) → ℝ) := tsupport_mul_subset_right
    hx
  exact ⟨hσO hxσ, ((ψ j).tsupport_subset hxψ).2⟩

end EyringKramer.Multiwell.Analytic

end
