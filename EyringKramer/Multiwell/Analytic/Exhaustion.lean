/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Analytic.DirichletData
public import EyringKramer.Frozen.Defs.Multiwell.IsMinimumBallTarget
import EyringKramer.Lib.Sobolev.WeakDifferential
import EyringKramer.Multiwell.Analytic.BoundedDirichlet
import EyringKramer.Multiwell.Analytic.Coercivity
import EyringKramer.Multiwell.Analytic.ExteriorLocalizationGeometry
import EyringKramer.Multiwell.Analytic.ExteriorRegularity
import EyringKramer.Multiwell.Analytic.Hilbert
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Analytic.Pointwise
import EyringKramer.Multiwell.Analytic.PoissonVariational
import EyringKramer.Multiwell.Analytic.ScalarRegularity
import EyringKramer.Multiwell.Analytic.SmoothBallGeometry
import EyringKramer.Multiwell.Analytic.WeightedDensity
import EyringKramer.Multiwell.Foundations.FrozenBridges
import EyringKramer.Poisson.Sobolev
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Piecewise
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.WithDensity.Compact
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # Bounded exhaustion of the exterior Poisson problem

The construction and limit argument generalize the two-well proof in
`EyringKramer/Poisson/Exhaustion.lean`.
-/

public noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Laplacian RealInnerProductSpace Topology

namespace EyringKramer.Multiwell.Analytic

variable {d : ℕ}

local notation "𝓔" => EuclideanSpace ℝ (Fin d)

-- The two charts are those in ExteriorLocalizationGeometry, at a prescribed radius.
private theorem isSmoothBoundedOpen_exhaustion {ι : Type} [Finite ι] (m : ι → 𝓔) (r : ι → ℝ)
    (hr : ∀ i, 0 < r i)
    (hdisj : Pairwise fun i j => Disjoint (closedBall (m i) (r i)) (closedBall (m j) (r j)))
    {R : ℝ} (hR : 0 < R) (hBR : closedBallUnion m r univ ⊆ ball 0 R) :
    IsSmoothBoundedOpen (ball 0 R \ closedBallUnion m r univ) := by
  let B := closedBallUnion m r univ
  have hc : IsClosed B := (isCompact_closedBallUnion m r univ).isClosed
  refine ⟨isOpen_ball.sdiff hc, isBounded_ball.subset sdiff_subset, fun x hx => ?_⟩
  rcases frontier_inter_subset (ball (0 : 𝓔) R) Bᶜ hx with ⟨hxR, -⟩ | ⟨-, hxB⟩
  · have hxnot (h : x ∈ B) : False := by
      apply hxR.2
      rw [isOpen_ball.interior_eq]
      exact hBR h
    obtain ⟨O, hO, hxO, ψ, hψ, hg, hs⟩ := (isSmoothBoundedOpen_ball (0 : 𝓔) hR).2.2 x hxR
    exact ⟨O ∩ Bᶜ, hO.inter hc.isOpen_compl, ⟨hxO, hxnot⟩, ψ, hψ,
      fun y hy => hg y hy.1, fun y hy => (and_iff_left hy.2).trans (hs y hy.1)⟩
  · have hxB' : x ∈ B := hc.frontier_subset (frontier_compl B ▸ hxB)
    obtain ⟨O, hO, hxO, ψ, hψ, hg, hs⟩ :=
      ball_union_exterior_boundary_charts m r hr hdisj x hxB
    exact ⟨O ∩ ball 0 R, hO.inter isOpen_ball, ⟨hxO, hBR hxB'⟩, ψ, hψ,
      fun y hy => hg y hy.1, fun y hy => (and_iff_right hy.2).trans (hs y hy.1)⟩

-- The zero-extension step follows Comparison.TargetPoisson (Apache-2.0).
private theorem exists_exhaustion_solution (U : MorsePotential d) (ε : Ioc (0 : ℝ) 1)
    {D : Set 𝓔} (hD : IsSmoothBoundedOpen D) :
    ∃ w : 𝓔 → ℝ, IsZeroDirichletPoisson U.U D ε w ∧
      ∀ φ : 𝓔 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D →
        gibbsEnergy U.U ε (D.indicator (gradient w)) (gradient φ) =
          ∫ x, φ x ∂gibbs U.U ε := by
  classical
  obtain ⟨z, hz, -, u, huz, hu, hup, hub, hueq⟩ :=
    bounded_dirichlet_exists_unique U ε ⟨D, hD.1⟩ hD 0 (fun _ => 1)
      contDiffOn_const contDiffOn_const
  have huc : ContinuousOn u (closure D) := by
    refine continuousOn_of_locally_continuousOn fun x hx => ?_
    by_cases hxD : x ∈ D
    · exact ⟨D, hD.1, hxD, hu.continuousOn.mono inter_subset_right⟩
    obtain ⟨O, hO, hxO, q, hq, heq⟩ := hup x ⟨hx, hD.1.interior_eq.symm ▸ hxD⟩
    rw [← closure_eq_self_union_frontier] at heq
    exact ⟨O, hO, hxO, (hq.continuousOn.mono inter_subset_right).congr
      (fun _ hy => (heq ⟨hy.2, hy.1⟩).symm)⟩
  let w := D.indicator u
  have hwu : EqOn w u D := fun _ hx => indicator_of_mem hx u
  have hwc : Continuous w :=
    continuous_piecewise (fun x hx => hub hx) huc continuousOn_const
  have hws := hu.congr hwu
  refine ⟨w, ⟨hwc, fun _ hx => indicator_of_notMem hx u, hws.of_le (by simp), ?_⟩, ?_⟩
  · intro x hx
    have he := hwu.eventuallyEq_of_mem (hD.1.mem_nhds hx)
    rw [gibbsGenerator, (InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds,
      he.gradient_eq]
    exact hueq x hx
  · intro φ hφ hc hs
    have hzg : TauCeti.W1p.gradient z =ᵐ[volume.restrict D] gradient w :=
      TauCeti.W1p.gradient_ae_eq_of_contDiffOn z (hws.of_le (by simp))
        (huz.symm.trans (ae_restrict_of_forall_mem hD.1.measurableSet
          fun _ hx => (hwu hx).symm))
    have ht := hz.1.2 φ hφ hc hs
    change (∫ x in D, ((ε : ℝ) * gibbsDensity U.U ε x) *
      ⟪TauCeti.W1p.gradient z x, gradient φ x⟫) =
      ∫ x in D, (1 : ℝ) * gibbsDensity U.U ε x * φ x at ht
    simp only [one_mul] at ht
    simp only [gibbsEnergy, gibbs_eq_withDensity,
      TauCeti.MeasureTheory.integral_withDensity_ofReal
        (continuous_gibbsDensity U.smooth.continuous ε).aemeasurable
        (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le), smul_eq_mul]
    rw [← integral_const_mul]
    calc
      _ = ∫ x in D, ((ε : ℝ) * gibbsDensity U.U ε x) *
          ⟪TauCeti.W1p.gradient z x, gradient φ x⟫ := by
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := D)
          (f := fun x => (ε : ℝ) * (gibbsDensity U.U ε x *
            ⟪D.indicator (gradient w) x, gradient φ x⟫))
          (fun x hx => by rw [indicator_of_notMem hx, inner_zero_left, mul_zero, mul_zero])]
        refine integral_congr_ae ?_
        filter_upwards [hzg, ae_restrict_mem hD.1.measurableSet] with x hg hx
        rw [indicator_of_mem hx, hg, mul_assoc]
      _ = ∫ x in D, gibbsDensity U.U ε x * φ x := ht
      _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx =>
        mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)))

private theorem exhaustion_solution_le (U : MorsePotential d) (ε : Ioc (0 : ℝ) 1)
    {D : Set 𝓔} (hD : IsSmoothBoundedOpen D) {w v : 𝓔 → ℝ}
    (hw : IsZeroDirichletPoisson U.U D ε w) (hvc : Continuous v) (hv0 : ∀ x, 0 ≤ v x)
    (hvs : ContDiffOn ℝ 2 v D) (hve : ∀ x ∈ D, -gibbsGenerator U.U ε v x = 1) :
    ∀ x, w x ≤ v x := by
  obtain ⟨C, hC⟩ := hD.2.1.isCompact_closure.exists_bound_of_continuousOn
    (U.smooth.continuous_gradient (by simp)).continuousOn
  intro x
  by_cases hx : x ∈ D
  · refine classical_gibbs_comparison U.dim_pos D hD.1 ⟨x, hx⟩ hD.2.1 ε ε.property.1
      U.U w v ⟨C, hC⟩ hw.2.2.1 hvs hw.1.continuousOn hvc.continuousOn ?_ ?_ x hx
    · intro y hy
      change gibbsGenerator U.U ε v y ≤ gibbsGenerator U.U ε w y
      linarith only [hve y hy, hw.2.2.2 y hy]
    · intro y hy
      rw [hw.2.1 (hD.1.interior_eq ▸ hy.2)]
      exact hv0 y
  · rw [hw.2.1 hx]
    exact hv0 x

private theorem exhaustion_energy_pairing (U : MorsePotential d) (ε : Ioc (0 : ℝ) 1)
    {k : 𝓔 → 𝓔} (hk : MemLp k 2 (gibbs U.U ε)) :
    ∃ l : H1Jet U.U ε →L[ℝ] ℝ, ∀ J, l J = gibbsEnergy U.U ε (jetGradient J) k := by
  let ν := (gibbs U.U ε).restrict (↑(⊤ : Opens 𝓔) : Set 𝓔)
  have hν : ν = gibbs U.U ε := gibbs_restrict_top U.U ε
  have hkν : MemLp k 2 ν := hν.symm ▸ hk
  let l : H1Jet U.U ε →L[ℝ] ℝ :=
    (ε : ℝ) • (innerSL ℝ (hkν.toLp k)).comp TauCeti.Sobolev1JetLp.gradientL
  refine ⟨l, fun J => ?_⟩
  have hg : TauCeti.Sobolev1JetLp.gradientL J = TauCeti.Sobolev1JetLp.gradient J :=
    TauCeti.Sobolev1JetLp.gradientL_apply J
  simp only [l, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    L2.inner_def, hg, gibbsEnergy, smul_eq_mul, ← hν]
  congr 1
  apply integral_congr_ae
  filter_upwards [hkν.coeFn_toLp] with x hx
  rw [hx, real_inner_comm]
  rfl

private theorem exhaustion_variational_of_compact_tests (U : MorsePotential d)
    {B : Set 𝓔} (hB : IsMinimumBallTarget U B) (ε : Ioc (0 : ℝ) 1)
    [IsFiniteMeasure (gibbs U.U ε)] {u : 𝓔 → ℝ} {k : 𝓔 → 𝓔}
    (hu : MemWeightedH1ZeroOn U.U ε B u k)
    (htest : ∀ φ : 𝓔 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ Bᶜ → gibbsEnergy U.U ε k (gradient φ) = ∫ x, φ x ∂gibbs U.U ε) :
    IsVariationalPoisson U.U B ε u k := by
  refine ⟨hu, fun f j hf => ?_⟩
  obtain ⟨M, r, -, hr, hd, he⟩ := isMinimumBallTarget_iff.mp hB
  obtain ⟨φ, hφ, hlim⟩ := exists_smooth_tests_tendsto U.U U.smooth Subtype.val r
    (fun m => (hr m).2) hd ε f j (he ▸ hf)
  have hf' : Tendsto (fun n => eLpNorm (f - φ n) 2 (gibbs U.U ε)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun n => ?_
    rw [eLpNorm_sub_comm]
    exact le_self_add
  have hj' : Tendsto (fun n => eLpNorm (j - gradient (φ n)) 2 (gibbs U.U ε)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun n => ?_
    rw [eLpNorm_sub_comm]
    exact le_add_self
  have hv n : MemLp (φ n) 2 (gibbs U.U ε) :=
    (hφ n).1.continuous.memLp_of_hasCompactSupport (hφ n).2.1
  have hg n : MemLp (gradient (φ n)) 2 (gibbs U.U ε) :=
    ((hφ n).1.continuous_gradient (by simp)).memLp_of_hasCompactSupport
      ((hφ n).2.1.gradient (𝕜 := ℝ))
  have hload : Tendsto (fun n => ∫ x, φ n x ∂gibbs U.U ε) atTop
      (𝓝 (∫ x, f x ∂gibbs U.U ε)) := by
    simpa only [RCLike.inner_apply, conj_trivial, one_mul] using
      TauCeti.tendsto_integral_inner_of_tendsto_eLpNorm_sub (𝕜 := ℝ) (q := 2)
        hf.1.2.1 hv (memLp_const (1 : ℝ)) hf'
  have henergy : Tendsto (fun n => gibbsEnergy U.U ε k (gradient (φ n))) atTop
      (𝓝 (gibbsEnergy U.U ε k j)) := by
    have hc (z : 𝓔 → 𝓔) : (∫ x, ⟪z x, k x⟫ ∂gibbs U.U ε) =
        ∫ x, ⟪k x, z x⟫ ∂gibbs U.U ε :=
      integral_congr_ae (ae_of_all _ fun _ => real_inner_comm _ _)
    simpa only [gibbsEnergy, hc] using
      (TauCeti.tendsto_integral_inner_of_tendsto_eLpNorm_sub (𝕜 := ℝ) (q := 2)
        hf.1.2.2 hg hu.1.2.2 hj').const_mul (ε : ℝ)
  have hfull : (∫ x, f x ∂exteriorGibbs U.U ε B) = ∫ x, f x ∂gibbs U.U ε :=
    setIntegral_eq_integral_of_ae_compl_eq_zero
      (((ae_gibbs_iff U.smooth.continuous.measurable ε).2 hf.2).mono fun _ hz hx =>
        hz (notMem_compl_iff.mp hx))
  rw [hfull]
  exact tendsto_nhds_unique henergy
    (hload.congr fun n => (htest (φ n) (hφ n).1 (hφ n).2.1
      (he.symm ▸ (hφ n).2.2)).symm)

private theorem exhaustion_value_square_tendsto (U : MorsePotential d) (ε : Ioc (0 : ℝ) 1)
    {v : 𝓔 → ℝ} {w : ℕ → 𝓔 → ℝ} {J : ℕ → H1Jet U.U ε} {K : H1Jet U.U ε}
    (hJ : ∀ n, jetValue (J n) =ᵐ[volume] w n) (hK : jetValue K =ᵐ[volume] v)
    (hweak : ∀ l : H1Jet U.U ε →L[ℝ] ℝ, Tendsto (fun n => l (J n)) atTop (𝓝 (l K)))
    (hw : ∀ n x, 0 ≤ w n x ∧ w n x ≤ v x) :
    Tendsto (fun n => ∫ x, (v x - w n x) ^ 2 ∂gibbs U.U ε) atTop (𝓝 0) := by
  let μ := gibbs U.U ε
  let ν := μ.restrict (↑(⊤ : Opens 𝓔) : Set 𝓔)
  have hν : ν = μ := gibbs_restrict_top U.U ε
  let l : H1Jet U.U ε →L[ℝ] ℝ :=
    (innerSL ℝ (TauCeti.Sobolev1JetLp.value K)).comp TauCeti.Sobolev1JetLp.valueL
  have hpair (L : H1Jet U.U ε) : l L = ∫ x, jetValue L x * v x ∂μ := by
    have he := (ae_eq_gibbs_iff U.smooth.continuous.measurable ε).mpr hK
    simp only [l, ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def,
      TauCeti.Sobolev1JetLp.valueL_apply, RCLike.inner_apply, conj_trivial]
    change (∫ x, jetValue L x * jetValue K x ∂ν) = _
    rw [hν]
    exact integral_congr_ae (he.mono fun x hx => congrArg (jetValue L x * ·) hx)
  have hpair' : Tendsto (fun n => ∫ x, w n x * v x ∂μ) atTop
      (𝓝 (∫ x, v x * v x ∂μ)) := by
    have he (L : H1Jet U.U ε) (f : 𝓔 → ℝ) (h : jetValue L =ᵐ[volume] f) :
        l L = ∫ x, f x * v x ∂μ := by
      rw [hpair]
      exact integral_congr_ae (((ae_eq_gibbs_iff U.smooth.continuous.measurable ε).mpr h).mono
        fun x hx => congrArg (· * v x) hx)
    rw [← he K v hK]
    exact (hweak l).congr fun n => he (J n) (w n) (hJ n)
  have hv : MemLp v 2 μ := (memLp_jetValue K).ae_eq
    ((ae_eq_gibbs_iff U.smooth.continuous.measurable ε).mpr hK)
  have hwLp n : MemLp (w n) 2 μ := (memLp_jetValue (J n)).ae_eq
    ((ae_eq_gibbs_iff U.smooth.continuous.measurable ε).mpr (hJ n))
  have hconst : Tendsto (fun _ : ℕ => ∫ x, v x * v x ∂μ) atTop
      (𝓝 (∫ x, v x * v x ∂μ)) := tendsto_const_nhds
  have ht := hconst.sub hpair'
  rw [sub_self] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => integral_nonneg fun _ => sq_nonneg _) fun n => ?_
  change _ ≤ (∫ x, (v * v) x ∂μ) - ∫ x, (w n * v) x ∂μ
  rw [← integral_sub (hv.integrable_mul hv) ((hwLp n).integrable_mul hv)]
  refine integral_mono (hv.sub (hwLp n)).integrable_sq
    ((hv.integrable_mul hv).sub ((hwLp n).integrable_mul hv)) fun x => ?_
  change (v x - w n x) ^ 2 ≤ v x * v x - w n x * v x
  rw [← sub_mul, pow_two]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (hw n x).1) (sub_nonneg.mpr (hw n x).2)

private theorem exhaustion_local_bound (U : MorsePotential d) (ε : Ioc (0 : ℝ) 1)
    (W : Opens 𝓔) {x : 𝓔} (hx : x ∈ W) :
    ∃ O : Opens 𝓔, IsCompact (closure (O : Set 𝓔)) ∧ ∃ C : ℝ,
      ∀ (q : 𝓔 → ℝ) (j : 𝓔 → 𝓔), Continuous q → MemWeightedH1 U.U ε q j →
        (∀ φ : 𝓔 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ W →
          gibbsEnergy U.U ε j (gradient φ) = 0) →
        ‖q x‖ ≤ C * Real.sqrt (∫ y in O, q y ^ 2) := by
  obtain ⟨O, hxO, hO, -, C, -, hest⟩ :=
    scalar_gibbs_interior_estimate U.dim_pos W U.U U.smooth.contDiffOn ε ε.property.1
      {x} isCompact_singleton (singleton_subset_iff.mpr hx) 0
  refine ⟨O, hO, C, fun q j hqc hq ht => ?_⟩
  have hρ := continuous_gibbsDensity U.smooth.continuous ε
  have hweak : Poisson.IsWeakEllipticSolution W
      (fun y => (ε : ℝ) * gibbsDensity U.U ε y) 0 q j := by
    refine ⟨⟨IsWeakGradient.hasWeakFDerivOn hq.1 W, fun K hK _ => ?_⟩, fun φ hφ hc hs => ?_⟩
    · obtain ⟨b, hb, hle⟩ := Measure.exists_restrict_le_smul_withDensity_ofReal volume hK
        hρ.continuousOn (fun y _ => gibbsDensity_pos U.U ε y)
      rw [← gibbs_eq_withDensity] at hle
      exact ⟨hq.2.1.of_measure_le_smul hb hle, hq.2.2.of_measure_le_smul hb hle⟩
    · simp only [Pi.zero_apply, zero_mul, integral_zero]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        rw [TauCeti.gradient_of_notMem_tsupport (fun h => hy (hs h)),
          inner_zero_right, mul_zero])]
      have he := ht φ hφ hc hs
      rw [gibbsEnergy, gibbs_eq_withDensity,
        TauCeti.MeasureTheory.integral_withDensity_ofReal hρ.aemeasurable
          (ae_of_all _ fun y => (gibbsDensity_pos U.U ε y).le), ← integral_const_mul] at he
      simpa only [smul_eq_mul, mul_assoc] using he
  obtain ⟨v, hva, hvs, -, hb⟩ :=
    hest 0 q j contDiffOn_const (by simpa only [gibbsDensity] using hweak)
  have he := Measure.eqOn_open_of_ae_eq hva W.isOpen hvs.continuousOn hqc.continuousOn hx
  have hne : (closure (O : Set 𝓔)).Nonempty :=
    ⟨x, subset_closure (hxO (mem_singleton x))⟩
  simpa only [norm_iteratedFDeriv_zero, he, iteratedFDeriv_zero, Pi.zero_apply, norm_zero,
    hne.image_const, csSup_singleton, Finset.sum_const_zero, add_zero]
    using hb x (mem_singleton x)

private theorem exhaustion_pointwise_of_value_square (U : MorsePotential d)
    {B : Set 𝓔} (hB : IsClosed B) (ε : Ioc (0 : ℝ) 1)
    [IsFiniteMeasure (gibbs U.U ε)]
    {v : 𝓔 → ℝ} {g : 𝓔 → 𝓔} (hvc : Continuous v) (hv0 : EqOn v 0 B)
    (hv : IsVariationalPoisson U.U B ε v g)
    {w : ℕ → 𝓔 → ℝ} {k : ℕ → 𝓔 → 𝓔} {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hw : ∀ n, IsZeroDirichletPoisson U.U (ball 0 (R n) \ B) ε (w n))
    (hk : ∀ n, MemWeightedH1 U.U ε (w n) (k n))
    (htest : ∀ n φ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      tsupport φ ⊆ ball 0 (R n) \ B →
      gibbsEnergy U.U ε (k n) (gradient φ) = ∫ y, φ y ∂gibbs U.U ε)
    (hsq : Tendsto (fun n => ∫ y, (v y - w n y) ^ 2 ∂gibbs U.U ε) atTop (𝓝 0)) :
    ∀ x, Tendsto (fun n => w n x) atTop (𝓝 (v x)) := by
  intro x
  by_cases hx : x ∈ B
  · rw [hv0 hx]
    exact tendsto_const_nhds.congr fun n => (hw n).2.1 (fun h => h.2 hx) |>.symm
  let A := ‖x‖ + 1
  let W : Opens 𝓔 := ⟨ball 0 A \ B, isOpen_ball.sdiff hB⟩
  have hxW : x ∈ W := ⟨mem_ball_zero_iff.mpr (lt_add_one _), hx⟩
  obtain ⟨O, hO, C, hest⟩ := exhaustion_local_bound U ε W hxW
  obtain ⟨b, hb, hle⟩ := Measure.exists_restrict_le_smul_withDensity_ofReal volume hO
    (continuous_gibbsDensity U.smooth.continuous ε).continuousOn
    (fun y _ => gibbsDensity_pos U.U ε y)
  rw [← gibbs_eq_withDensity] at hle
  let q (n : ℕ) := v - w n
  let j (n : ℕ) := g - k n
  have hq (n : ℕ) : MemWeightedH1 U.U ε (q n) (j n) :=
    ⟨hv.1.1.1.sub (hk n).1, hv.1.1.2.1.sub (hk n).2.1, hv.1.1.2.2.sub (hk n).2.2⟩
  have hlocal : Tendsto (fun n => ∫ y in O, q n y ^ 2) atTop (𝓝 0) := by
    have hscale := hsq.const_mul b.toReal
    rw [mul_zero] at hscale
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscale
      (fun _ => integral_nonneg fun _ => sq_nonneg _) fun n => ?_
    have hdom := (Measure.restrict_mono (μ := volume)
      (subset_closure : (O : Set 𝓔) ⊆ closure (O : Set 𝓔)) le_rfl).trans hle
    have hi := integral_mono_measure hdom (ae_of_all _ fun y => sq_nonneg (q n y))
      ((hq n).2.1.integrable_sq.smul_measure hb)
    simpa only [integral_smul_measure, smul_eq_mul, q, Pi.sub_apply] using hi
  have hscale := (Real.continuous_sqrt.continuousAt.tendsto.comp hlocal).const_mul C
  rw [Real.sqrt_zero, mul_zero] at hscale
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscale
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hR.eventually_ge_atTop A] with n hn
  have hsub : (W : Set 𝓔) ⊆ ball 0 (R n) \ B :=
    sdiff_subset_sdiff_left (ball_subset_ball hn)
  have he (φ : 𝓔 → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
      (hs : tsupport φ ⊆ W) : gibbsEnergy U.U ε (j n) (gradient φ) = 0 := by
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
    have hφg := hc.memLp_gradient (μ := gibbs U.U ε) (p := 2) hφ1
    have hz : EqOn φ 0 B :=
      fun y hy => image_eq_zero_of_notMem_tsupport fun h => (hs h).2 hy
    have hmem : MemWeightedH1ZeroOn U.U ε B φ (gradient φ) := by
      exact ⟨⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
        (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hφ1.contDiffOn),
        hφ.continuous.memLp_of_hasCompactSupport hc, hφg⟩, ae_of_all _ fun _ hx => hz hx⟩
    have hve := hv.2 φ (gradient φ) hmem
    change gibbsEnergy U.U ε g (gradient φ) = ∫ y in Bᶜ, φ y ∂gibbs U.U ε at hve
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => hz (notMem_compl_iff.mp hy))] at hve
    have hsplit : gibbsEnergy U.U ε (j n) (gradient φ) =
        gibbsEnergy U.U ε g (gradient φ) - gibbsEnergy U.U ε (k n) (gradient φ) := by
      simp only [j, gibbsEnergy, Pi.sub_apply, inner_sub_left]
      have hgLp : MemLp g 2 (gibbs U.U ε) := hv.1.1.2.2
      have hkLp : MemLp (k n) 2 (gibbs U.U ε) := (hk n).2.2
      rw [integral_sub (MemLp.integrable_inner_of_holderConjugate (𝕜 := ℝ) hgLp hφg)
        (MemLp.integrable_inner_of_holderConjugate (𝕜 := ℝ) hkLp hφg), mul_sub]
    rw [hsplit, hve, htest n φ hφ hc (hs.trans hsub), sub_self]
  simpa only [Function.comp_apply, q, Pi.sub_apply, Real.norm_eq_abs, Real.dist_eq,
    abs_sub_comm (w n x) (v x)] using hest (q n) (j n) (hvc.sub (hw n).1) (hq n) he

/-- The zero Dirichlet solutions on expanding perforated balls increase to the continuous
representative of the variational Poisson solution. Their weighted jets are uniformly bounded
and converge weakly along a sequence of radii tending to infinity. -/
theorem variational_poisson_bounded_exhaustion (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : IsMinimumBallTarget U B) (ε : Ioc (0 : ℝ) 1)
    (T : (EuclideanSpace ℝ (Fin d)) → ℝ)
    (g : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d)))
    (hT : IsVariationalPoisson U.U B ε T g) :
    ∃ (v : (EuclideanSpace ℝ (Fin d)) → ℝ) (R₀ C : ℝ),
      v =ᵐ[volume] T ∧ Continuous v ∧ 0 < R₀ ∧ 0 < C ∧
      B ⊆ Metric.ball (0 : (EuclideanSpace ℝ (Fin d))) R₀ ∧
      ∃ (w : ℝ → (EuclideanSpace ℝ (Fin d)) → ℝ)
        (k : ℝ → (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))),
        (∀ R ≥ R₀, IsZeroDirichletPoisson U.U (Metric.ball 0 R \ B) ε (w R) ∧
          MemWeightedH1ZeroOn U.U ε B (w R) (k R) ∧ (∀ x, 0 ≤ w R x ∧ w R x ≤ v x) ∧
          (eLpNorm (w R) 2 (gibbs U.U ε)).toReal + (eLpNorm (k R) 2 (gibbs U.U ε)).toReal ≤ C) ∧
        (∀ R S, R₀ ≤ R → R ≤ S → ∀ x, w R x ≤ w S x) ∧
        (∀ x, Tendsto (fun R => w R x) atTop (𝓝 (v x))) ∧
        ∃ (R : ℕ → ℝ) (J : ℕ → H1Jet U.U ε), StrictMono R ∧ Tendsto R atTop atTop ∧
          (∀ n, R₀ ≤ R n ∧ J n ∈ weightedH1ZeroOn U.smooth.continuous.measurable ε B ∧
            jetValue (J n) =ᵐ[volume] w (R n) ∧ jetGradient (J n) =ᵐ[volume] k (R n)) ∧
          ∀ l : H1Jet U.U ε →L[ℝ] ℝ,
            Tendsto (fun n => l (J n)) atTop (𝓝 (l (toH1Jet hT.1.1))) := by
  classical
  let μ := gibbs U.U ε
  let hU := U.smooth.continuous.measurable
  let K := toH1Jet hT.1.1
  let V := weightedH1ZeroOn hU ε B
  let : IsFiniteMeasure (gibbs U.U ε) := isFiniteMeasure_gibbs U ε
  obtain ⟨M, r, -, hr, hd, he⟩ := isMinimumBallTarget_iff.mp hB
  have hBc : IsCompact B := he.symm ▸ isCompact_closedBallUnion Subtype.val r univ
  obtain ⟨R₀, hR₀, hBnorm⟩ := hBc.isBounded.exists_pos_norm_lt
  have hBR₀ : B ⊆ ball (0 : 𝓔) R₀ := fun x hx => mem_ball_zero_iff.mpr (hBnorm x hx)
  let D (R : ℝ) : Set 𝓔 := ball 0 R \ B
  have hD (R : ℝ) (hR : R₀ ≤ R) : IsSmoothBoundedOpen (D R) := by
    change IsSmoothBoundedOpen (ball 0 R \ B)
    rw [he]
    exact isSmoothBoundedOpen_exhaustion Subtype.val r (fun i => (hr i).2) hd
      (hR₀.trans_le hR) (he ▸ hBR₀.trans (ball_subset_ball hR))
  obtain ⟨v, hva, hvc, hvB, hvs, -, hvEq⟩ := variational_poisson_exists_classical U B hB ε T g hT
  have hvaμ := (ae_eq_gibbs_iff hU ε).mpr hva
  have hvLp : MemLp v 2 μ := hT.1.1.2.1.ae_eq hvaμ.symm
  have hvNonneg : ∀ x, 0 ≤ v x := by
    have han := variational_poisson_nonneg U B hB ε T g hT
    have hav : (0 : 𝓔 → ℝ) ≤ᵐ[volume.restrict univ] v := ae_restrict_of_ae (by
      filter_upwards [hva, han] with x hx hxn
      exact hx.symm ▸ hxn)
    exact fun x => ContinuousOn.le_of_ae_le isOpen_univ continuousOn_const hvc.continuousOn
      hav x (mem_univ x)
  choose u hu using fun R : {R : ℝ // R₀ ≤ R} => exists_exhaustion_solution U ε (hD R R.property)
  let w (R : ℝ) := u ⟨max R R₀, le_max_right R R₀⟩
  let k (R : ℝ) := (D R).indicator (gradient (w R))
  have hsol (R : ℝ) (hR : R₀ ≤ R) :
      IsZeroDirichletPoisson U.U (D R) ε (w R) ∧
      ∀ φ : 𝓔 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ D R →
        gibbsEnergy U.U ε (k R) (gradient φ) = ∫ x, φ x ∂μ := by
    simpa only [w, k, max_eq_left hR] using hu ⟨R, hR⟩
  have hmemEnergy (R : ℝ) (hR : R₀ ≤ R) :
      (∀ x, 0 ≤ w R x) ∧ MemWeightedH1ZeroOn U.U ε B (w R) (k R) ∧
        gibbsEnergy U.U ε (k R) (k R) = ∫ x, w R x ∂μ := by
    have hw := (hsol R hR).1
    have hz : ∀ᵐ x ∂volume, x ∈ B → w R x = 0 :=
      ae_of_all _ fun _ hx => hw.2.1 (fun h => h.2 hx)
    obtain ⟨hn, hp⟩ :=
      zero_dirichlet_poisson_power_energy U B hB (D R) B (hD R hR) (fun _ hx => hx.2) ε
        (w R) hw hz
    obtain ⟨hm, heq, -⟩ := hp 2 le_rfl
    norm_num [k, Real.rpow_zero, Real.rpow_one] at hm heq
    have hfull : (∫ x, w R x ∂exteriorGibbs U.U ε B) = ∫ x, w R x ∂μ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx =>
        hw.2.1 (fun hy => hx hy.2)
    exact ⟨hn, hm, heq.trans hfull⟩
  have hwv (R : ℝ) (hR : R₀ ≤ R) : ∀ x, w R x ≤ v x :=
    exhaustion_solution_le U ε (hD R hR) (hsol R hR).1 hvc hvNonneg
      ((hvs.of_le (by simp)).mono fun _ hx => hx.2) (fun x hx => hvEq x hx.2)
  have hmono (R S : ℝ) (hR : R₀ ≤ R) (hRS : R ≤ S) : ∀ x, w R x ≤ w S x := by
    have hS := hR.trans hRS
    have hsub : D R ⊆ D S := sdiff_subset_sdiff_left (ball_subset_ball hRS)
    have hwS := (hsol S hS).1
    exact exhaustion_solution_le U ε (hD R hR) (hsol R hR).1 hwS.1
      (hmemEnergy S hS).1 (hwS.2.2.1.mono hsub) (fun x hx => hwS.2.2.2 x (hsub hx))
  obtain ⟨L, -, hcoerc⟩ := (gibbs_dirichlet_coercivity U).2.2 B hB
  obtain ⟨c, hc, hcoerc⟩ := hcoerc 1 zero_lt_one
  let M₀ := c * (ε : ℝ)⁻¹ * Real.exp ((L + 1) / ε)
  have hM₀ : 0 ≤ M₀ :=
    mul_nonneg (mul_nonneg hc.le (inv_nonneg.mpr ε.property.1.le)) (Real.exp_pos _).le
  let A := ∫ x, v x ∂μ
  let C := Real.sqrt (M₀ * A) + Real.sqrt (A / (ε : ℝ)) + 1
  have hC : 0 < C := by dsimp only [C]; positivity
  have hbound (R : ℝ) (hR : R₀ ≤ R) :
      (eLpNorm (w R) 2 μ).toReal + (eLpNorm (k R) 2 μ).toReal ≤ C := by
    obtain ⟨-, hm, hE⟩ := hmemEnergy R hR
    have hEbound : gibbsEnergy U.U ε (k R) (k R) ≤ A := by
      rw [hE]
      exact integral_mono (hm.1.2.1.integrable (by norm_num)) (hvLp.integrable (by norm_num))
        (hwv R hR)
    have hvalue : (eLpNorm (w R) 2 μ).toReal ≤ Real.sqrt (M₀ * A) := by
      have htest := hcoerc ε (w R) (k R) hm
      change (∫ x in Bᶜ, w R x ^ 2 ∂μ) ≤ M₀ * _ at htest
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [(hsol R hR).1.2.1 (fun hy => hx hy.2), Pi.zero_apply, zero_pow two_ne_zero])] at htest
      apply Real.le_sqrt_of_sq_le
      rw [← integral_norm_sq_eq_toReal_eLpNorm_sq hm.1.2.1.aestronglyMeasurable]
      simpa only [Real.norm_eq_abs, sq_abs] using
        htest.trans (mul_le_mul_of_nonneg_left hEbound hM₀)
    have hgrad : (eLpNorm (k R) 2 μ).toReal ≤ Real.sqrt (A / (ε : ℝ)) := by
      apply Real.le_sqrt_of_sq_le
      rw [← integral_norm_sq_eq_toReal_eLpNorm_sq hm.1.2.2.aestronglyMeasurable]
      apply (le_div_iff₀ ε.property.1).2
      rw [mul_comm]
      simpa only [gibbsEnergy, real_inner_self_eq_norm_sq] using hEbound
    exact (add_le_add hvalue hgrad).trans (le_add_of_nonneg_right zero_le_one)
  let ρ (n : ℕ) : ℝ := (n : ℝ) + R₀
  have hρmono : StrictMono ρ := fun _ _ h => add_lt_add_of_lt_of_le (Nat.cast_lt.mpr h) le_rfl
  have hρ : Tendsto ρ atTop atTop :=
    tendsto_atTop_add_const_right atTop R₀ tendsto_natCast_atTop_atTop
  have hge (n : ℕ) : R₀ ≤ ρ n := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hm (n : ℕ) := (hmemEnergy (ρ n) (hge n)).2.1
  let I (n : ℕ) : V := ⟨toH1Jet (hm n).1, toH1Jet_mem_weightedH1ZeroOn hU (hm n)⟩
  have hIval (n : ℕ) : jetValue (I n).val =ᵐ[volume] w (ρ n) :=
    jetValue_toH1Jet hU (hm n).1
  have hIgrad (n : ℕ) : jetGradient (I n).val =ᵐ[volume] k (ρ n) :=
    jetGradient_toH1Jet hU (hm n).1
  have hbounded : Bornology.IsBounded (range I) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine (TauCeti.Sobolev1JetLp.norm_le_norm_value_add_norm_gradient (I n).val).trans ?_
    simp only [Lp.norm_def]
    change (eLpNorm (jetValue (I n).val) 2 (μ.restrict (↑(⊤ : Opens 𝓔) : Set 𝓔))).toReal +
      (eLpNorm (jetGradient (I n).val) 2 (μ.restrict (↑(⊤ : Opens 𝓔) : Set 𝓔))).toReal ≤ C
    have hν := gibbs_restrict_top U.U ε
    rw [congrArg (fun m => eLpNorm (jetValue (I n).val) 2 m) hν,
      congrArg (fun m => eLpNorm (jetGradient (I n).val) 2 m) hν,
      eLpNorm_congr_ae ((ae_eq_gibbs_iff hU ε).mpr (hIval n)),
      eLpNorm_congr_ae ((ae_eq_gibbs_iff hU ε).mpr (hIgrad n))]
    exact hbound (ρ n) (hge n)
  have hclosed : IsClosed (V : Set (H1Jet U.U ε)) :=
    (poisson_energy_coercive_and_load U B hB ε).1
  let : CompleteSpace V := hclosed.completeSpace_coe
  obtain ⟨s, hs, W, hweak⟩ := hilbert_weak_subsequence I hbounded
  let R := ρ ∘ s
  let J (n : ℕ) := (I (s n)).val
  have hRt : Tendsto R atTop atTop := hρ.comp hs.tendsto_atTop
  have hweak' (l : H1Jet U.U ε →L[ℝ] ℝ) :
      Tendsto (fun n => l (J n)) atTop (𝓝 (l W.val)) := hweak (l.comp V.subtypeL)
  have htest (φ : 𝓔 → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ)
      (hsupp : tsupport φ ⊆ Bᶜ) :
      gibbsEnergy U.U ε (jetGradient W.val) (gradient φ) = ∫ x, φ x ∂μ := by
    obtain ⟨l, hl⟩ := exhaustion_energy_pairing U ε
      (hc.memLp_gradient (μ := μ) (hφ.of_le (by simp)))
    obtain ⟨A, hA⟩ := hc.isBounded.subset_ball (0 : 𝓔)
    have hev : (fun n => l (J n)) =ᶠ[atTop] fun _ => ∫ x, φ x ∂μ := by
      filter_upwards [hRt.eventually_ge_atTop A] with n hn
      have hdom : tsupport φ ⊆ D (R n) := fun x hx => ⟨ball_subset_ball hn (hA hx), hsupp hx⟩
      rw [hl, ← (hsol (R n) (hge (s n))).2 φ hφ hc hdom, gibbsEnergy, gibbsEnergy]
      congr 1
      apply integral_congr_ae
      exact ((ae_eq_gibbs_iff hU ε).mpr (hIgrad (s n))).mono
        fun x hx => congrArg (fun y => ⟪y, gradient φ x⟫) hx
    rw [← hl]
    exact tendsto_nhds_unique (hweak' l) (tendsto_const_nhds.congr' hev.symm)
  have hW := exhaustion_variational_of_compact_tests U hB ε
    (mem_weightedH1ZeroOn.mp W.property) htest
  let K' : V := ⟨K, toH1Jet_mem_weightedH1ZeroOn hU hT.1⟩
  have hK' : IsVariationalPoisson U.U B ε (jetValue K'.val) (jetGradient K'.val) := by
    refine ⟨mem_weightedH1ZeroOn.mp K'.property, fun f j hf => ?_⟩
    rw [← hT.2 f j hf, gibbsEnergy, gibbsEnergy]
    congr 1
    exact integral_congr_ae
      (((ae_eq_gibbs_iff hU ε).mpr (jetGradient_toH1Jet hU hT.1.1)).mono
        fun x hx => congrArg (fun y => ⟪y, j x⟫) hx)
  obtain ⟨Y, _, huniq⟩ := variational_poisson_existsUnique U B hB ε
  have hWK : W.val = K := congrArg Subtype.val ((huniq W hW).trans (huniq K' hK').symm)
  have hweakK (l : H1Jet U.U ε →L[ℝ] ℝ) :
      Tendsto (fun n => l (J n)) atTop (𝓝 (l K)) := hWK ▸ hweak' l
  have hsq := exhaustion_value_square_tendsto U ε (fun n => hIval (s n))
    ((jetValue_toH1Jet hU hT.1.1).trans hva.symm) hweakK
    (fun n x => ⟨(hmemEnergy (R n) (hge (s n))).1 x, hwv (R n) (hge (s n)) x⟩)
  have hTv : IsVariationalPoisson U.U B ε v g :=
    ⟨⟨⟨hT.1.1.1.congr_ae hva.symm EventuallyEq.rfl, hvLp, hT.1.1.2.2⟩,
      ae_of_all _ fun _ hx => hvB hx⟩, hT.2⟩
  have hp := exhaustion_pointwise_of_value_square U hBc.isClosed ε hvc hvB hTv hRt
    (fun n => (hsol (R n) (hge (s n))).1) (fun n => (hm (s n)).1)
    (fun n => (hsol (R n) (hge (s n))).2) hsq
  refine ⟨v, R₀, C, hva, hvc, hR₀, hC, hBR₀, w, k, ?_, hmono, ?_, R, J,
    hρmono.comp hs, hRt, fun n => ⟨hge (s n), (I (s n)).property, hIval _, hIgrad _⟩, hweakK⟩
  · intro R hR
    exact ⟨(hsol R hR).1, (hmemEnergy R hR).2.1,
      fun x => ⟨(hmemEnergy R hR).1 x, hwv R hR x⟩, hbound R hR⟩
  · intro x
    have hm' : Monotone (fun t => w t x) := by
      intro t u htu
      have hwmax (t : ℝ) : w (max t R₀) = w t := by
        simp only [w, max_assoc, max_self]
      change w t x ≤ w u x
      rw [← hwmax t, ← hwmax u]
      exact hmono _ _ (le_max_right t R₀) (max_le_max_right R₀ htu) x
    exact (tendsto_iff_tendsto_subseq_of_monotone hm' hRt).2 (hp x)

end EyringKramer.Multiwell.Analytic

end
