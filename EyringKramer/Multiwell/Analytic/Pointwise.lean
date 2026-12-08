/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.IsMinimumBallTarget
public import EyringKramer.Multiwell.Analytic.DirichletData
public import EyringKramer.Multiwell.Foundations.BallUnions
import EyringKramer.Multiwell.Analytic.BoundedDirichlet
import EyringKramer.Multiwell.Comparison.SmoothUpTo
import EyringKramer.Multiwell.Analytic.Coercivity
import EyringKramer.Multiwell.Analytic.Normalization
import EyringKramer.Multiwell.Analytic.SobolevCalculus
import EyringKramer.Multiwell.Analytic.SmoothTrace
import EyringKramer.Multiwell.Analytic.ScalarRegularity
import EyringKramer.Lib.Sobolev.Pullback
import EyringKramer.Multiwell.Analytic.RescaledEstimates
import EyringKramer.Poisson.Boundary
import EyringKramer.Poisson.Green.DefiningFunction
import EyringKramer.Poisson.Green.Topology
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import EyringKramer.Poisson.Sobolev
import EyringKramer.Poisson.Integration
import EyringKramer.Poisson.Elliptic
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.WithDensity.Compact
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Power tests, zero extension and local pointwise bounds for Gibbs subsolutions -/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped RealInnerProductSpace Laplacian Topology Distributions ENNReal

namespace EyringKramer.Multiwell.Analytic

private theorem zero_dirichlet_poisson_nonneg {d : ℕ} (U : MorsePotential d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsSmoothBoundedOpen D)
    (ε : Ioc (0 : ℝ) 1) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsZeroDirichletPoisson U.U D ε w) : ∀ x, 0 ≤ w x := by
  obtain ⟨C, hC⟩ := hD.2.1.isCompact_closure.exists_bound_of_continuousOn
    (U.smooth.continuous_gradient (by simp)).continuousOn
  intro x
  by_cases hx : x ∈ D
  · apply (Poisson.classical_minimum_principle U.dim_pos ε ε.property.1 D hD.1
      ⟨x, hx⟩ hD.2.1 (gradient U.U)
      (fun _ _ => ⟨univ, univ_mem, C,
        fun y hy => hC y (subset_closure hy.2)⟩)
      w hw.2.2.1 hw.1.continuousOn ?_).2 ?_ x hx
    · intro y hy
      have he := hw.2.2.2 y hy
      change -((ε : ℝ) * Δ w y - ⟪gradient U.U y, gradient w y⟫) = 1 at he
      linarith only [he]
    · intro y hy
      rw [hw.2.1 (show y ∉ D by simpa only [hD.1.interior_eq] using hy.2)]
      exact le_refl 0
  · rw [hw.2.1 hx]
    exact le_refl 0

private theorem zero_dirichlet_poisson_hasCompactSupport {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsSmoothBoundedOpen D) {ε : Ioc (0 : ℝ) 1}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsZeroDirichletPoisson U D ε w) :
    HasCompactSupport w := by
  apply HasCompactSupport.of_support_subset_isCompact hD.2.1.isCompact_closure
  intro x hx
  apply subset_closure
  by_contra h
  exact hx (hw.2.1 h)

private theorem zero_dirichlet_poisson_memLp {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsSmoothBoundedOpen D) {ε : Ioc (0 : ℝ) 1}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsZeroDirichletPoisson U D ε w)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasureOnCompacts μ]
    (p : ENNReal) : MemLp w p μ :=
  hw.1.memLp_of_hasCompactSupport (zero_dirichlet_poisson_hasCompactSupport hD hw)

private theorem zero_dirichlet_poisson_power_zero_on {d : ℕ}
    {F : Set (EuclideanSpace ℝ (Fin d))} {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : ∀ᵐ x ∂volume, x ∈ F → w x = 0) {α : ℝ} (hα : α ≠ 0) :
    ∀ᵐ x ∂volume, x ∈ F → w x ^ α = 0 := by
  filter_upwards [hF] with x hx hxF
  rw [hx hxF, Real.zero_rpow hα]

private theorem zero_dirichlet_poisson_power_memLp {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsSmoothBoundedOpen D) {ε : Ioc (0 : ℝ) 1}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsZeroDirichletPoisson U D ε w)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasureOnCompacts μ]
    (p : ENNReal) {α : ℝ} (hα : 0 < α) : MemLp (fun x => w x ^ α) p μ :=
  (hw.1.rpow_const (fun _ => Or.inr hα.le)).memLp_of_hasCompactSupport
    ((zero_dirichlet_poisson_hasCompactSupport hD hw).rpow_const hα.ne')

private theorem zero_dirichlet_poisson_power_gradient {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsSmoothBoundedOpen D) {ε : Ioc (0 : ℝ) 1}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsZeroDirichletPoisson U D ε w)
    {α : ℝ} (hα : 1 ≤ α) :
    EqOn (gradient (fun x => w x ^ α))
      (fun x => (α * w x ^ (α - 1)) • gradient w x) D := by
  intro x hx
  have hdiff := (hw.2.2.1.contDiffAt (hD.1.mem_nhds hx)).differentiableAt
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  simp only [gradient, (hdiff.hasFDerivAt.rpow_const (Or.inr hα)).fderiv, map_smul]

private theorem poisson_power_inner {d : ℕ} (p t : ℝ) (hp : 2 ≤ p) (ht : 0 ≤ t)
    (g : EuclideanSpace ℝ (Fin d)) :
    ⟪((p / 2) * t ^ (p / 2 - 1)) • g, ((p / 2) * t ^ (p / 2 - 1)) • g⟫ =
      p ^ 2 / (4 * (p - 1)) * ⟪g, ((p - 1) * t ^ (p - 2)) • g⟫ := by
  have hr : (t ^ (p / 2 - 1)) ^ (2 : ℕ) = t ^ (p - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
    congr 1
    ring
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  have hpm : p - 1 ≠ 0 := by linarith only [hp]
  calc
    _ = (p / 2) ^ 2 * (t ^ (p / 2 - 1)) ^ (2 : ℕ) * ⟪g, g⟫ := by ring
    _ = (p / 2) ^ 2 * t ^ (p - 2) * ⟪g, g⟫ := by rw [hr]
    _ = _ := by field_simp [hpm]; ring

private theorem poisson_power_energy_factor {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (p : ℝ) (hp : 2 ≤ p) :
    gibbsEnergy U ε
        (fun x => ((p / 2) * w x ^ (p / 2 - 1)) • g x)
        (fun x => ((p / 2) * w x ^ (p / 2 - 1)) • g x) =
      p ^ 2 / (4 * (p - 1)) *
        gibbsEnergy U ε g (fun x => ((p - 1) * w x ^ (p - 2)) • g x) := by
  unfold gibbsEnergy
  have heq := integral_congr_ae (ae_of_all (gibbs U ε) fun x =>
    poisson_power_inner p (w x) hp (hw x) (g x))
  rw [heq, integral_const_mul]
  ring

private theorem zero_dirichlet_poisson_power_load {d : ℕ}
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {D B : Set (EuclideanSpace ℝ (Fin d))}
    (hDX : D ⊆ Bᶜ) {ε : Ioc (0 : ℝ) 1}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsZeroDirichletPoisson U D ε w)
    {α : ℝ} (hα : α ≠ 0) :
    (∫ x, w x ^ α ∂exteriorGibbs U ε B) = ∫ x in D, w x ^ α ∂gibbs U ε := by
  change (∫ x in Bᶜ, w x ^ α ∂gibbs U ε) = ∫ x in D, w x ^ α ∂gibbs U ε
  calc
    _ = ∫ x, w x ^ α ∂gibbs U ε :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hw.2.1 (fun h => hx (hDX h)), Pi.zero_apply, Real.zero_rpow hα]
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [hw.2.1 hx, Pi.zero_apply, Real.zero_rpow hα]).symm

private theorem poisson_power_energy_on {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1)
    (D : Set (EuclideanSpace ℝ (Fin d))) (hD : MeasurableSet D)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) :
    gibbsEnergy U ε (D.indicator (gradient w))
        (fun x => (α * w x ^ (α - 1)) • D.indicator (gradient w) x) =
      (ε : ℝ) * ∫ x in D, ⟪gradient w x, (α * w x ^ (α - 1)) • gradient w x⟫
        ∂gibbs U ε := by
  classical
  unfold gibbsEnergy
  rw [← integral_indicator hD]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    by_cases hx : x ∈ D
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx, smul_zero, inner_zero_left]

private theorem zero_dirichlet_poisson_sobolev {d : ℕ} (U : MorsePotential d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsSmoothBoundedOpen D)
    (ε : Ioc (0 : ℝ) 1) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsZeroDirichletPoisson U.U D ε w) :
    ∃ z : TauCeti.W1p volume ⟨D, hD.1⟩ 2,
      TauCeti.W1p.value z =ᵐ[volume.restrict D] w ∧
      TauCeti.W1p.gradient z =ᵐ[volume.restrict D] gradient w ∧
      z ∈ TauCeti.w1p0Submodule volume ⟨D, hD.1⟩ 2 ∧
      ContDiffOn ℝ (⊤ : ℕ∞) w D ∧ Poisson.SmoothUpTo w D (frontier D) ∧
      Poisson.IsWeakEllipticSolution ⟨D, hD.1⟩
        (fun x => (ε : ℝ) * gibbsDensity U.U ε x) (gibbsDensity U.U ε)
        (TauCeti.W1p.value z) (TauCeti.W1p.gradient z) := by
  obtain ⟨z, hz, -, v, hvz, hv, hvup, hvbd, hveq⟩ :=
    bounded_dirichlet_exists_unique U ε ⟨D, hD.1⟩ hD 0 (fun _ => 1)
      contDiffOn_const contDiffOn_const
  have hvc : ContinuousOn v (closure D) := by
    have hvcl : ContDiffOn ℝ (⊤ : ℕ∞) v (closure D) := by
      intro x hx
      by_cases hxD : x ∈ D
      · exact (hv.contDiffAt (hD.1.mem_nhds hxD)).contDiffWithinAt
      obtain ⟨O, hO, hxO, q, hq, heq⟩ := hvup x ⟨hx, hD.1.interior_eq.symm ▸ hxD⟩
      rw [← closure_eq_self_union_frontier] at heq
      rw [← contDiffWithinAt_inter (hO.mem_nhds hxO), inter_comm]
      exact ((hq.contDiffAt (hO.mem_nhds hxO)).contDiffWithinAt :
        ContDiffWithinAt ℝ (⊤ : ℕ∞) q (O ∩ closure D) x).congr_of_mem
          heq.symm ⟨hxO, hx⟩
    exact hvcl.continuousOn
  have hbd (x) (hx : x ∈ frontier D) : w x = v x := by
    rw [hw.2.1 (show x ∉ D by simpa only [hD.1.interior_eq] using hx.2), hvbd hx]
  have heq : EqOn w v D := by
    obtain ⟨C, hC⟩ := hD.2.1.isCompact_closure.exists_bound_of_continuousOn
      (U.smooth.continuous_gradient (by simp)).continuousOn
    have hcomp (u v' : EuclideanSpace ℝ (Fin d) → ℝ)
        (hu : ContDiffOn ℝ 2 u D) (hv' : ContDiffOn ℝ 2 v' D)
        (huc : ContinuousOn u (closure D)) (hvc' : ContinuousOn v' (closure D))
        (he : ∀ x ∈ D, gibbsGenerator U.U ε v' x = gibbsGenerator U.U ε u x)
        (hb : ∀ x ∈ frontier D, u x ≤ v' x) : ∀ x ∈ D, u x ≤ v' x := by
      intro x hx
      exact classical_gibbs_comparison U.dim_pos D hD.1 ⟨x, hx⟩ hD.2.1 ε ε.property.1
        U.U u v' ⟨C, hC⟩ hu hv' huc hvc'
        (fun y hy => (he y hy).le) hb x hx
    have hgen : ∀ x ∈ D, gibbsGenerator U.U ε v x = gibbsGenerator U.U ε w x := by
      intro x hx
      have h₁ := hw.2.2.2 x hx
      have h₂ := hveq x hx
      linarith only [h₁, h₂]
    exact fun x hx => le_antisymm
      (hcomp w v hw.2.2.1 (hv.of_le (by simp)) hw.1.continuousOn hvc hgen
        (fun y hy => (hbd y hy).le) x hx)
      (hcomp v w (hv.of_le (by simp)) hw.2.2.1 hvc hw.1.continuousOn
        (fun y hy => (hgen y hy).symm) (fun y hy => (hbd y hy).symm.le) x hx)
  have hval : TauCeti.W1p.value z =ᵐ[volume.restrict D] w :=
    hvz.symm.trans (ae_restrict_of_forall_mem hD.1.measurableSet fun x hx => (heq hx).symm)
  obtain ⟨T, hT, hker, -, -⟩ := smooth_trace_zero_iff_and_extend U.dim_pos ⟨D, hD.1⟩ hD
  have hzero : T z = 0 := by
    apply Lp.ext
    filter_upwards [hT z w hw.1.continuousOn hval,
      ae_restrict_mem isClosed_frontier.measurableSet, Lp.coeFn_zero ℝ 2 _] with x hx hxD hx0
    exact (hx.trans (hw.2.1 (show x ∉ D by
      have hf : x ∈ frontier D := hxD
      simpa only [hD.1.interior_eq] using hf.2))).trans hx0.symm
  have heqcl : EqOn w v (closure D) := by
    intro x hx
    by_cases hxD : x ∈ D
    · exact heq hxD
    · exact hbd x ⟨hx, hD.1.interior_eq.symm ▸ hxD⟩
  refine ⟨z, hval, TauCeti.W1p.gradient_ae_eq_of_contDiffOn z
    (hw.2.2.1.of_le (by norm_num)) hval, ?_, hv.congr heq, ?_, ?_⟩
  · simpa only [sub_zero] using (hker z 0).mp (by simpa only [sub_zero] using hzero)
  · exact hvup.congr_closure heqcl.symm
  · simpa only [one_mul] using hz.1

/-- A classical zero-Dirichlet Poisson solution is smooth in the interior. -/
theorem IsZeroDirichletPoisson.contDiffOn_top {d : ℕ} (U : MorsePotential d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsSmoothBoundedOpen D)
    (ε : Ioc (0 : ℝ) 1) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsZeroDirichletPoisson U.U D ε w) : ContDiffOn ℝ (⊤ : ℕ∞) w D := by
  obtain ⟨_, _, _, _, hws, _, _⟩ := zero_dirichlet_poisson_sobolev U hD ε hw
  exact hws

set_option maxHeartbeats 800000 in
-- Checking the bundled Sobolev coercions and trace kernel needs a larger reduction budget.
private theorem zero_dirichlet_poisson_power_sobolev {d : ℕ} (U : MorsePotential d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsSmoothBoundedOpen D)
    (ε : Ioc (0 : ℝ) 1) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsZeroDirichletPoisson U.U D ε w) {α : ℝ} (hα : 1 ≤ α) :
    ∃ z : TauCeti.W1p0 volume ⟨D, hD.1⟩ 2,
      TauCeti.W1p.value z.val =ᵐ[volume.restrict D] (fun x => w x ^ α) ∧
      TauCeti.W1p.gradient z.val =ᵐ[volume.restrict D]
        (fun x => (α * w x ^ (α - 1)) • gradient w x) := by
  obtain ⟨z, -, hzg, -, -, -, -⟩ := zero_dirichlet_poisson_sobolev U hD ε hw
  have hwg : MemLp (gradient w) 2 (volume.restrict D) :=
    (Lp.memLp (TauCeti.W1p.gradient z)).ae_eq hzg
  have hc : Continuous (fun x => α * w x ^ (α - 1)) :=
    continuous_const.mul (hw.1.rpow_const (fun _ => Or.inr (sub_nonneg.mpr hα)))
  obtain ⟨C, hC⟩ := hD.2.1.isCompact_closure.exists_bound_of_continuousOn hc.continuousOn
  have hcoef : MemLp (fun x => α * w x ^ (α - 1)) ⊤ (volume.restrict D) :=
    memLp_top_of_bound hc.aestronglyMeasurable C
      (ae_restrict_of_forall_mem hD.1.measurableSet fun x hx => hC x (subset_closure hx))
  have hgrad : MemLp (fun x => (α * w x ^ (α - 1)) • gradient w x) 2
      (volume.restrict D) := hcoef.smul hwg
  have hp : ContDiffOn ℝ 1 (fun x => w x ^ α) D :=
    (hw.2.2.1.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).rpow_const_of_le
      (by simpa using hα)
  have heq := zero_dirichlet_poisson_power_gradient hD hw hα
  have hgrad' : MemLp (gradient (fun x => w x ^ α)) 2 (volume.restrict D) :=
    hgrad.ae_eq (ae_restrict_of_forall_mem hD.1.measurableSet fun x hx => (heq hx).symm)
  obtain ⟨q, hqv, hqg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := volume) (Omega := ⟨D, hD.1⟩) (p := 2) hp
    ((zero_dirichlet_poisson_power_memLp hD hw volume 2 (zero_lt_one.trans_le hα)).restrict D)
    hgrad'
  obtain ⟨T, hT, hker, -, -⟩ := smooth_trace_zero_iff_and_extend U.dim_pos ⟨D, hD.1⟩ hD
  have ht : T q = 0 := by
    apply Lp.ext
    filter_upwards [hT q (fun x => w x ^ α)
      (hw.1.rpow_const (fun _ => Or.inr (zero_le_one.trans hα))).continuousOn hqv,
      ae_restrict_mem isClosed_frontier.measurableSet, Lp.coeFn_zero ℝ 2 _] with x hx hxf hx0
    have hf : x ∈ frontier D := hxf
    rw [hw.2.1 (show x ∉ D by simpa only [hD.1.interior_eq] using hf.2),
      Pi.zero_apply, Real.zero_rpow (zero_lt_one.trans_le hα).ne'] at hx
    exact hx.trans hx0.symm
  have hqzero : q ∈ TauCeti.w1p0Submodule volume ⟨D, hD.1⟩ 2 := by
    simpa only [sub_zero] using (hker q 0).mp (by simpa only [sub_zero] using ht)
  exact ⟨⟨q, hqzero⟩, hqv,
    hqg.trans (ae_restrict_of_forall_mem hD.1.measurableSet fun _ hx => heq hx)⟩

private theorem zero_dirichlet_poisson_power_weighted {d : ℕ} (U : MorsePotential d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsSmoothBoundedOpen D)
    (ε : Ioc (0 : ℝ) 1) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsZeroDirichletPoisson U.U D ε w) {α : ℝ} (hα : 1 ≤ α) :
    MemWeightedH1 U.U ε (fun x => w x ^ α)
      (fun x => (α * w x ^ (α - 1)) • D.indicator (gradient w) x) := by
  classical
  let k := fun x => (α * w x ^ (α - 1)) • D.indicator (gradient w) x
  obtain ⟨q, hqv, hqg⟩ := zero_dirichlet_poisson_power_sobolev U hD ε hw hα
  obtain ⟨-, -, -, -, hext⟩ := smooth_trace_zero_iff_and_extend U.dim_pos ⟨D, hD.1⟩ hD
  obtain ⟨v, hv, hvg⟩ := hext q
  have hpind : D.indicator (fun x => w x ^ α) = fun x => w x ^ α := by
    funext x
    by_cases hx : x ∈ D
    · exact indicator_of_mem hx _
    · rw [indicator_of_notMem hx, hw.2.1 hx, Pi.zero_apply,
        Real.zero_rpow (zero_lt_one.trans_le hα).ne']
  have hvp : TauCeti.W1p.value v =ᵐ[volume] fun x => w x ^ α := by
    rw [← hpind]
    exact hv.trans ((ae_eq_restrict_iff_indicator_ae_eq hD.1.measurableSet).mp hqv)
  have hvgk : TauCeti.W1p.gradient v =ᵐ[volume] k := by
    have hi := hvg.trans ((ae_eq_restrict_iff_indicator_ae_eq hD.1.measurableSet).mp hqg)
    filter_upwards [hi] with x hx
    rw [hx]
    by_cases hxD : x ∈ D
    · simp only [k, indicator_of_mem hxD]
    · simp only [k, indicator_of_notMem hxD, smul_zero]
  have hweak : IsWeakGradient (fun x => w x ^ α) k := by
    apply Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
    refine ((TauCeti.W1p.hasWeakFDerivOn v).congr_ae ?_).congr_ae_deriv ?_
    · simpa only [Opens.coe_top, Measure.restrict_univ] using hvp
    · exact (ae_restrict_of_ae hvgk).mono fun _ hx => congrArg (innerSL ℝ) hx
  have hkvol : MemLp k 2 volume := by
    have h := (Lp.memLp (TauCeti.W1p.gradient v)).mono_measure
      (show volume ≤ volume.restrict (↑(⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _) by
        exact (Measure.restrict_univ
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))).symm.le)
    exact h.ae_eq hvgk
  obtain ⟨C, hC⟩ := hD.2.1.isCompact_closure.exists_bound_of_continuousOn
    (continuous_gibbsDensity U.smooth.continuous ε).continuousOn
  have hdom : (gibbs U.U ε).restrict D ≤ ENNReal.ofReal C • volume.restrict D := by
    rw [gibbs, restrict_withDensity hD.1.measurableSet, ← withDensity_const]
    apply withDensity_mono
    exact ae_restrict_of_forall_mem hD.1.measurableSet fun x hx =>
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hC x (subset_closure hx)))
  have hkw : MemLp (D.indicator k) 2 (gibbs U.U ε) :=
    (memLp_indicator_iff_restrict hD.1.measurableSet.nullMeasurableSet).mpr
      ((hkvol.restrict D).of_measure_le_smul ENNReal.ofReal_ne_top hdom)
  have hkind : D.indicator k = k := by
    funext x
    by_cases hx : x ∈ D
    · exact indicator_of_mem hx _
    · simp only [k, indicator_of_notMem hx, smul_zero]
  rw [hkind] at hkw
  let : IsLocallyFiniteMeasure (gibbs U.U ε) :=
    isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  exact ⟨hweak,
    zero_dirichlet_poisson_power_memLp hD hw (gibbs U.U ε) 2 (zero_lt_one.trans_le hα), hkw⟩

private theorem zero_dirichlet_poisson_power_test {d : ℕ} (U : MorsePotential d)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsSmoothBoundedOpen D)
    (ε : Ioc (0 : ℝ) 1) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw : IsZeroDirichletPoisson U.U D ε w) {α : ℝ} (hα : 1 ≤ α) :
    gibbsEnergy U.U ε (D.indicator (gradient w))
        (fun x => (α * w x ^ (α - 1)) • D.indicator (gradient w) x) =
      ∫ x in D, w x ^ α ∂gibbs U.U ε := by
  let X := EuclideanSpace ℝ (Fin d)
  let Do : Opens X := ⟨D, hD.1⟩
  let ρ := gibbsDensity U.U ε
  let a := fun x => (ε : ℝ) * ρ x
  let A : X → Matrix (Fin d) (Fin d) ℝ := fun x => a x • 1
  have hρ := continuous_gibbsDensity U.smooth.continuous ε
  have hcoeff := TauCeti.PDE.memLp_energyIntegrand_of_continuousOn (mu := volume)
    (Omega := Do) (a := A) (b := 0) (c := 0) hD.2.1.isCompact_closure
    ((continuous_const.mul hρ).smul continuous_const).continuousOn
    continuousOn_const continuousOn_const
  have hFL : MemLp ρ 2 (volume.restrict D) :=
    hρ.continuousOn.memLp_restrict_of_subset_isCompact hD.2.1.isCompact_closure
      hD.1.measurableSet subset_closure 2
  obtain ⟨z, -, hzg, -, -, -, hweak⟩ := zero_dirichlet_poisson_sobolev U hD ε hw
  obtain ⟨q, hqv, hqg⟩ := zero_dirichlet_poisson_power_sobolev U hD ε hw hα
  have htest (φ : 𝓓(Do, ℝ)) :
      TauCeti.PDE.energyFormH1 A 0 0 z (TauCeti.W1p.ofTestFunctionₗ volume Do 2 φ) =
        ∫ x in D, a x * ⟪TauCeti.W1p.gradient z x, gradient (φ : X → ℝ) x⟫ := by
    rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
    apply integral_congr_ae
    filter_upwards [TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
    rw [TauCeti.W1p.gradient_ofTestFunctionₗ, hx,
      TauCeti.PDE.matrixBilinearForm_smul_one_apply]
    rfl
  have he := ((TauCeti.PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction
    hcoeff (hFL.toLp ρ) z).mpr (fun φ => by
      rw [htest]
      refine (hweak.2 φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset).trans ?_
      apply integral_congr_ae
      filter_upwards [hFL.coeFn_toLp] with x hx
      rw [hx])) q
  rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral] at he
  have hl : (∫ x in D, TauCeti.PDE.matrixBilinearForm (A x)
      (TauCeti.W1p.gradient q.val x) (TauCeti.W1p.gradient z x)) =
      ∫ x in D, a x * ⟪gradient w x, (α * w x ^ (α - 1)) • gradient w x⟫ := by
    apply integral_congr_ae
    filter_upwards [hzg, hqg] with x hx hy
    rw [hx, hy, TauCeti.PDE.matrixBilinearForm_smul_one_apply]
    rfl
  have hr : (∫ x in D, (hFL.toLp ρ) x * TauCeti.W1p.value q.val x) =
      ∫ x in D, ρ x * w x ^ α := by
    apply integral_congr_ae
    filter_upwards [hFL.coeFn_toLp, hqv] with x hx hy
    rw [hx, hy]
  have he' := hl.symm.trans (he.trans hr)
  have hconvert (f : X → ℝ) :
      (∫ x in D, f x ∂gibbs U.U ε) = ∫ x in D, ρ x * f x := by
    rw [gibbs, restrict_withDensity hD.1.measurableSet,
      TauCeti.MeasureTheory.integral_withDensity_ofReal hρ.measurable.aemeasurable
        (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le)]
    rfl
  rw [poisson_power_energy_on U.U ε D hD.1.measurableSet w α, hconvert, hconvert]
  rw [← integral_const_mul]
  exact (integral_congr_ae (ae_of_all _ fun x => by dsimp only [a]; ring)).trans he'

/-- Nonnegative power tests for the classical zero-extension Poisson solution. -/
theorem zero_dirichlet_poisson_power_energy {d : ℕ} (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d))) (_hB : IsMinimumBallTarget U B)
    (D F : Set (EuclideanSpace ℝ (Fin d))) (hD : IsSmoothBoundedOpen D) (hDX : D ⊆ Bᶜ)
    (ε : Ioc (0 : ℝ) 1) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (hw : IsZeroDirichletPoisson U.U D ε w) (hF : ∀ᵐ x ∂volume, x ∈ F → w x = 0) :
    let g := D.indicator (gradient w)
    (∀ x, 0 ≤ w x) ∧ ∀ (p : ℝ), 2 ≤ p →
      let k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
        fun x => ((p / 2) * w x ^ (p / 2 - 1)) • g x
      MemWeightedH1ZeroOn U.U ε F (fun x => w x ^ (p / 2)) k ∧
        gibbsEnergy U.U ε k k = p ^ 2 / (4 * (p - 1)) *
          (∫ x, w x ^ (p - 1) ∂exteriorGibbs U.U ε B) ∧
        gibbsEnergy U.U ε k k ≤ p ^ 2 / (4 * (p - 1)) *
          (eLpNorm w (ENNReal.ofReal p) (exteriorGibbs U.U ε B)).toReal ^ (p - 1) *
            (exteriorGibbs U.U ε B univ).toReal ^ (1 / p) := by
  have hn := zero_dirichlet_poisson_nonneg U hD ε hw
  refine ⟨hn, fun p hp => ?_⟩
  dsimp only
  have hpa : 1 ≤ p - 1 := by linarith only [hp]
  have hph : 1 ≤ p / 2 := by linarith only [hp]
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have ht := zero_dirichlet_poisson_power_test U hD ε hw hpa
  rw [show p - 1 - 1 = p - 2 by ring] at ht
  have he : gibbsEnergy U.U ε
      (fun x => ((p / 2) * w x ^ (p / 2 - 1)) • D.indicator (gradient w) x)
      (fun x => ((p / 2) * w x ^ (p / 2 - 1)) • D.indicator (gradient w) x) =
      p ^ 2 / (4 * (p - 1)) * (∫ x, w x ^ (p - 1) ∂exteriorGibbs U.U ε B) := by
    rw [poisson_power_energy_factor U.U ε w hn (D.indicator (gradient w)) p hp, ht,
      zero_dirichlet_poisson_power_load hDX hw (zero_lt_one.trans_le hpa).ne']
  refine ⟨⟨zero_dirichlet_poisson_power_weighted U hD ε hw hph,
    zero_dirichlet_poisson_power_zero_on hF (div_pos hp0 (by norm_num)).ne'⟩, he, ?_⟩
  -- Dominate the Gibbs density by the integrable isotropic Gaussian from quadratic growth.
  obtain ⟨a, ha, b, hb⟩ := U.quadratic_lower
  have hgaussian := (Poisson.isotropic_gaussian_integrable (d := d)
    (a / ε) (div_pos ha ε.property.1)).const_mul (Real.exp (b / ε))
  have hρ := continuous_gibbsDensity U.smooth.continuous ε
  have hnonneg : 0 ≤ᵐ[volume] gibbsDensity U.U ε :=
    ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le
  have hint : Integrable (gibbsDensity U.U ε) volume := by
    refine hgaussian.mono_nonneg hρ.aestronglyMeasurable hnonneg ?_
    refine ae_of_all _ fun x => ?_
    rw [gibbsDensity, ← Real.exp_add, Real.exp_le_exp]
    calc
      -U.U x / ε ≤ -(a * ‖x‖ ^ 2 - b) / ε :=
        div_le_div_of_nonneg_right (neg_le_neg (hb x)) ε.property.1.le
      _ = b / ε + -(a / ε) * ‖x‖ ^ 2 := by ring
  have hmass : gibbs U.U ε univ < ⊤ := by
    rw [gibbs, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal hnonneg).1 hint.hasFiniteIntegral
  let : IsFiniteMeasure (gibbs U.U ε) := ⟨hmass⟩
  let : IsFiniteMeasure (exteriorGibbs U.U ε B) := by
    change IsFiniteMeasure ((gibbs U.U ε).restrict Bᶜ)
    infer_instance
  have hwLp := zero_dirichlet_poisson_memLp hD hw (exteriorGibbs U.U ε B) (ENNReal.ofReal p)
  have hh := (holder_powers_and_l2_on_ball (d := d) p hp).1
    (exteriorGibbs U.U ε B) w (ae_of_all _ hn) hwLp
  have hc : 0 ≤ p ^ 2 / (4 * (p - 1)) :=
    div_nonneg (sq_nonneg p) (mul_nonneg (by norm_num) (by linarith only [hp]))
  rw [he]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh hc

/-- A domain-independent exterior Gibbs `Lᵖ` bound for the bounded Dirichlet Poisson solution. -/
theorem zero_dirichlet_poisson_lp_le {d : ℕ} (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : IsMinimumBallTarget U B)
    (F : Set (EuclideanSpace ℝ (Fin d)))
    (hF : ∃ (M : Finset (EuclideanSpace ℝ (Fin d))) (r : ↥M → ℝ),
      (∀ m, 0 < r m) ∧
      (Pairwise fun m n : ↥M => Disjoint (Metric.ball m.val (r m)) (Metric.ball n.val (r n))) ∧
      F = closedBallUnion Subtype.val r univ)
    (J : ℝ) (hJ : 0 ≤ J) (hpath : HasHeightIncrement U.U F J)
    (p : ℝ) (hp : 2 ≤ p) (η : ℝ) (hη : 0 < η) :
    ∃ C > 0, ∀ (D : Set (EuclideanSpace ℝ (Fin d))), IsSmoothBoundedOpen D → D ⊆ Bᶜ →
      ∀ (ε : Ioc (0 : ℝ) 1) (w : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        IsZeroDirichletPoisson U.U D ε w → MemWeightedH1ZeroOn U.U ε F w g →
        (eLpNorm w (ENNReal.ofReal p) (exteriorGibbs U.U ε B)).toReal ≤
          C * (ε : ℝ)⁻¹ * Real.exp ((J + η - sInf (U.U '' Bᶜ) / p) / ε) := by
  obtain ⟨Ccoer, hCcoer, hcoer⟩ := (gibbs_dirichlet_coercivity U).1 F J hF hJ hpath η hη
  let b := sInf (U.U '' Bᶜ)
  let Cmass := max 1 (Real.exp b * ∫ x, Real.exp (-U.U x))
  let A := p ^ 2 / (4 * (p - 1))
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hpm : 0 < p - 1 := by linarith only [hp]
  have hA : 0 < A := div_pos (sq_pos_of_pos hp0) (mul_pos (by norm_num) hpm)
  have hCmass : 0 < Cmass := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨Ccoer * A * Cmass ^ (1 / p),
    mul_pos (mul_pos hCcoer hA) (Real.rpow_pos_of_pos hCmass _), ?_⟩
  intro D hD hDX ε w g hw hz
  let μ := exteriorGibbs U.U ε B
  let N := (eLpNorm w (ENNReal.ofReal p) μ).toReal
  have hε := ε.property.1
  change N ≤ Ccoer * A * Cmass ^ (1 / p) * (ε : ℝ)⁻¹ * Real.exp ((J + η - b / p) / ε)
  have hN : 0 ≤ N := ENNReal.toReal_nonneg
  rcases hN.eq_or_lt with hzero | hNpos
  · rw [← hzero]
    positivity
  obtain ⟨hn, hpower⟩ := zero_dirichlet_poisson_power_energy U B hB D F hD hDX ε w hw hz.2
  let k := fun x => ((p / 2) * w x ^ (p / 2 - 1)) • D.indicator (gradient w) x
  obtain ⟨hk, -, henergy⟩ := hpower p hp
  change MemWeightedH1ZeroOn U.U ε F (fun x => w x ^ (p / 2)) k at hk
  change gibbsEnergy U.U ε k k ≤ A * N ^ (p - 1) * (μ univ).toReal ^ (1 / p) at henergy
  have hmass : μ univ ≤ ENNReal.ofReal (Cmass * Real.exp (-b / ε)) :=
    (exterior_gibbs_mass_le U B hB ε).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))
  let : IsFiniteMeasure μ := ⟨lt_of_le_of_lt hmass ENNReal.ofReal_lt_top⟩
  have hmassRoot :
      (μ univ).toReal ^ (1 / p) ≤ Cmass ^ (1 / p) * Real.exp (-b / ε * (1 / p)) := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
    rw [ENNReal.toReal_ofReal (mul_nonneg hCmass.le (Real.exp_pos _).le)] at h
    rw [Real.exp_mul, ← Real.mul_rpow hCmass.le (Real.exp_pos _).le]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg h (one_div_nonneg.mpr hp0.le)
  have hwLp := zero_dirichlet_poisson_memLp hD hw μ (ENNReal.ofReal p)
  have hmoment : N ^ p = ∫ x, w x ^ p ∂μ := by
    have h := congrArg ENNReal.toReal (hwLp.eLpNorm_rpow_eq_ofReal_integral hp0 (ae_of_all μ hn))
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal
      (integral_nonneg fun x => Real.rpow_nonneg (hn x) _)] at h
    exact h
  have hexterior : (∫ x, w x ^ p ∂exteriorGibbs U.U ε F) = ∫ x, w x ^ p ∂μ := by
    change (∫ x in Fᶜ, w x ^ p ∂gibbs U.U ε) = ∫ x in Bᶜ, w x ^ p ∂gibbs U.U ε
    calc
      _ = ∫ x, w x ^ p ∂gibbs U.U ε := by
        apply setIntegral_eq_integral_of_ae_compl_eq_zero
        filter_upwards [gibbs_absolutelyContinuous U.U ε hz.2] with x hx hxF
        rw [hx (not_not.mp hxF), Real.zero_rpow hp0.ne']
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hw.2.1 (fun h => hx (hDX h)), Pi.zero_apply, Real.zero_rpow hp0.ne']).symm
  have hleft : (∫ x, (w x ^ (p / 2)) ^ (2 : ℕ) ∂exteriorGibbs U.U ε F) = N ^ p := by
    rw [hmoment, ← hexterior]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change (w x ^ (p / 2)) ^ (2 : ℕ) = w x ^ p
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hn x)]
    rw [show p / 2 * ((2 : ℕ) : ℝ) = p by norm_num [div_mul_cancel₀]]
  have hcoerc := hcoer ε (fun x => w x ^ (p / 2)) k hk
  rw [hleft] at hcoerc
  calc
    N = N ^ 1 := (Real.rpow_one N).symm
    _ ≤ Ccoer * A * Cmass ^ (1 / p) * (ε : ℝ)⁻¹ * Real.exp ((J + η - b / p) / ε) := by
      apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hNpos (p - 1))
      rw [← Real.rpow_add hNpos, show 1 + (p - 1) = p by ring]
      calc
        N ^ p ≤ Ccoer * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) *
            (A * N ^ (p - 1) * (μ univ).toReal ^ (1 / p)) :=
          hcoerc.trans (mul_le_mul_of_nonneg_left henergy (by positivity))
        _ ≤ Ccoer * (ε : ℝ)⁻¹ * Real.exp ((J + η) / ε) *
            (A * N ^ (p - 1) * (Cmass ^ (1 / p) * Real.exp (-b / ε * (1 / p)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmassRoot (by positivity))
            (by positivity)
        _ = _ := by
          rw [show (J + η - b / p) / (ε : ℝ) =
            (J + η) / (ε : ℝ) + -b / (ε : ℝ) * (1 / p) by ring, Real.exp_add]
          ring

-- At a zero boundary value, nonnegativity gives a constrained minimum on the closure.
-- The negative normalized defining gradient belongs to the positive tangent cone.
private theorem zero_dirichlet_poisson_normal {d : ℕ} (hd : 1 ≤ d)
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hD : IsSmoothBoundedOpen D) {ε : Ioc (0 : ℝ) 1}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : IsZeroDirichletPoisson U D ε w)
    (hn : ∀ x, 0 ≤ w x) :
    ∃ ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      Poisson.IsOutwardNormal (closure D) ν ∧
      ∀ p ∈ frontier D, ⟪gradientWithin w (closure D) p, ν p⟫ ≤ 0 := by
  have hC1 : Poisson.HasC1Boundary D := by
    refine ⟨hD.1, hD.2.1, fun p hp => ?_⟩
    obtain ⟨O, hO, hpO, f, hf, hgrad, hside⟩ := hD.2.2 p hp
    exact ⟨O, hO, hpO, f, (hf.of_le (by simp)).contDiffOn, hgrad, hside⟩
  obtain ⟨ν, hν⟩ := hC1.exists_outwardNormal
  have hm : d = d - 1 + 1 := by omega
  have hfront := (Poisson.Green.HasC1Boundary.isGraphDomain hC1 hm).frontier_closure
  refine ⟨ν, hν, fun p hp => ?_⟩
  have hpK : p ∈ frontier (closure D) := hfront.symm ▸ hp
  obtain ⟨O, hO, hpO, f, hf, hgrad, hside, hνp⟩ := hν p hpK
  have hfp : f p = 0 := by
    apply le_antisymm ((hside p hpO).mp (frontier_subset_closure hp))
    apply le_of_not_gt
    intro hneg
    apply hpK.2
    apply mem_interior_iff_mem_nhds.mpr
    have hnear := (hf.contDiffAt (hO.mem_nhds hpO)).continuousAt.eventually
      (eventually_lt_nhds hneg)
    filter_upwards [hO.mem_nhds hpO, hnear] with x hxO hxf
    exact (hside x hxO).mpr hxf.le
  have hfd := (hf.contDiffAt (hO.mem_nhds hpO)).differentiableAt one_ne_zero
  have hdneg : fderiv ℝ f p (-ν p) < 0 := by
    rw [← inner_gradient_left, inner_neg_right, hνp,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact neg_lt_zero.mpr (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hgrad))
      (sq_pos_of_pos (norm_pos_iff.mpr hgrad)))
  have hcone : -ν p ∈ posTangentConeAt (closure D) p := by
    apply mem_posTangentConeAt_of_frequently_mem
    have hc : Continuous (fun t : ℝ => p + t • (-ν p)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hline : Tendsto (fun t : ℝ => p + t • (-ν p)) (𝓝[>] 0) (𝓝 p) := by
      simpa only [zero_smul, add_zero] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hneg := (hfd.hasFDerivAt.hasLineDerivAt (-ν p)).tendsto_slope_zero_right.eventually
      (eventually_lt_nhds hdneg)
    apply Filter.Eventually.frequently
    filter_upwards [hline.eventually (hO.mem_nhds hpO), hneg,
      self_mem_nhdsWithin] with t htO htneg (ht : 0 < t)
    apply (hside _ htO).mpr
    rw [hfp, sub_zero] at htneg
    exact ((smul_neg_iff_of_pos_left (inv_pos.mpr ht)).mp htneg).le
  have hmin : IsLocalMinOn w (closure D) p := by
    apply IsMinOn.isLocalMinOn
    intro x _
    rw [hw.2.1 (show p ∉ D by simpa only [hD.1.interior_eq] using hp.2)]
    exact hn x
  have hsign := hmin.fderivWithin_nonneg hcone
  rw [map_neg] at hsign
  rw [inner_gradientWithin_left]
  exact neg_nonneg.mp hsign

/-- The nonnegative Dirichlet solution, extended by zero, is a global weak subsolution. -/
theorem zero_dirichlet_poisson_weak_le {d : ℕ} (U : MorsePotential d)
    (D : Set (EuclideanSpace ℝ (Fin d))) (hD : IsSmoothBoundedOpen D)
    (ε : Ioc (0 : ℝ) 1) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (hw : IsZeroDirichletPoisson U.U D ε w) (hn : ∀ x, 0 ≤ w x) :
    let g := D.indicator (gradient w)
    IsWeakGradient w g ∧ ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
        gibbsEnergy U.U ε g (gradient φ) ≤ ∫ x, φ x ∂gibbs U.U ε := by
  classical
  dsimp only
  refine ⟨?_, ?_⟩
  · simpa only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one, one_smul] using
      (zero_dirichlet_poisson_power_weighted U hD ε hw (le_refl (1 : ℝ))).1
  · intro φ hφ hc hnφ
    obtain ⟨-, -, -, -, hws, hwbd, -⟩ := zero_dirichlet_poisson_sobolev U hD ε hw
    obtain ⟨ν, hν, hsign⟩ := zero_dirichlet_poisson_normal U.dim_pos hD hw hn
    have hφbd : Poisson.SmoothUpTo φ D (frontier D) :=
      fun p _ => ⟨univ, isOpen_univ, mem_univ p, φ, hφ.contDiffOn, fun _ _ => rfl⟩
    have hgreen := (gibbs_green_identity U.U U.smooth U.dim_pos ε D hD ν hν w φ
      hws hwbd hφ.contDiffOn hφbd).1
    have hg (f : EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)}
        (hx : x ∈ D) : gradientWithin f (closure D) x = gradient f x := by
      rw [gradientWithin, gradient, fderivWithin_of_mem_nhds
        (mem_of_superset (hD.1.mem_nhds hx) subset_closure)]
    have he : gibbsEnergy U.U ε (D.indicator (gradient w)) (gradient φ) =
        gibbsEnergyOn U.U ε D (fun x => gradientWithin w (closure D) x)
          (fun x => gradientWithin φ (closure D) x) := by
      unfold gibbsEnergy gibbsEnergyOn
      congr 1
      rw [← integral_indicator hD.1.measurableSet]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        by_cases hx : x ∈ D
        · simp only [indicator_of_mem hx, hg w hx, hg φ hx]
        · simp only [indicator_of_notMem hx, inner_zero_left]
    have hload : -(∫ x in D, φ x * gibbsGenerator U.U ε w x ∂gibbs U.U ε) =
        ∫ x in D, φ x ∂gibbs U.U ε := by
      rw [← integral_neg]
      apply setIntegral_congr_fun hD.1.measurableSet
      intro x hx
      have hgen : gibbsGenerator U.U ε w x = -1 := by
        linarith only [hw.2.2.2 x hx]
      simp only [hgen, mul_neg, mul_one, neg_neg]
    have hflux : (∫ x in frontier D,
        φ x * ((ε : ℝ) * gibbsDensity U.U ε x) *
          ⟪gradientWithin w (closure D) x, ν x⟫ ∂μHE[d - 1]) ≤ 0 := by
      apply setIntegral_nonpos_of_ae_restrict
      exact ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun x hx =>
        mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (hnφ x) (mul_nonneg ε.property.1.le (gibbsDensity_pos U.U ε x).le))
          (hsign x hx)
    let : IsLocallyFiniteMeasure (gibbs U.U ε) :=
      isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
    calc
      gibbsEnergy U.U ε (D.indicator (gradient w)) (gradient φ) = _ := he.trans hgreen
      _ ≤ ∫ x in D, φ x ∂gibbs U.U ε := by rw [hload]; exact add_le_of_nonpos_right hflux
      _ ≤ ∫ x, φ x ∂gibbs U.U ε :=
        setIntegral_le_integral (hφ.continuous.integrable_of_hasCompactSupport hc)
          (ae_of_all _ hnφ)

/-- The affine pullback on a radius-two ball has the expected Gibbs `Lᵖ` bound.
Tau Ceti supplies dilation scaling; the density comparison supplies the Gibbs factor. -/
private theorem rescaled_gibbs_lp_le {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1)
    (B W : Set (EuclideanSpace ℝ (Fin d))) (hW : MeasurableSet W)
    (U_P : ℝ) (hUP : ∀ x ∈ W, U x ≤ U_P)
    (p : ℝ) (hp : 0 < p) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (hw : Continuous w) (hz : EqOn w 0 B)
    (hwp : MemLp w (ENNReal.ofReal p) (exteriorGibbs U ε B))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hsub : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2,
      x₀ + (ε : ℝ) • y ∈ W) :
    MemLp (fun y => w (x₀ + (ε : ℝ) • y)) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)) ∧
      (eLpNorm (fun y => w (x₀ + (ε : ℝ) • y)) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2))).toReal ≤
        (ε : ℝ) ^ (-(d : ℝ) / p) * Real.exp (U_P / (p * ε)) *
          (eLpNorm w (ENNReal.ofReal p) (exteriorGibbs U ε B)).toReal := by
  let a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y => x₀ + (ε : ℝ) • y
  let k : ℝ≥0∞ := ENNReal.ofReal (Real.exp (U_P / ε))
  have hweight : volume.restrict W ≤ k • gibbs U ε := by
    rw [← withDensity_indicator_one hW, gibbs_eq_withDensity,
      ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_mono
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ W
      · simp only [indicator_of_mem hx, Pi.one_apply, Pi.smul_apply, smul_eq_mul]
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), gibbsDensity, ← Real.exp_add]
        apply ENNReal.one_le_ofReal.mpr
        apply Real.one_le_exp_iff.mpr
        rw [neg_div, ← sub_eq_add_neg, ← sub_div]
        exact div_nonneg (sub_nonneg.mpr (hUP x hx)) ε.property.1.le
      · simp only [indicator_of_notMem hx]
        exact bot_le
  have hs : Function.support w ⊆ Bᶜ := by
    intro x hx hxB
    exact hx (hz hxB)
  have hn : eLpNorm w (ENNReal.ofReal p) (gibbs U ε) =
      eLpNorm w (ENNReal.ofReal p) (exteriorGibbs U ε B) :=
    (eLpNorm_restrict_eq_of_support_subset hw.aestronglyMeasurable hs).symm
  have hwa : MemLp w (ENNReal.ofReal p) (gibbs U ε) :=
    by rw [memLp_iff, hn]; exact hwp
  have hwW := hwa.of_measure_le_smul ENNReal.ofReal_ne_top hweight
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z => x₀ + z
  have hmp : MeasurePreserving T volume volume := measurePreserving_add_left volume x₀
  have hT : MeasurableEmbedding T := (Homeomorph.addLeft x₀).measurableEmbedding
  have hsub' : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2 ⊆
      ((ε : ℝ) • ·) ⁻¹' (T ⁻¹' W) := fun y hy => hsub y hy
  have hscale : eLpNorm (fun y => w (a y)) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)) ≤
      ENNReal.ofReal ((ε : ℝ) ^ ((d : ℝ) / p))⁻¹ *
        eLpNorm w (ENNReal.ofReal p) (volume.restrict W) := by
    calc
      _ ≤ eLpNorm (fun z => w (T ((ε : ℝ) • z))) (ENNReal.ofReal p)
          (volume.restrict (((ε : ℝ) • ·) ⁻¹' (T ⁻¹' W))) :=
        eLpNorm_mono_measure _ (Measure.restrict_mono hsub' le_rfl)
      _ = _ := by
        have hdilate := Measure.eLpNorm_comp_smul_restrict_preimage volume
          (fun z => w (T z)) ε.property.1.ne' (ENNReal.ofReal p) (T ⁻¹' W)
        rw [finrank_euclideanSpace, Fintype.card_fin, abs_of_pos ε.property.1,
          ENNReal.toReal_ofReal hp.le] at hdilate
        have htrans : eLpNorm (fun z => w (T z)) (ENNReal.ofReal p)
            (volume.restrict (T ⁻¹' W)) =
            eLpNorm w (ENNReal.ofReal p) (volume.restrict W) :=
          hmp.eLpNorm_comp_restrict_preimage hT w (ENNReal.ofReal p) W
        exact hdilate.trans (congrArg (_ * ·) htrans)
  have hfac : ENNReal.ofReal ((ε : ℝ) ^ ((d : ℝ) / p))⁻¹ ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have hmem : MemLp (fun y => w (a y)) (ENNReal.ofReal p)
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2)) :=
    lt_of_le_of_lt hscale (ENNReal.mul_lt_top hfac.lt_top hwW.eLpNorm_lt_top)
  refine ⟨hmem, ?_⟩
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hfac hwW.eLpNorm_ne_top) hscale
  have hweight_norm := eLpNorm_le_of_measure_le_smul (f := w) (p := ENNReal.ofReal p)
    hweight
  have hweight_real := ENNReal.toReal_mono
    (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
      hwa.eLpNorm_ne_top) hweight_norm
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.rpow_nonneg ε.property.1.le _)),
    ← Real.rpow_neg ε.property.1.le, ← neg_div] at hreal
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_div,
    ENNReal.toReal_one, ENNReal.toReal_ofReal hp.le, hn] at hweight_real
  have hk : k.toReal ^ (1 / p) = Real.exp (U_P / (p * ε)) := by
    rw [show k.toReal = Real.exp (U_P / ε) from
      ENNReal.toReal_ofReal (Real.exp_nonneg _), ← Real.exp_mul]
    congr 1
    ring
  rw [hk] at hweight_real
  exact hreal.trans (by
    calc
      _ ≤ (ε : ℝ) ^ (-(d : ℝ) / p) *
          (Real.exp (U_P / (p * ε)) *
            (eLpNorm w (ENNReal.ofReal p) (exteriorGibbs U ε B)).toReal) :=
        mul_le_mul_of_nonneg_left hweight_real (Real.rpow_nonneg ε.property.1.le _)
      _ = _ := (mul_assoc _ _ _).symm)

/-- Dividing the nonnegative test by the Gibbs density removes the weight. -/
private theorem gibbs_subsolution_unweighted {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (ε : Ioc (0 : ℝ) 1) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hw : MemWeightedH1 U ε w g)
    (hweak : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
        gibbsEnergy U ε g (gradient φ) ≤ ∫ x, φ x ∂gibbs U ε)
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hc : HasCompactSupport ψ) (hn : ∀ x, 0 ≤ ψ x) :
    (ε : ℝ) * (∫ x, ⟪g x, gradient ψ x⟫) +
      (∫ x, ⟪gradient U x, g x⟫ * ψ x) ≤ ∫ x, ψ x := by
  let r : EuclideanSpace ℝ (Fin d) → ℝ := fun x => Real.exp (U x / ε)
  have hr : ContDiff ℝ (⊤ : ℕ∞) r := (hU.div_const _).exp
  have hcancel (x : EuclideanSpace ℝ (Fin d)) : gibbsDensity U ε x * r x = 1 := by
    change Real.exp (-U x / ε) * Real.exp (U x / ε) = 1
    rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  have hgr (x : EuclideanSpace ℝ (Fin d)) :
      gradient r x = (r x / ε) • gradient U x := by
    have hd : HasFDerivAt r (r x • ((ε : ℝ)⁻¹ • fderiv ℝ U x)) x := by
      simpa only [r, div_eq_mul_inv] using
        ((hU.differentiable (by simp) x).hasFDerivAt.mul_const (ε : ℝ)⁻¹).exp
    apply (InnerProductSpace.toDual ℝ _).injective
    simp only [toDual_gradient, map_smul]
    rw [hd.fderiv, smul_smul, div_eq_mul_inv]
  have htest := hweak (fun x => ψ x * r x) (hψ.mul hr) (hc.mul_right)
    (fun x => mul_nonneg (hn x) (Real.exp_nonneg _))
  rw [gibbsEnergy, gibbs_eq_withDensity,
    TauCeti.MeasureTheory.integral_withDensity_ofReal
      (continuous_gibbsDensity hU.continuous ε).measurable.aemeasurable
      (ae_of_all _ fun x => (gibbsDensity_pos U ε x).le),
    TauCeti.MeasureTheory.integral_withDensity_ofReal
      (continuous_gibbsDensity hU.continuous ε).measurable.aemeasurable
      (ae_of_all _ fun x => (gibbsDensity_pos U ε x).le)] at htest
  have hleft : (∫ x, gibbsDensity U ε x • ⟪g x, gradient (fun y => ψ y * r y) x⟫) =
      (∫ x, ⟪g x, gradient ψ x⟫) +
        (ε : ℝ)⁻¹ * (∫ x, ⟪gradient U x, g x⟫ * ψ x) := by
    have hpoint (x : EuclideanSpace ℝ (Fin d)) :
        gibbsDensity U ε x • ⟪g x, gradient (fun y => ψ y * r y) x⟫ =
          ⟪g x, gradient ψ x⟫ + (ε : ℝ)⁻¹ * (⟪gradient U x, g x⟫ * ψ x) := by
      rw [TauCeti.gradient_fun_mul (hψ.differentiable (by simp) x)
        (hr.differentiable (by simp) x), hgr]
      simp only [RCLike.conj_to_real, inner_add_right, real_inner_smul_right, smul_eq_mul]
      calc
        _ = (gibbsDensity U ε x * r x) *
            (⟪g x, gradient ψ x⟫ + (ε : ℝ)⁻¹ * (⟪g x, gradient U x⟫ * ψ x)) := by ring
        _ = _ := by rw [hcancel, one_mul, real_inner_comm (g x) (gradient U x)]
    simp_rw [hpoint]
    have hi₁ : Integrable (fun x => ⟪g x, gradient ψ x⟫) := by
      simpa only [real_inner_comm] using
        (hw.1.2.1.locallyIntegrableOn univ).integrable_inner_left_of_hasCompactSupport (𝕜 := ℝ)
          (hψ.continuous_gradient (by simp)).continuousOn hc.gradient (subset_univ _)
    have hi₂ : Integrable (fun x => ⟪gradient U x, g x⟫ * ψ x) := by
      simpa only [Pi.smul_apply', real_inner_smul_left, mul_comm] using
        (hw.1.2.1.locallyIntegrableOn univ).integrable_inner_left_of_hasCompactSupport (𝕜 := ℝ)
          (hψ.continuous.smul (hU.continuous_gradient (by simp))).continuousOn
          hc.smul_right (subset_univ _)
    rw [integral_add hi₁ (hi₂.const_mul _), integral_const_mul]
  have hright : (∫ x, gibbsDensity U ε x • (ψ x * r x)) = ∫ x, ψ x := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change gibbsDensity U ε x * (ψ x * r x) = ψ x
      rw [mul_left_comm, hcancel, mul_one]
  rw [hleft, hright] at htest
  convert htest using 1
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ε.property.1.ne', one_mul]

/-- The scale-noise affine pullback has weak gradient `ε • g` on the fixed ball. -/
private theorem rescaled_mem_h1_loc {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : Continuous U)
    (ε : Ioc (0 : ℝ) 1) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hw : MemWeightedH1 U ε w g) (x₀ : EuclideanSpace ℝ (Fin d)) :
    Poisson.MemH1LocOn
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2, Metric.isOpen_ball⟩
      (fun y => w (x₀ + (ε : ℝ) • y)) (fun y => (ε : ℝ) • g (x₀ + (ε : ℝ) • y)) := by
  let a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y => x₀ + (ε : ℝ) • y
  let e : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (ε : ℝ) ε.property.1.ne')
  have hd (y : EuclideanSpace ℝ (Fin d)) : HasFDerivAt a (e : _ →L[ℝ] _) y :=
    e.hasFDerivAt.const_add x₀
  have ha : ContDiff ℝ 1 a := contDiff_const.add (contDiff_id.const_smul _)
  have hlocal {F : Type} [NormedAddCommGroup F] {f : EuclideanSpace ℝ (Fin d) → F}
      (hf : MemLp f 2 (gibbs U ε)) (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) :
      MemLp f 2 (volume.restrict K) := by
    obtain ⟨c, hc, hle⟩ := Measure.exists_restrict_le_smul_withDensity_ofReal volume hK
      (continuous_gibbsDensity hU ε).continuousOn (fun y _ => gibbsDensity_pos U ε y)
    exact hf.of_measure_le_smul hc hle
  let Ω := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2
  have hΩ : IsOpen Ω := Metric.isOpen_ball
  have hΩc : IsCompact (closure Ω) :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 2).of_isClosed_subset
      isClosed_closure (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  have hp := hw.1.memH1On_comp (ContinuousLinearEquiv.refl ℝ _) (hlocal hw.2.1)
    (hlocal hw.2.2) isOpen_univ hΩ hΩc (subset_univ _) ha.contDiffOn (fun y _ => ⟨e, hd y⟩)
  have hgrad (y : EuclideanSpace ℝ (Fin d)) :
      (innerSL ℝ (g (a y))).comp (fderiv ℝ a y) =
        innerSL ℝ ((ε : ℝ) • g (a y)) := by
    rw [(hd y).fderiv]
    ext v
    change ⟪g (a y), (ε : ℝ) • v⟫ = ⟪(ε : ℝ) • g (a y), v⟫
    rw [real_inner_smul_left, real_inner_smul_right]
  simp_rw [hgrad] at hp
  let dual := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
  have hg := dual.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hp.2.2
  refine ⟨(hasWeakDifferentialOn_iff_hasWeakFDerivOn hΩ).mp hp.1, fun K _ hK => ?_⟩
  have hμ := Measure.restrict_mono hK (le_refl (volume : Measure (EuclideanSpace ℝ (Fin d))))
  refine ⟨hp.2.1.mono_measure hμ, ?_⟩
  convert hg.mono_measure hμ using 1
  funext y
  exact (dual.symm_apply_apply ((ε : ℝ) • g (a y))).symm

/-- Rescaling the global Gibbs subsolution gives unit diffusion and forcing `ε`. -/
private theorem gibbs_subsolution_rescaled {d : ℕ}
    (U : EuclideanSpace ℝ (Fin d) → ℝ) (hU : ContDiff ℝ (⊤ : ℕ∞) U)
    (ε : Ioc (0 : ℝ) 1) (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hw : MemWeightedH1 U ε w g)
    (hweak : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
        gibbsEnergy U ε g (gradient φ) ≤ ∫ x, φ x ∂gibbs U ε)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsWeakDriftSubsolution
      ⟨Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2, Metric.isOpen_ball⟩
      (fun y => gradient U (x₀ + (ε : ℝ) • y)) (fun _ => (ε : ℝ))
      (fun y => w (x₀ + (ε : ℝ) • y)) (fun y => (ε : ℝ) • g (x₀ + (ε : ℝ) • y)) := by
  refine ⟨rescaled_mem_h1_loc U hU.continuous ε w g hw x₀, ?_⟩
  intro φ hφ hc hs hn
  let a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y => x₀ + (ε : ℝ) • y
  let b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x => (ε : ℝ)⁻¹ • (x - x₀)
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := φ ∘ b
  have hba (y : EuclideanSpace ℝ (Fin d)) : b (a y) = y := by
    dsimp only [a, b]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ε.property.1.ne', one_smul]
  have hab (x : EuclideanSpace ℝ (Fin d)) : a (b x) = x := by
    dsimp only [a, b]
    rw [smul_smul, mul_inv_cancel₀ ε.property.1.ne', one_smul, add_sub_cancel]
  have hψ : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    hφ.comp ((contDiff_id.sub contDiff_const).const_smul _)
  have hψc : HasCompactSupport ψ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hc.image (show Continuous a by dsimp only [a]; fun_prop))
    intro x hx
    exact ⟨b x, subset_tsupport φ hx, hab x⟩
  have hψa (y : EuclideanSpace ℝ (Fin d)) : ψ (a y) = φ y := by
    simp only [ψ, Function.comp_apply, hba]
  have hgrad (y : EuclideanSpace ℝ (Fin d)) :
      gradient φ y = (ε : ℝ) • gradient ψ (a y) := by
    have heq : (fun y => ψ (x₀ + (ε : ℝ) • y)) = φ := funext hψa
    calc
      gradient φ y = gradient (fun z => ψ (x₀ + (ε : ℝ) • z)) y :=
        congrArg (fun f => gradient f y) heq.symm
      _ = (ε : ℝ) • gradient ψ (a y) := by
        simp only [gradient, TauCeti.fderiv_comp_add_smul, map_smul, a]
  have hraw := gibbs_subsolution_unweighted U hU ε w g hw hweak ψ hψ hψc
    (fun x => hn (b x))
  let J : ℝ := ((ε : ℝ) ^ d)⁻¹
  have hint (f : EuclideanSpace ℝ (Fin d) → ℝ) :
      (∫ y, f (a y)) = J * ∫ x, f x := by
    change (∫ y, (fun z => f (x₀ + z)) ((ε : ℝ) • y)) = _
    rw [Measure.integral_comp_smul volume (fun z => f (x₀ + z)),
      integral_add_left_eq_self]
    simp only [finrank_euclideanSpace, Fintype.card_fin,
      abs_of_pos (inv_pos.mpr (pow_pos ε.property.1 d)), smul_eq_mul, J]
  have hi₁ : (∫ y, ⟪(ε : ℝ) • g (a y), gradient φ y⟫) =
      (ε : ℝ) ^ 2 * J * (∫ x, ⟪g x, gradient ψ x⟫) := by
    simp_rw [hgrad, real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
    rw [integral_const_mul, hint (fun x => ⟪g x, gradient ψ x⟫)]
    ring
  have hi₂ : (∫ y, ⟪gradient U (a y), (ε : ℝ) • g (a y)⟫ * φ y) =
      (ε : ℝ) * J * (∫ x, ⟪gradient U x, g x⟫ * ψ x) := by
    simp only [real_inner_smul_right, mul_assoc]
    rw [integral_const_mul]
    simp_rw [← hψa]
    rw [hint (fun x => ⟪gradient U x, g x⟫ * ψ x)]
  have hi₃ : (∫ y, (ε : ℝ) * φ y) = (ε : ℝ) * J * ∫ x, ψ x := by
    rw [integral_const_mul]
    simp_rw [← hψa]
    rw [hint]
    ring
  have h₁ : (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2,
      ⟪(ε : ℝ) • g (a y), gradient φ y⟫) =
      ∫ y, ⟪(ε : ℝ) • g (a y), gradient φ y⟫ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [TauCeti.gradient_of_notMem_tsupport (fun h => hy (hs h)), inner_zero_right]
  have h₂ : (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2,
      ⟪gradient U (a y), (ε : ℝ) • g (a y)⟫ * φ y) =
      ∫ y, ⟪gradient U (a y), (ε : ℝ) • g (a y)⟫ * φ y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h)), mul_zero]
  have h₃ : (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2, (ε : ℝ) * φ y) =
      ∫ y, (ε : ℝ) * φ y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hs h)), mul_zero]
  change (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2,
      ⟪(ε : ℝ) • g (a y), gradient φ y⟫) +
    (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2,
      ⟪gradient U (a y), (ε : ℝ) • g (a y)⟫ * φ y) ≤
    ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2, (ε : ℝ) * φ y
  rw [h₁, h₂, h₃, hi₁, hi₂, hi₃]
  convert mul_le_mul_of_nonneg_left hraw
    (mul_nonneg ε.property.1.le (inv_nonneg.mpr (pow_nonneg ε.property.1.le d))) using 1
  dsimp only [J]
  ring

-- Target geometry is unnecessary once zero values and the global weak inequality are given.
set_option linter.unusedVariables false in
/-- A continuous nonnegative Gibbs subsolution is bounded on each compact set by its
exterior weighted `Lᵖ` norm, with a constant independent of the noise and subsolution. -/
@[nolint unusedArguments]
theorem gibbs_subsolution_pointwise_le {d : ℕ} (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : IsMinimumBallTarget U B)
    (P : Set (EuclideanSpace ℝ (Fin d))) (hP : IsCompact P) (U_P : ℝ)
    (hUP : ∀ x ∈ Metric.cthickening 2 P, U.U x ≤ U_P) (p : ℝ) (hp : 2 ≤ p) :
    ∃ C > 0, ∀ (ε : Ioc (0 : ℝ) 1) (w : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      Continuous w → (∀ x, 0 ≤ w x) → EqOn w 0 B → MemWeightedH1 U.U ε w g →
      MemLp w (ENNReal.ofReal p) (exteriorGibbs U.U ε B) →
      (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ →
        HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
        gibbsEnergy U.U ε g (gradient φ) ≤ ∫ x, φ x ∂gibbs U.U ε) →
      ∀ x ∈ P, w x ≤ C * ((ε : ℝ) ^ (-(d : ℝ) / p) * Real.exp (U_P / (p * ε)) *
        (eLpNorm w (ENNReal.ofReal p) (exteriorGibbs U.U ε B)).toReal + ε) := by
  obtain ⟨M, hM⟩ := hP.cthickening.exists_bound_of_continuousOn
    (U.smooth.continuous_gradient (by simp)).continuousOn
  obtain ⟨C, hC, hupper⟩ :=
    (weak_drift_local_upper_bounds U.dim_pos (max M 0) (le_max_right M 0)).1 p hp
  refine ⟨C, hC, ?_⟩
  intro ε w g hwc hn hz hw hwp hweak x₀ hx₀
  -- For the Dirichlet extension, obtain the weak inequality from the
  -- boundary-sign theorem before rescaling. The target also allows general subsolutions.
  have hweak' : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → (∀ x, 0 ≤ φ x) →
        gibbsEnergy U.U ε g (gradient φ) ≤ ∫ x, φ x ∂gibbs U.U ε := by
    classical
    by_cases hdir : ∃ D : Set (EuclideanSpace ℝ (Fin d)),
        IsSmoothBoundedOpen D ∧ D ⊆ Bᶜ ∧ IsZeroDirichletPoisson U.U D ε w
    · obtain ⟨D, hD, -, hwD⟩ := hdir
      obtain ⟨hgD, hDweak⟩ := zero_dirichlet_poisson_weak_le U D hD ε w hwD hn
      have hg : g =ᵐ[volume] D.indicator (gradient w) := by
        have heq := (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hw.1).ae_eq
          (Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hgD)
        rw [show (↑(⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
          Set (EuclideanSpace ℝ (Fin d))) = univ from rfl, Measure.restrict_univ] at heq
        exact heq.mono fun x hx => (innerSL_inj (𝕜 := ℝ)).mp hx
      have hgμ : g =ᵐ[gibbs U.U ε] D.indicator (gradient w) :=
        gibbs_absolutelyContinuous U.U ε hg
      intro φ hφ hc hnφ
      calc
        gibbsEnergy U.U ε g (gradient φ) =
            gibbsEnergy U.U ε (D.indicator (gradient w)) (gradient φ) := by
          unfold gibbsEnergy
          congr 1
          exact integral_congr_ae (hgμ.mono fun x hx =>
            congrArg (fun v => ⟪v, gradient φ x⟫) hx)
        _ ≤ ∫ x, φ x ∂gibbs U.U ε := hDweak φ hφ hc hnφ
    · exact hweak
  let a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y => x₀ + (ε : ℝ) • y
  have ha : Continuous a := by dsimp only [a]; fun_prop
  have hsub : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2,
      a y ∈ Metric.cthickening 2 P := by
    intro y hy
    apply Metric.mem_cthickening_of_dist_le (a y) x₀ 2 P hx₀
    have hy' : ‖y‖ < 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hy
    dsimp only [a]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ε.property.1]
    exact (mul_le_mul ε.property.2 hy'.le (norm_nonneg y) zero_le_one).trans_eq (one_mul 2)
  obtain ⟨hlp, hnorm⟩ := rescaled_gibbs_lp_le U.U ε B (Metric.cthickening 2 P)
    Metric.isClosed_cthickening.measurableSet U_P hUP p (lt_of_lt_of_le zero_lt_two hp)
    w hwc hz hwp x₀ hsub
  have hrescaled := gibbs_subsolution_rescaled U.U U.smooth ε w g hw hweak' x₀
  have hbound : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 2),
      ‖gradient U.U (a y)‖ ≤ max M 0 :=
    ae_restrict_of_forall_mem measurableSet_ball fun y hy =>
      (hM (a y) (hsub y hy)).trans (le_max_left M 0)
  have hup := hupper (fun y => gradient U.U (a y)) (fun _ => (ε : ℝ))
    (w ∘ a) (fun y => (ε : ℝ) • g (a y)) (ε : ℝ) ε.property.1.le
    ((U.smooth.continuous_gradient (by simp)).comp ha).aestronglyMeasurable
    aestronglyMeasurable_const hbound (ae_of_all _ fun _ => le_rfl)
    (ae_of_all _ fun y => hn (a y)) hrescaled hlp
  have hcenter := ContinuousOn.le_of_ae_le Metric.isOpen_ball
    (hwc.comp ha).continuousOn continuousOn_const hup 0
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))
  change w (a 0) ≤ _ at hcenter
  simpa only [a, smul_zero, add_zero] using
    hcenter.trans (mul_le_mul_of_nonneg_left (add_le_add hnorm (le_refl (ε : ℝ))) hC.le)

/-- Compact pointwise bound for the zero-extended Dirichlet Poisson solution, uniform in the
bounded domain and the noise. -/
theorem zero_dirichlet_poisson_compact_le {d : ℕ} (U : MorsePotential d)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : IsMinimumBallTarget U B)
    (F : Set (EuclideanSpace ℝ (Fin d)))
    (hF : ∃ (M : Finset (EuclideanSpace ℝ (Fin d))) (r : ↥M → ℝ),
      (∀ m, 0 < r m) ∧
      (Pairwise fun m n : ↥M => Disjoint (Metric.ball m.val (r m)) (Metric.ball n.val (r n))) ∧
      F = closedBallUnion Subtype.val r univ)
    (J : ℝ) (hJ : 0 ≤ J) (hpath : HasHeightIncrement U.U F J)
    (P : Set (EuclideanSpace ℝ (Fin d))) (hP : IsCompact P) (β : ℝ) (hβ : 0 < β) :
    ∃ C > 0, ∀ (D : Set (EuclideanSpace ℝ (Fin d))), IsSmoothBoundedOpen D → D ⊆ Bᶜ →
      ∀ (ε : Ioc (0 : ℝ) 1) (w : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
        IsZeroDirichletPoisson U.U D ε w → MemWeightedH1ZeroOn U.U ε F w g →
        ∀ x ∈ P, w x ≤ C * Real.exp ((J + β) / ε) := by
  have hcompact : IsCompact (Metric.cthickening 2 P) := hP.cthickening
  obtain ⟨U_P, hU_P⟩ := hcompact.bddAbove_image U.smooth.continuous.continuousOn
  have hUP : ∀ x ∈ Metric.cthickening 2 P, U.U x ≤ U_P :=
    fun x hx => hU_P (mem_image_of_mem U.U hx)
  -- Fix the exponent and slack before introducing the domain and noise.
  let b := sInf (U.U '' Bᶜ)
  let η := β / 4
  have hη : 0 < η := div_pos hβ (by norm_num)
  let p := max 2 ((U_P - b) / η + 1)
  have hp : 2 ≤ p := le_max_left _ _
  have hp0 : 0 < p := zero_lt_two.trans_le hp
  have hosc : (U_P - b) / p < η := by
    have hlarge : (U_P - b) / η < p :=
      (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
    rw [div_lt_iff₀ hη, mul_comm] at hlarge
    exact (div_lt_iff₀ hp0).2 hlarge
  let θ := J + η + (U_P - b) / p
  have hgap : 0 < J + β - θ := by
    dsimp only [θ, η] at hosc ⊢
    linarith only [hosc, hβ]
  obtain ⟨C_norm, hC_norm, hnorm⟩ :=
    zero_dirichlet_poisson_lp_le U B hB F hF J hJ hpath p hp η hη
  obtain ⟨C_local, hC_local, hlocal⟩ := gibbs_subsolution_pointwise_le U B hB P hP U_P hUP p hp
  obtain ⟨C_loss, hC_loss, hloss⟩ := inv_rpow_mul_exp_le ((d : ℝ) / p + 1)
    (add_nonneg (div_nonneg (Nat.cast_nonneg d) hp0.le) zero_le_one) (J + β - θ) hgap
  refine ⟨C_local * (C_norm * C_loss + 1), by positivity, ?_⟩
  intro D hD hDX ε w g hw hz x hx
  let : IsLocallyFiniteMeasure (gibbs U.U ε) :=
    isLocallyFiniteMeasure_gibbs U.smooth.continuous ε
  let : IsLocallyFiniteMeasure (exteriorGibbs U.U ε B) := by
    change IsLocallyFiniteMeasure ((gibbs U.U ε).restrict Bᶜ)
    infer_instance
  have hwLp := zero_dirichlet_poisson_memLp hD hw (exteriorGibbs U.U ε B) (ENNReal.ofReal p)
  have hn := zero_dirichlet_poisson_nonneg U hD ε hw
  have hwH1 : MemWeightedH1 U.U ε w (D.indicator (gradient w)) := by
    simpa only [Real.rpow_one, sub_self, Real.rpow_zero, mul_one, one_smul] using
      (zero_dirichlet_poisson_power_weighted U hD ε hw (le_refl (1 : ℝ)))
  have hup := hlocal ε w (D.indicator (gradient w)) hw.1 hn
    (fun y hy => hw.2.1 (fun hyD => hDX hyD hy)) hwH1 hwLp
    (zero_dirichlet_poisson_weak_le U D hD ε w hw hn).2 x hx
  have habsorb : (ε : ℝ) ^ (-((d : ℝ) / p + 1)) * Real.exp (θ / ε) ≤
      C_loss * Real.exp ((J + β) / ε) := by
    simpa only [neg_neg] using (hloss ε).2 (-θ) (-(J + β)) (by ring)
  have hweighted : (ε : ℝ) ^ (-(d : ℝ) / p) * Real.exp (U_P / (p * ε)) *
      (eLpNorm w (ENNReal.ofReal p) (exteriorGibbs U.U ε B)).toReal ≤
      C_norm * C_loss * Real.exp ((J + β) / ε) := by
    calc
      _ ≤ (ε : ℝ) ^ (-(d : ℝ) / p) * Real.exp (U_P / (p * ε)) *
          (C_norm * (ε : ℝ)⁻¹ * Real.exp ((J + η - b / p) / ε)) :=
        mul_le_mul_of_nonneg_left (hnorm D hD hDX ε w g hw hz)
          (mul_nonneg (Real.rpow_nonneg ε.property.1.le _) (Real.exp_pos _).le)
      _ = C_norm * ((ε : ℝ) ^ (-((d : ℝ) / p + 1)) * Real.exp (θ / ε)) := by
        rw [show -(d : ℝ) / p = -((d : ℝ) / p) by ring, ← Real.rpow_neg_one,
          show -((d : ℝ) / p + 1) = -((d : ℝ) / p) + -1 by ring,
          Real.rpow_add ε.property.1,
          show θ / (ε : ℝ) = U_P / (p * ε) + (J + η - b / p) / ε by
            dsimp only [θ]
            ring,
          Real.exp_add]
        ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left habsorb hC_norm.le
  have hforce : (ε : ℝ) ≤ Real.exp ((J + β) / ε) :=
    ε.property.2.trans (Real.one_le_exp_iff.2
      (div_nonneg (add_nonneg hJ hβ.le) ε.property.1.le))
  refine hup.trans ?_
  rw [mul_assoc C_local, add_mul, one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hweighted hforce) hC_local.le

end EyringKramer.Multiwell.Analytic

end
