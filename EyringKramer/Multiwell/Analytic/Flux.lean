/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Foundations.BallUnions
public import EyringKramer.Frozen.Defs.Multiwell.IsMinimumBallTarget
public import EyringKramer.Multiwell.Foundations.Gibbs
public import EyringKramer.Multiwell.Foundations.Variational
public import EyringKramer.Multiwell.Analytic.DirichletData
public import EyringKramer.Poisson.Objects
public import TauCeti.Geometry.Euclidean.Volume.Measure
import EyringKramer.Multiwell.Foundations.FrozenBridges
import EyringKramer.Multiwell.Analytic.PoissonVariational
import EyringKramer.Multiwell.Geometry.Targets
import EyringKramer.Multiwell.Analytic.ExteriorRegularity
import EyringKramer.Multiwell.Analytic.ScalarRegularity
import EyringKramer.Multiwell.Analytic.SmoothBallGeometry
import EyringKramer.Poisson.Boundary
import EyringKramer.Poisson.Density
import EyringKramer.Poisson.Sobolev
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import EyringKramer.Lib.Sobolev.WeakDifferential
import EyringKramer.Lib.Geometry.CompactArea
import EyringKramer.Lib.FunctionalAnalysis.DirichletOrthogonality
import EyringKramer.Lib.FunctionalAnalysis.CauchySchwarz
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import TauCeti.Topology.Frontier
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Outgoing committor flux

The pairing uses the exterior normal derivative on the starting ball and normalized
Euclidean surface measure. Local Green identities identify its constant-test mass with
the energy of a continuous ball committor.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology TopologicalSpace Metric
open scoped RealInnerProductSpace

namespace EyringKramer.Multiwell

variable {d : ℕ}

/-- The signed outgoing committor flux density on the frontier of the starting ball,
using the exterior derivative along the outward unit radial direction. -/
def committorFluxDensity (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1)
    (m : EuclideanSpace ℝ (Fin d)) (r : ℝ) (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(ε : ℝ) * gibbsDensity U ε x *
    Poisson.exteriorNormalDeriv q (fun y => r⁻¹ • (y - m)) x

/-- Integration of a boundary test against the outgoing committor flux on the starting ball. -/
def committorFluxPairing (U : EuclideanSpace ℝ (Fin d) → ℝ) (ε : Ioc (0 : ℝ) 1)
    (m : EuclideanSpace ℝ (Fin d)) (r : ℝ)
    (q φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in frontier (Metric.closedBall m r), φ x * committorFluxDensity U ε m r q x
    ∂μHE[d - 1]

namespace Analytic

local notation "𝓔" => EuclideanSpace ℝ (Fin d)

private theorem outward_ray_outside_ball (m x : 𝓔) {r : ℝ} (hr : 0 < r)
    (hx : x ∈ Metric.sphere m r) {t : ℝ} (ht : 0 < t) :
    x + t • (r⁻¹ • (x - m)) ∉ Metric.closedBall m r := by
  have hxnorm : ‖x - m‖ = r := by
    simpa only [Metric.mem_sphere, dist_eq_norm] using hx
  have heq : x + t • (r⁻¹ • (x - m)) - m = (1 + t * r⁻¹) • (x - m) := by
    simp only [add_smul, one_smul, smul_smul]
    abel
  rw [Metric.mem_closedBall, dist_eq_norm, heq,
    norm_smul_of_nonneg (by positivity : 0 ≤ 1 + t * r⁻¹), hxnorm,
    add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  exact not_le.mpr (lt_add_of_pos_right r ht)

private theorem exterior_deriv_eq_of_extension (m : 𝓔) {r : ℝ} (hr : 0 < r)
    {B O : Set 𝓔} (hB : IsClosed B) (hO : IsOpen O) {q f : 𝓔 → ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f O)
    (he : EqOn f q (O ∩ closure ((Metric.closedBall m r ∪ B)ᶜ)))
    {p : 𝓔} (hp : p ∈ Metric.sphere m r) (hpO : p ∈ O) (hpB : p ∉ B) :
    Poisson.exteriorNormalDeriv q (fun y => r⁻¹ • (y - m)) p =
      fderiv ℝ f p (r⁻¹ • (p - m)) := by
  let W := (Metric.closedBall m r ∪ B)ᶜ
  let ray : ℝ → 𝓔 := fun t => p + t • (r⁻¹ • (p - m))
  have hray : HasDerivAt ray (r⁻¹ • (p - m)) 0 := by
    simpa only [ray, id, one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const (r⁻¹ • (p - m))).const_add p)
  have hray0 : ray 0 = p := by simp only [ray, zero_smul, add_zero]
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] 0, ray t ∈ O ∩ Bᶜ :=
    (hray.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (hray0 ▸ (hO.inter hB.isOpen_compl).mem_nhds ⟨hpO, hpB⟩)
  have hW : ∀ᶠ t : ℝ in 𝓝[>] 0, ray t ∈ W := by
    filter_upwards [hnear, self_mem_nhdsWithin] with t ht htpos
    exact fun h => h.elim (outward_ray_outside_ball m p hr hp htpos) ht.2
  have hpcl : p ∈ closure W := by
    exact mem_closure_of_tendsto
      (show Tendsto ray (𝓝[>] (0 : ℝ)) (𝓝 p) from
        hray0 ▸ hray.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hW
  have hzero : (q ∘ ray) 0 = (f ∘ ray) 0 := by
    simpa only [Function.comp_apply, hray0] using (he ⟨hpO, hpcl⟩).symm
  have hevent : q ∘ ray =ᶠ[𝓝[Ici 0] 0] f ∘ ray := by
    change ∀ᶠ t in 𝓝[Ici 0] (0 : ℝ), (q ∘ ray) t = (f ∘ ray) t
    rw [← Set.insert_Ioi, nhdsWithin_insert, eventually_sup, eventually_pure]
    refine ⟨hzero, ?_⟩
    filter_upwards [hnear, hW] with t ht htW
    exact (he ⟨ht.1, subset_closure htW⟩).symm
  have hf' := ((hf.contDiffAt (hO.mem_nhds hpO)).differentiableAt
    (by simp)).hasFDerivAt
  have hcomp := (hray0.symm ▸ hf').comp_hasDerivAt 0 hray
  simpa only [Poisson.exteriorNormalDeriv, Function.comp_def, hray0, ray] using
    (hcomp.hasDerivWithinAt.congr_of_eventuallyEq hevent hzero).derivWithin
      (uniqueDiffWithinAt_Ici _)

private theorem continuousOn_fluxDensity (U : 𝓔 → ℝ) (hU : Continuous U)
    (ε : Ioc (0 : ℝ) 1) (m : 𝓔) {r : ℝ} (hr : 0 < r)
    {B : Set 𝓔} (hB : IsClosed B) (hdisj : Disjoint (Metric.closedBall m r) B)
    (q : 𝓔 → ℝ)
    (hup : Poisson.SmoothUpTo q (Metric.closedBall m r ∪ B)ᶜ
      (frontier (Metric.closedBall m r ∪ B)ᶜ)) :
    ContinuousOn (committorFluxDensity U ε m r q) (Metric.sphere m r) := by
  intro p hp
  have hpB : p ∉ B := disjoint_left.mp hdisj (Metric.sphere_subset_closedBall hp)
  have hpW : p ∈ frontier (Metric.closedBall m r ∪ B)ᶜ := by
    have hpcl : p ∈ closure (Metric.closedBall m r)ᶜ := by
      apply frontier_subset_closure
      rw [frontier_compl, frontier_closedBall m hr.ne']
      exact hp
    refine ⟨?_, fun h => (interior_subset h) (Or.inl (Metric.sphere_subset_closedBall hp))⟩
    rw [compl_union, inter_comm]
    exact hB.isOpen_compl.inter_closure ⟨hpB, hpcl⟩
  obtain ⟨O, hO, hpO, f, hf, he⟩ := hup p hpW
  rw [← closure_eq_self_union_frontier] at he
  have hfderiv := hf.continuousOn_fderiv_of_isOpen hO (by simp)
  have hc : ContinuousOn
      (fun x => -(ε : ℝ) * gibbsDensity U ε x *
        fderiv ℝ f x (r⁻¹ • (x - m))) O :=
    (continuous_const.mul (continuous_gibbsDensity hU ε)).continuousOn.mul
      (hfderiv.clm_apply (show Continuous (fun x : 𝓔 => r⁻¹ • (x - m)) by fun_prop).continuousOn)
  have heq : EqOn (committorFluxDensity U ε m r q)
      (fun x => -(ε : ℝ) * gibbsDensity U ε x *
        fderiv ℝ f x (r⁻¹ • (x - m))) (O ∩ Metric.sphere m r) := by
    intro x hx
    rw [committorFluxDensity, exterior_deriv_eq_of_extension m hr hB hO hf he hx.2 hx.1
      (disjoint_left.mp hdisj (Metric.sphere_subset_closedBall hx.2))]
  exact ((hc p hpO).continuousAt (hO.mem_nhds hpO)).continuousWithinAt
    |>.congr_of_eventuallyEq (by
      filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hpO), self_mem_nhdsWithin] with x hx hxS
      exact heq ⟨hx, hxS⟩) (heq ⟨hpO, hp⟩)

-- Adapted from the maximum-principle calculation in Poisson/Flux.lean.
private theorem flux_nonneg_of_le_one (U : 𝓔 → ℝ) (ε : Ioc (0 : ℝ) 1)
    (m : 𝓔) (r : ℝ) (q : 𝓔 → ℝ)
    (hle : ∀ y, q y ≤ 1) (hstart : EqOn q 1 (Metric.closedBall m r)) :
    ∀ x ∈ frontier (Metric.closedBall m r), 0 ≤ committorFluxDensity U ε m r q x := by
  intro x hx
  have hxone : q x = 1 := hstart (Metric.isClosed_closedBall.frontier_subset hx)
  let ray : ℝ → ℝ := fun t => q (x + t • (r⁻¹ • (x - m)))
  have hmax : IsLocalMaxOn ray (Ici 0) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa only [ray, zero_smul, add_zero, hxone] using hle
      (x + t • (r⁻¹ • (x - m)))
  have htangent : (1 : ℝ) ∈ posTangentConeAt (Ici 0) 0 := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [zero_add, segment_eq_Icc zero_le_one]
    exact Icc_subset_Ici_self
  have hderiv : Poisson.exteriorNormalDeriv q
      (fun y => r⁻¹ • (y - m)) x ≤ 0 := by
    change derivWithin ray (Ici 0) 0 ≤ 0
    rw [← fderivWithin_derivWithin]
    exact hmax.fderivWithin_nonpos htangent
  rw [committorFluxDensity, neg_mul, neg_mul]
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg ε.property.1.le (gibbsDensity_pos U ε x).le) hderiv)

private theorem exists_flux_measure_of_integrable (U : 𝓔 → ℝ)
    (ε : Ioc (0 : ℝ) 1) (m : 𝓔) (r : ℝ) (q : 𝓔 → ℝ)
    (hi : IntegrableOn (committorFluxDensity U ε m r q)
      (frontier (Metric.closedBall m r)) μHE[d - 1])
    (hn : ∀ x ∈ frontier (Metric.closedBall m r),
      0 ≤ committorFluxDensity U ε m r q x) :
    ∃ η : Measure 𝓔, IsFiniteMeasure η ∧ η (frontier (Metric.closedBall m r))ᶜ = 0 ∧
      (∀ φ : 𝓔 → ℝ, (∫ x, φ x ∂η) = committorFluxPairing U ε m r q φ) ∧
      η.real (frontier (Metric.closedBall m r)) = committorFluxPairing U ε m r q 1 := by
  let S := frontier (Metric.closedBall m r)
  let μ : Measure 𝓔 := (μHE[d - 1]).restrict S
  let ρ := committorFluxDensity U ε m r q
  have hnn : 0 ≤ᵐ[μ] ρ := ae_restrict_of_forall_mem isClosed_frontier.measurableSet hn
  let η := μ.withDensity (fun x => ENNReal.ofReal (ρ x))
  have hfinite : IsFiniteMeasure η := isFiniteMeasure_withDensity
    ((hasFiniteIntegral_iff_ofReal hnn).mp hi.hasFiniteIntegral).ne
  have hzero : η Sᶜ = 0 := by
    apply withDensity_absolutelyContinuous μ _
    change ((μHE[d - 1]).restrict S) Sᶜ = 0
    rw [Measure.restrict_apply (show MeasurableSet Sᶜ from
      isClosed_frontier.measurableSet.compl), compl_inter_self, measure_empty]
  have hp (φ : 𝓔 → ℝ) : (∫ x, φ x ∂η) = committorFluxPairing U ε m r q φ := by
    rw [TauCeti.MeasureTheory.integral_withDensity_ofReal hi.aemeasurable hnn]
    simp only [smul_eq_mul, committorFluxPairing, mul_comm]
  refine ⟨η, hfinite, hzero, hp, ?_⟩
  have hrestrict : μ.restrict S = μ := by
    dsimp only [μ]
    rw [Measure.restrict_restrict isClosed_frontier.measurableSet, inter_self]
  have hm := TauCeti.MeasureTheory.measureReal_withDensity_ofReal
    (μ := μ) (s := S) (ρ := ρ)
    (hrestrict.symm ▸ hnn) isClosed_frontier.measurableSet.nullMeasurableSet
    (hrestrict.symm ▸ hi.aemeasurable)
  change η.real S = _ at hm
  rw [hrestrict] at hm
  simpa only [committorFluxPairing, Pi.one_apply, one_mul, μ, ρ, S] using hm

private theorem sphere_isC1Hypersurface (m : 𝓔) {r : ℝ} (hr : 0 < r) :
    EyringKramer.IsC1Hypersurface (Metric.sphere m r) := by
  refine ⟨Metric.isClosed_sphere, fun p hp => ?_⟩
  have hpm : p ≠ m := by
    intro h
    have he := Metric.mem_sphere.mp hp
    rw [h, dist_self] at he
    exact hr.ne' he.symm
  let f : 𝓔 → ℝ := fun x => ‖x - m‖ ^ 2 - r ^ 2
  have hf : ContDiff ℝ 1 f :=
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const)
  refine ⟨{m}ᶜ, isOpen_compl_singleton.mem_nhds hpm, f, hf, ?_, ?_⟩
  · intro x hx hzero
    have hg : gradient f x = (2 : ℝ) • (x - m) := by
      simpa only [f, sub_eq_add_neg, TauCeti.gradient_add_const] using
        TauCeti.gradient_norm_sq_sub m x
    have hgzero : gradient f x = 0 := TauCeti.gradient_eq_zero_iff.mpr hzero
    rw [hg] at hgzero
    exact (smul_ne_zero two_ne_zero (sub_ne_zero.mpr hx)) hgzero
  · intro x _
    simp only [f, Metric.mem_sphere, dist_eq_norm, sub_eq_zero]
    exact ⟨fun h => congrArg (fun t : ℝ => t ^ 2) h,
      fun h => (sq_eq_sq₀ (norm_nonneg _) hr.le).mp h⟩

/-- Construct the boundary measure from a one-sided smooth function bounded above by its
constant starting-ball value. Its mass is the flux pairing with the constant test. -/
theorem exists_committor_boundary_measure (U : 𝓔 → ℝ) (hU : Continuous U)
    (ε : Ioc (0 : ℝ) 1) (m : 𝓔) {r : ℝ} (hr : 0 < r)
    {B : Set 𝓔} (hB : IsClosed B) (hdisj : Disjoint (Metric.closedBall m r) B)
    (q : 𝓔 → ℝ) (hle : ∀ x, q x ≤ 1) (hstart : EqOn q 1 (Metric.closedBall m r))
    (hup : Poisson.SmoothUpTo q (Metric.closedBall m r ∪ B)ᶜ
      (frontier (Metric.closedBall m r ∪ B)ᶜ)) :
    ∃ η : Measure 𝓔, IsFiniteMeasure η ∧ η (frontier (Metric.closedBall m r))ᶜ = 0 ∧
      (∀ φ : 𝓔 → ℝ, (∫ x, φ x ∂η) = committorFluxPairing U ε m r q φ) ∧
      η.real (frontier (Metric.closedBall m r)) = committorFluxPairing U ε m r q 1 := by
  have hc := continuousOn_fluxDensity U hU ε m hr hB hdisj q hup
  have hfinite := EyringKramer.hausdorffMeasure_compact_piece_lt_top
    (Metric.sphere m r) (sphere_isC1Hypersurface m hr) (Metric.sphere m r)
    (isCompact_sphere m r) Subset.rfl
  have hi : IntegrableOn (committorFluxDensity U ε m r q) (Metric.sphere m r)
      μHE[d - 1] := hc.integrableOn_of_subset_isCompact (isCompact_sphere m r)
        Metric.isClosed_sphere.measurableSet Subset.rfl hfinite.ne
  rw [← frontier_closedBall m hr.ne'] at hi
  exact exists_flux_measure_of_integrable U ε m r q hi
    (flux_nonneg_of_le_one U ε m r q hle hstart)

-- Adapted from the private annulus calculation in Analytic/TraceDensity.lean.
private theorem flux_annulus_geometry (c : 𝓔) {r R : ℝ} (hr : 0 < r)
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
      have he : gradient (fun z : 𝓔 => r ^ 2 - ‖z - c‖ ^ 2) y = -((2
        : ℝ) • (y - c)) := by
        simp only [sub_eq_add_neg, TauCeti.gradient_const_add]
        exact (TauCeti.gradient_neg (f := fun z : 𝓔 => ‖z - c‖ ^
          2)).trans
          (congrArg Neg.neg (TauCeti.gradient_norm_sq_sub c y))
      rw [he, neg_ne_zero]
      exact smul_ne_zero two_ne_zero (sub_ne_zero.mpr hy.2)
    · intro y hy
      change (y ∈ ball c R ∧ y ∉ closedBall c r) ↔ r ^ 2 - ‖y - c‖ ^ 2 < 0
      rw [and_iff_right hy.1, mem_closedBall, dist_eq_norm, not_le, sub_neg,
        sq_lt_sq₀ hr.le (norm_nonneg _)]

-- Adapted from the private tangent-cone proof in Analytic/ScalarRegularity.lean.
private theorem flux_uniqueDiffOn_closure {D : Set 𝓔}
    (hD : Poisson.HasC1Boundary D) : UniqueDiffOn ℝ (closure D) := by
  intro p hp
  by_cases hpD : p ∈ D
  · exact uniqueDiffWithinAt_of_mem_nhds (mem_of_superset (hD.1.mem_nhds hpD) subset_closure)
  have hpf : p ∈ frontier D := ⟨hp, hD.1.interior_eq.symm ▸ hpD⟩
  obtain ⟨O, hO, hpO, f, hf, hgrad, hside⟩ := hD.2.2 p hpf
  have hfp : f p = 0 := le_antisymm
    ((Poisson.mem_closure_iff_le_of_chart hO hf hgrad hside hpO).mp hp)
    (le_of_not_gt fun h => hpD ((hside p hpO).mpr h))
  have hfd := (hf.contDiffAt (hO.mem_nhds hpO)).differentiableAt one_ne_zero
  -- The open half-space of strictly descending directions lies in the tangent cone.
  let V : Set 𝓔 := {v | fderiv ℝ f p v < 0}
  have hV : IsOpen V := isOpen_lt (fderiv ℝ f p).continuous continuous_const
  have hVne : V.Nonempty := by
    refine ⟨-gradient f p, ?_⟩
    change fderiv ℝ f p (-gradient f p) < 0
    rw [← inner_gradient_left, inner_neg_right, real_inner_self_eq_norm_sq, neg_lt_zero]
    exact pow_pos (norm_pos_iff.mpr (hgrad p hpO)) _
  have hcone : V ⊆ tangentConeAt ℝ (closure D) p := by
    intro v hv
    apply mem_tangentConeAt_of_add_smul_mem (l := 𝓝[>] (0 : ℝ)) (c := id)
      (tendsto_id'.mpr (nhdsGT_le_nhdsNE 0))
    have hc : Continuous (fun t : ℝ => p + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hline : Tendsto (fun t : ℝ => p + t • v) (𝓝[>] 0) (𝓝 p) := by
      simpa only [zero_smul, add_zero] using
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hneg := (hfd.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.eventually
      (eventually_lt_nhds (show fderiv ℝ f p v < 0 from hv))
    filter_upwards [hline.eventually (hO.mem_nhds hpO), hneg, self_mem_nhdsWithin]
      with t htO htneg ht
    apply subset_closure ((hside _ htO).mpr ?_)
    rw [hfp, sub_zero] at htneg
    exact (smul_neg_iff_of_pos_left (inv_pos.mpr ht)).mp htneg
  have hspan : Submodule.span ℝ (tangentConeAt ℝ (closure D) p) = ⊤ := by
    apply Submodule.eq_top_of_nonempty_interior'
    exact hVne.mono (hV.subset_interior_iff.mpr (hcone.trans Submodule.subset_span))
  rw [uniqueDiffWithinAt_iff, hspan]
  exact ⟨by simp, subset_closure hp⟩

/-- Green's formula on an isolating annulus gives the outgoing flux pairing. The outer
boundary disappears when the test vanishes there. -/
theorem committor_flux_pairing_eq_annulus_energy (U : 𝓔 → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hd : 1 ≤ d) (ε : Ioc (0 : ℝ) 1)
    (m : 𝓔) {r R : ℝ} (hr : 0 < r) (hrR : r < R) (q φ : 𝓔 → ℝ)
    (hq : ContDiffOn ℝ (⊤ : ℕ∞) q (ball m R \ closedBall m r))
    (hup : Poisson.SmoothUpTo q (ball m R \ closedBall m r)
      (frontier (ball m R \ closedBall m r)))
    (hgen : ∀ x ∈ ball m R \ closedBall m r, gibbsGenerator U ε q x = 0)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφzero : EqOn φ 0 (frontier (ball m R))) :
    committorFluxPairing U ε m r q φ =
      gibbsEnergyOn U ε (ball m R \ closedBall m r) (gradient q) (gradient φ) := by
  let D := ball m R \ closedBall m r
  obtain ⟨hD, hfront⟩ := flux_annulus_geometry m hr hrR
  have hfront' : frontier D = frontier (ball m R) ∪ frontier (closedBall m r) := by
    simpa only [D, frontier_ball m hr.ne', frontier_closedBall m hr.ne'] using hfront
  have hC1 : Poisson.HasC1Boundary D := by
    refine ⟨hD.1, hD.2.1, fun p hp => ?_⟩
    obtain ⟨O, hO, hpO, ψ, hψ, hg, hs⟩ := hD.2.2 p hp
    exact ⟨O, hO, hpO, ψ, (hψ.of_le (by simp)).contDiffOn, hg, hs⟩
  have huniq := flux_uniqueDiffOn_closure hC1
  obtain ⟨ν, hν⟩ := hC1.exists_outwardNormal
  have hφbd : Poisson.SmoothUpTo φ D (frontier D) := fun p _ =>
    ⟨univ, isOpen_univ, mem_univ p, φ, hφ.contDiffOn, fun _ _ => rfl⟩
  have hgreen := gibbs_green_identity U hU hd ε D hD ν hν q φ hq hup hφ.contDiffOn hφbd
  have hbulk : (∫ x in D, φ x * gibbsGenerator U ε q x ∂gibbs U ε) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx => by rw [hgen x hx, mul_zero]
  have hnormal (p : 𝓔) (hp : p ∈ frontier (closedBall m r)) :
      ν p = -(r⁻¹ • (p - m)) := by
    apply hgreen.2.1 m r hr p hp
    refine ⟨ball m R, isOpen_ball,
      closedBall_subset_ball hrR (isClosed_closedBall.frontier_subset hp), ?_⟩
    ext x
    simp only [D, mem_inter_iff, Set.mem_sdiff, mem_compl_iff]
    tauto
  have hderiv (p : 𝓔) (hp : p ∈ frontier (closedBall m r)) :
      Poisson.exteriorNormalDeriv q (fun y => r⁻¹ • (y - m)) p =
        ⟪gradientWithin q (closure D) p, r⁻¹ • (p - m)⟫ := by
    have hpD : p ∈ frontier D := hfront'.symm ▸ Or.inr hp
    have hpR : p ∈ ball m R :=
      closedBall_subset_ball hrR (isClosed_closedBall.frontier_subset hp)
    obtain ⟨O, hO, hpO, f, hf, he⟩ := hup p hpD
    rw [← closure_eq_self_union_frontier] at he
    have hW : (closedBall m r ∪ (ball m R)ᶜ)ᶜ = D := by
      ext x
      simp only [D, mem_compl_iff, mem_union, Set.mem_sdiff, not_or, not_not]
      exact and_comm
    change EqOn f q (O ∩ closure D) at he
    have hd := exterior_deriv_eq_of_extension m hr isOpen_ball.isClosed_compl hO hf
      (hW.symm ▸ he) (by rwa [frontier_closedBall m hr.ne'] at hp) hpO (not_not.mpr hpR)
    have hevent : q =ᶠ[𝓝[closure D] p] f := by
      filter_upwards [nhdsWithin_le_nhds (hO.mem_nhds hpO), self_mem_nhdsWithin]
        with x hxO hxD
      exact (he ⟨hxO, hxD⟩).symm
    rw [hd, inner_gradientWithin_left,
      hevent.fderivWithin_eq_of_mem (frontier_subset_closure hpD),
      fderivWithin_eq_fderiv (huniq p (frontier_subset_closure hpD))
        ((hf.contDiffAt (hO.mem_nhds hpO)).differentiableAt (by simp))]
  have hboundary : (∫ x in frontier D,
      φ x * ((ε : ℝ) * gibbsDensity U ε x) *
        ⟪gradientWithin q (closure D) x, ν x⟫ ∂μHE[d - 1]) =
      committorFluxPairing U ε m r q φ := by
    calc
      _ = ∫ x in frontier (closedBall m r),
          φ x * ((ε : ℝ) * gibbsDensity U ε x) *
            ⟪gradientWithin q (closure D) x, ν x⟫ ∂μHE[d - 1] := by
        apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isClosed_frontier.measurableSet
          (hfront'.symm ▸ subset_union_right)
        intro x hx
        have hxR := (hfront' ▸ hx.1).resolve_right hx.2
        rw [hφzero hxR, Pi.zero_apply, zero_mul, zero_mul]
      _ = _ := by
        apply setIntegral_congr_fun isClosed_frontier.measurableSet
        intro x hx
        dsimp only
        rw [hnormal x hx, inner_neg_right, ← hderiv x hx, committorFluxDensity]
        ring
  have hgrad (f : 𝓔 → ℝ) {x : 𝓔} (hx : x ∈ D) :
      gradientWithin f (closure D) x = gradient f x := by
    rw [gradientWithin, gradient, fderivWithin_of_mem_nhds
      (mem_of_superset (hD.1.mem_nhds hx) subset_closure)]
  have henergy : gibbsEnergyOn U ε D (fun x => gradientWithin q (closure D) x)
      (fun x => gradientWithin φ (closure D) x) =
      gibbsEnergyOn U ε D (gradient q) (gradient φ) := by
    unfold gibbsEnergyOn
    congr 1
    apply setIntegral_congr_fun hD.1.measurableSet
    intro x hx
    dsimp only
    rw [hgrad q hx, hgrad φ hx]
  simpa only [hbulk, neg_zero, zero_add, hboundary, henergy] using hgreen.1.symm

-- Adapted from the isolating-annulus calculation above and Poisson/Flux.lean.
private theorem flux_compact_test_pairing (U : 𝓔 → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hd : 1 ≤ d) (ε : Ioc (0 : ℝ) 1)
    (m : 𝓔) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {B : Set 𝓔} (hB : IsClosed B) (hR : closedBall m R ⊆ Bᶜ)
    (q : 𝓔 → ℝ) (g : 𝓔 → 𝓔) (hg : IsWeakGradient q g)
    (hq : ContDiffOn ℝ (⊤ : ℕ∞) q (closedBall m r ∪ B)ᶜ)
    (hup : Poisson.SmoothUpTo q (closedBall m r ∪ B)ᶜ
      (frontier (closedBall m r ∪ B)ᶜ))
    (hgen : ∀ x ∈ (closedBall m r ∪ B)ᶜ, gibbsGenerator U ε q x = 0)
    (φ : 𝓔 → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : tsupport φ ⊆ ball m R)
    (hzero : ∀ᵐ x ∂gibbs U ε, x ∈ closedBall m r → ⟪g x, gradient φ x⟫ = 0) :
    committorFluxPairing U ε m r q φ = gibbsEnergy U ε g (gradient φ) := by
  let D := ball m R \ closedBall m r
  let W := (closedBall m r ∪ B)ᶜ
  have hDopen : IsOpen D := isOpen_ball.sdiff isClosed_closedBall
  have hWopen : IsOpen W := (isClosed_closedBall.union hB).isOpen_compl
  have hDW : D ⊆ W := fun x hx =>
    fun h => h.elim hx.2 (hR (ball_subset_closedBall hx.1))
  have hqD := hq.mono hDW
  have hupD : Poisson.SmoothUpTo q D (frontier D) := by
    intro p hp
    have hpclW : p ∈ closure W := closure_mono hDW (frontier_subset_closure hp)
    by_cases hpW : p ∈ W
    · exact ⟨W, hWopen, hpW, q, hq, fun _ _ => rfl⟩
    obtain ⟨O, hO, hpO, f, hf, he⟩ := hup p ⟨hpclW, hWopen.interior_eq.symm ▸ hpW⟩
    refine ⟨O, hO, hpO, f, hf, he.mono ?_⟩
    intro x hx
    refine ⟨hx.1, ?_⟩
    rw [← closure_eq_self_union_frontier]
    apply closure_mono hDW
    rcases hx.2 with hx | hx
    · exact subset_closure hx
    · exact frontier_subset_closure hx
  have hz : EqOn φ 0 (frontier (ball m R)) := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport fun h =>
      hx.2 ((isOpen_ball (x := m) (ε := R)).interior_eq.symm ▸ hsupp h)
  have hsource := committor_flux_pairing_eq_annulus_energy U hU hd ε m hr hrR q φ
    hqD hupD (fun x hx => hgen x (hDW hx)) hφ hz
  have hgD : g =ᵐ[volume.restrict D] gradient q :=
    ((hg.hasWeakFDerivOn ⟨D, hDopen⟩).ae_eq
      (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hqD.of_le (by simp)))).mono
      fun _ hx => (innerSL_inj (𝕜 := ℝ)).mp hx
  have hgeq : ∀ᵐ x ∂gibbs U ε, x ∈ D → g x = gradient q x :=
    gibbs_absolutelyContinuous U ε ((ae_restrict_iff' hDopen.measurableSet).mp hgD)
  have henergy : gibbsEnergyOn U ε D (gradient q) (gradient φ) =
      gibbsEnergy U ε g (gradient φ) := by
    unfold gibbsEnergyOn gibbsEnergy
    congr 1
    calc
      _ = ∫ x in D, ⟪g x, gradient φ x⟫ ∂gibbs U ε := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hgeq, ae_restrict_mem hDopen.measurableSet]
          with x hx hxD
        rw [hx hxD]
      _ = ∫ x, ⟪g x, gradient φ x⟫ ∂gibbs U ε := by
        apply setIntegral_eq_integral_of_ae_compl_eq_zero
        filter_upwards [hzero] with x hx hxD
        by_cases hxA : x ∈ closedBall m r
        · exact hx hxA
        · rw [TauCeti.gradient_of_notMem_tsupport
            (fun h => hxD ⟨hsupp h, hxA⟩), inner_zero_right]
  exact hsource.trans henergy

/-- A compact lifting supported in an isolating ball pairs with the weak gradient exactly
as the constant-test outgoing flux. -/
theorem committor_flux_eq_lifting_pairing (U : 𝓔 → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hd : 1 ≤ d) (ε : Ioc (0 : ℝ) 1)
    (m : 𝓔) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    {B : Set 𝓔} (hB : IsClosed B) (hR : closedBall m R ⊆ Bᶜ)
    (q : 𝓔 → ℝ) (g : 𝓔 → 𝓔) (hg : IsWeakGradient q g)
    (hq : ContDiffOn ℝ (⊤ : ℕ∞) q (closedBall m r ∪ B)ᶜ)
    (hup : Poisson.SmoothUpTo q (closedBall m r ∪ B)ᶜ
      (frontier (closedBall m r ∪ B)ᶜ))
    (hgen : ∀ x ∈ (closedBall m r ∪ B)ᶜ, gibbsGenerator U ε q x = 0)
    (φ : 𝓔 → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsupp : tsupport φ ⊆ ball m R)
    (hone : ∀ᶠ x in 𝓝ˢ (closedBall m r), φ x = 1) :
    committorFluxPairing U ε m r q 1 = gibbsEnergy U ε g (gradient φ) := by
  have hzero : ∀ᵐ x ∂gibbs U ε,
      x ∈ closedBall m r → ⟪g x, gradient φ x⟫ = 0 := by
    refine ae_of_all _ fun x hxA => ?_
    have hgrad : gradient φ x = 0 := by
      have hnear : φ =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
        hone.filter_mono (nhds_le_nhdsSet hxA)
      rw [gradient, hnear.fderiv_eq]
      change (InnerProductSpace.toDual ℝ 𝓔).symm
        (fderiv ℝ (Function.const 𝓔 (1 : ℝ)) x) = 0
      rw [fderiv_const]
      simp only [Pi.zero_apply, map_zero]
    rw [hgrad, inner_zero_right]
  have hpair : committorFluxPairing U ε m r q φ = committorFluxPairing U ε m r q 1 := by
    apply setIntegral_congr_fun isClosed_frontier.measurableSet
    intro x hx
    dsimp only
    rw [hone.self_of_nhdsSet x (isClosed_closedBall.frontier_subset hx), Pi.one_apply]
  exact hpair.symm.trans (flux_compact_test_pairing U hU hd ε m hr hrR hB hR
    q g hg hq hup hgen φ hφ hsupp hzero)

/-- An admissible lifting has the same pairing with the minimizer as the minimizer's energy. -/
theorem committor_lifting_energy_eq (U : 𝓔 → ℝ) (hU : Measurable U)
    (ε : Ioc (0 : ℝ) 1) (A B : Set 𝓔) (q : 𝓔 → ℝ) (g : 𝓔 → 𝓔)
    (hq : IsBallCommittor U ε A B q g) (φ : 𝓔 → ℝ) (k : 𝓔 → 𝓔)
    (hφ : IsBallCommittorAdmissible U ε A B φ k) :
    gibbsEnergy U ε g k = gibbsEnergy U ε g g := by
  let H := weightedH1 hU ε
  let Q : H := toWeightedH1 hU hq.1.1
  let Z : H := toWeightedH1 hU hφ.1
  let S : Submodule ℝ H := (weightedH1ZeroOn hU ε (A ∪ B)).comap
    (weightedH1 hU ε).subtype
  let a : LinearMap.BilinForm ℝ H := (gibbsEnergyBilin hU ε).toLinearMap₁₂
  have haeq (J K : H) : a J K =
      gibbsEnergy U ε (jetGradient (J : H1Jet U ε)) (jetGradient (K : H1Jet U ε)) :=
    gibbsEnergyBilin_apply hU J K
  have ha : a.IsPosSemidef := by
    refine ⟨⟨fun J K => ?_⟩, ⟨fun J => ?_⟩⟩
    · rw [haeq, haeq, gibbsEnergy_comm]
    · rw [haeq, gibbsEnergy]
      exact mul_nonneg ε.property.1.le (integral_nonneg fun x => real_inner_self_nonneg)
  have hvalsub (J K : H) : jetValue ((J - K : H) : H1Jet U ε) =ᵐ[volume]
      jetValue (J : H1Jet U ε) - jetValue (K : H1Jet U ε) := by
    have hneg := jetValue_smul hU (-1 : ℝ) (K : H1Jet U ε)
    simp only [neg_one_smul] at hneg
    filter_upwards [jetValue_add hU (J : H1Jet U ε) (-(K : H1Jet U ε)), hneg]
      with x hx hy
    simp only [Submodule.coe_sub, Pi.sub_apply]
    rw [sub_eq_add_neg, hx, Pi.add_apply, hy, Pi.neg_apply]
    rfl
  have hQ : jetValue (Q : H1Jet U ε) =ᵐ[volume] q := jetValue_toH1Jet hU hq.1.1
  have hZ : jetValue (Z : H1Jet U ε) =ᵐ[volume] φ := jetValue_toH1Jet hU hφ.1
  have hQZ : Q - Z ∈ S := by
    change ((Q - Z : H) : H1Jet U ε) ∈ weightedH1ZeroOn hU ε (A ∪ B)
    refine ⟨(Q - Z).property, ?_⟩
    filter_upwards [hvalsub Q Z, hQ, hZ, hq.1.2.1, hq.1.2.2, hφ.2.1, hφ.2.2]
      with x hx hqx hφx hqA hqB hφA hφB hxF
    rw [hx, Pi.sub_apply, hqx, hφx]
    rcases hxF with hxA | hxB
    · rw [hqA hxA, hφA hxA, sub_self]
    · rw [hqB hxB, hφB hxB, sub_self]
  have henergy (J K : H) {j k : 𝓔 → 𝓔}
      (hj : jetGradient (J : H1Jet U ε) =ᵐ[volume] j)
      (hk : jetGradient (K : H1Jet U ε) =ᵐ[volume] k) :
      a J K = gibbsEnergy U ε j k := by
    rw [haeq, gibbsEnergy, gibbsEnergy]
    congr 1
    apply integral_congr_ae
    filter_upwards [(ae_eq_gibbs_iff hU ε).mpr hj, (ae_eq_gibbs_iff hU ε).mpr hk]
      with x hx hy
    rw [hx, hy]
  have hmin (J : H) (hJ : J - Z ∈ S) : a Q Q ≤ a J J := by
    have hzero : ∀ᵐ x ∂volume, x ∈ A ∪ B →
        jetValue ((J - Z : H) : H1Jet U ε) x = 0 := hJ.2
    have hadm : IsBallCommittorAdmissible U ε A B
        (jetValue (J : H1Jet U ε)) (jetGradient (J : H1Jet U ε)) := by
      refine ⟨mem_weightedH1.mp J.property, ?_, ?_⟩
      · filter_upwards [hzero, hvalsub J Z, hZ, hφ.2.1] with x hx hsub hzx hφA hxA
        have he := hx (Or.inl hxA)
        rw [hsub, Pi.sub_apply, hzx, hφA hxA] at he
        exact sub_eq_zero.mp he
      · filter_upwards [hzero, hvalsub J Z, hZ, hφ.2.2] with x hx hsub hzx hφB hxB
        have he := hx (Or.inr hxB)
        rw [hsub, Pi.sub_apply, hzx, hφB hxB, sub_zero] at he
        exact he
    rw [henergy Q Q (jetGradient_toH1Jet hU hq.1.1)
      (jetGradient_toH1Jet hU hq.1.1), haeq]
    exact hq.energy_le hadm
  have hstationary := EyringKramer.bilin_minimizer_stationary a ha S Z Q hQZ hmin
    (Q - Z) hQZ
  rw [map_sub] at hstationary
  have heq := (sub_eq_zero.mp hstationary).symm
  rw [henergy Q Z (jetGradient_toH1Jet hU hq.1.1) (jetGradient_toH1Jet hU hφ.1),
    henergy Q Q (jetGradient_toH1Jet hU hq.1.1) (jetGradient_toH1Jet hU hq.1.1)] at heq
  exact heq

-- Shared compact-test adapters for the flux mass and Poisson pairings.
private theorem exists_isolating_closedBall {m : 𝓔} {r : ℝ} (hr : 0 < r)
    {B : Set 𝓔} (hB : IsClosed B) (hdisj : Disjoint (closedBall m r) B) :
    ∃ R > r, closedBall m R ⊆ Bᶜ := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall m r).exists_cthickening_subset_open
    hB.isOpen_compl (disjoint_left.mp hdisj)
  rw [cthickening_closedBall hδ.le hr.le m] at hsub
  exact ⟨δ + r, lt_add_of_pos_left r hδ, hsub⟩

private theorem memWeightedH1_of_smooth_compact {U : 𝓔 → ℝ} (hU : Continuous U)
    (ε : Ioc (0 : ℝ) 1) {f : 𝓔 → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) : MemWeightedH1 U ε f (gradient f) := by
  let : IsLocallyFiniteMeasure (gibbs U ε) := isLocallyFiniteMeasure_gibbs hU ε
  have hf₁ : ContDiff ℝ 1 f := hf.of_le (by simp)
  exact ⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
      (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn hf₁.contDiffOn),
    hf.continuous.memLp_of_hasCompactSupport hc, hc.memLp_gradient hf₁⟩

/-- The constant-test outgoing flux of a continuous ball committor is its Gibbs energy. -/
theorem committor_flux_mass_eq_energy (U : MorsePotential d)
    (m : 𝓔) (r : ℝ) (hr : 0 < r) (B : Set 𝓔) (hB : IsMinimumBallTarget U B)
    (hdisj : Disjoint (closedBall m r) B) (ε : Ioc (0 : ℝ) 1)
    (q : 𝓔 → ℝ) (g : 𝓔 → 𝓔) (hq : IsBallCommittor U.U ε (closedBall m r) B q g)
    (hc : Continuous q) : committorFluxPairing U.U ε m r q 1 = gibbsEnergy U.U ε g g := by
  obtain ⟨v, hvq, hvc, _, _, hvs, hvu, hvgen⟩ :=
    committor_exists_classical U m r hr B hB hdisj ε q g hq
  have heq : v = q := Measure.eq_of_ae_eq hvq hvc hc
  subst v
  have hBclosed : IsClosed B := by
    obtain ⟨M, radii, _, _, _, hEq⟩ := isMinimumBallTarget_iff.mp hB
    rw [hEq]
    exact (isCompact_closedBallUnion Subtype.val radii univ).isClosed
  obtain ⟨R, hrR, hR⟩ := exists_isolating_closedBall hr hBclosed hdisj
  obtain ⟨φ, hφ, hcφ, hsupp, _, hone⟩ := Poisson.smooth_cutoffs.1
    (closedBall m r) (ball m R) (isCompact_closedBall m r) isOpen_ball
    (closedBall_subset_ball hrR)
  have hφH : MemWeightedH1 U.U ε φ (gradient φ) :=
    memWeightedH1_of_smooth_compact U.smooth.continuous ε hφ hcφ
  have hφadm : IsBallCommittorAdmissible U.U ε (closedBall m r) B φ (gradient φ) := by
    refine ⟨hφH, ae_of_all _ fun x hx => hone.self_of_nhdsSet x hx, ?_⟩
    refine ae_of_all _ fun x hx => image_eq_zero_of_notMem_tsupport ?_
    intro hxs
    exact hR (ball_subset_closedBall (hsupp hxs)) hx
  calc
    committorFluxPairing U.U ε m r q 1 = gibbsEnergy U.U ε g (gradient φ) :=
      committor_flux_eq_lifting_pairing U.U U.smooth U.dim_pos ε m hr hrR
        hBclosed hR q g hq.1.1.1 hvs hvu hvgen φ hφ hsupp hone
    _ = gibbsEnergy U.U ε g g :=
      committor_lifting_energy_eq U.U U.smooth.continuous.measurable ε
        (closedBall m r) B q g hq φ (gradient φ) hφadm

/-- The outgoing flux of the specified committor is a finite nonnegative boundary measure
whose mass is the committor energy. -/
theorem exists_committor_flux_measure {d : ℕ} (U : MorsePotential d)
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) (ε : Ioc (0 : ℝ) 1)
    (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hq : IsBallCommittor U.U ε (A.ball P.m) (absorbingSet P) q g)
    (hr : Continuous q ∧ EqOn q 1 (A.ball P.m) ∧ EqOn q 0 (absorbingSet P) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) q (A.ball P.m ∪ absorbingSet P)ᶜ ∧
      EyringKramer.Poisson.SmoothUpTo q (A.ball P.m ∪ absorbingSet P)ᶜ
        (frontier ((A.ball P.m ∪ absorbingSet P)ᶜ))) :
    ∃ η : Measure (EuclideanSpace ℝ (Fin d)), IsFiniteMeasure η ∧
      η (frontier (A.ball P.m))ᶜ = 0 ∧
      (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, Continuous φ →
        (∫ x, φ x ∂η) = committorFluxPairing U.U ε P.m.val (A.radius P.m) q φ) ∧
      η.real (frontier (A.ball P.m)) = gibbsEnergy U.U ε g g := by
  have hdisj : Disjoint (A.ball P.m) (absorbingSet P) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact one_ne_zero ((hr.2.1 hx).symm.trans (hr.2.2.1 hy))
  have hB := Geometry.absorbingSet_isMinimumBallTarget P
  have hae := committor_ae_mem_unit_interval U P.m.val (A.radius P.m)
    (A.radius_pos P.m) (absorbingSet P) hB hdisj ε q g hq
  have hle : ∀ x : EuclideanSpace ℝ (Fin d), q x ≤ 1 := by
    have hu := ContinuousOn.le_of_ae_le isOpen_univ hr.1.continuousOn
      continuousOn_const (ae_restrict_of_ae (hae.mono fun _ hx => hx.2))
    exact fun x => hu x (mem_univ x)
  obtain ⟨η, hη, hsupp, hpair, hmass⟩ :=
    exists_committor_boundary_measure U.U U.smooth.continuous ε P.m.val
      (A.radius_pos P.m) (isClosed_absorbingSet P) hdisj q hle hr.2.1 hr.2.2.2.2
  refine ⟨η, hη, hsupp, fun φ _ => hpair φ, ?_⟩
  exact hmass.trans (committor_flux_mass_eq_energy U P.m.val (A.radius P.m)
    (A.radius_pos P.m) (absorbingSet P) hB hdisj ε q g hq hr.1)

/-- The outgoing flux paired with the continuous Poisson solution equals both the mixed
Gibbs energy and the exterior Gibbs load of the specified committor. -/
theorem committor_flux_poisson_eq {d : ℕ} (U : MorsePotential d)
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) (ε : Ioc (0 : ℝ) 1)
    (q : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hq : IsBallCommittor U.U ε (A.ball P.m) (absorbingSet P) q g)
    (hr : Continuous q ∧ EqOn q 1 (A.ball P.m) ∧ EqOn q 0 (absorbingSet P) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) q (A.ball P.m ∪ absorbingSet P)ᶜ ∧
      EyringKramer.Poisson.SmoothUpTo q (A.ball P.m ∪ absorbingSet P)ᶜ
        (frontier ((A.ball P.m ∪ absorbingSet P)ᶜ)))
    (T : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hT : IsVariationalPoisson U.U (absorbingSet P) ε T k) (hc : Continuous T) :
    committorFluxPairing U.U ε P.m.val (A.radius P.m) q T = gibbsEnergy U.U ε g k ∧
      gibbsEnergy U.U ε g k = ∫ x, q x ∂exteriorGibbs U.U ε (absorbingSet P) := by
  have hB := Geometry.absorbingSet_isMinimumBallTarget P
  have hBc := isClosed_absorbingSet P
  have hdisj : Disjoint (A.ball P.m) (absorbingSet P) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact one_ne_zero ((hr.2.1 hx).symm.trans (hr.2.2.1 hy))
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hvae, hvc, _, hvs, _⟩ :=
      variational_poisson_exists_classical U (absorbingSet P) hB ε T k hT
    have hv : v = T := Measure.eq_of_ae_eq hvae hvc hc
    subst v
    obtain ⟨w, hwq, hwc, _, _, _, _, hwgen⟩ :=
      committor_exists_classical U P.m.val (A.radius P.m) (A.radius_pos P.m)
        (absorbingSet P) hB hdisj ε q g hq
    have hw : w = q := Measure.eq_of_ae_eq hwq hwc hr.1
    subst w
    obtain ⟨R, hrR, hR⟩ := exists_isolating_closedBall (A.radius_pos P.m) hBc hdisj
    obtain ⟨ξ, hξ, hξc, hξsupp, _, hone⟩ := Poisson.smooth_cutoffs.1
      (A.ball P.m) (ball P.m.val R) (isCompact_closedBall _ _) isOpen_ball
      (closedBall_subset_ball hrR)
    let φ := fun x => ξ x * T x
    have hξB : tsupport ξ ⊆ (absorbingSet P)ᶜ :=
      hξsupp.trans (ball_subset_closedBall.trans hR)
    have hφ : ContDiff ℝ (⊤ : ℕ∞) φ := by
      simpa only [φ, smul_eq_mul] using
        hvs.contDiff_smul_of_tsupport_subset hBc.isOpen_compl hξ.contDiffOn hξB
    have hφc : HasCompactSupport φ := hξc.mul_right
    have hφsupp : tsupport φ ⊆ ball P.m.val R := tsupport_mul_subset_left.trans hξsupp
    have hφH : MemWeightedH1 U.U ε φ (gradient φ) :=
      memWeightedH1_of_smooth_compact U.smooth.continuous ε hφ hφc
    have hrem : MemWeightedH1ZeroOn U.U ε (A.ball P.m ∪ absorbingSet P)
        (T - φ) (k - gradient φ) := by
      refine ⟨⟨hT.1.1.1.sub hφH.1, hT.1.1.2.1.sub hφH.2.1,
        hT.1.1.2.2.sub hφH.2.2⟩, ?_⟩
      filter_upwards [hT.1.2] with x hx hxF
      change T x - ξ x * T x = 0
      rcases hxF with hxA | hxB
      · rw [hone.self_of_nhdsSet x hxA, one_mul, sub_self]
      · rw [hx hxB, mul_zero, sub_self]
    obtain ⟨q₀, g₀, _, hstationary, hunique⟩ :=
      committor_exists_unique U P.m.val (A.radius P.m) (A.radius_pos P.m)
        (absorbingSet P) hB hdisj ε
    have hg : g =ᵐ[gibbs U.U ε] g₀ :=
      gibbs_absolutelyContinuous U.U ε (hunique q g hq).2
    have hzero : gibbsEnergy U.U ε g (k - gradient φ) = 0 := by
      rw [gibbsEnergy, integral_congr_ae (hg.mono fun x hx => by rw [hx])]
      exact hstationary _ _ hrem
    have hik := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 (gibbs U.U ε)
      g k hq.1.1.2.2 hT.1.1.2.2).1
    have hip := (integral_and_form_cauchy_schwarz.{0, 0, 0}.1 (gibbs U.U ε)
      g (gradient φ) hq.1.1.2.2 hφH.2.2).1
    simp only [gibbsEnergy, Pi.sub_apply, inner_sub_right, integral_sub hik hip,
      mul_sub] at hzero
    have henergy : gibbsEnergy U.U ε g (gradient φ) = gibbsEnergy U.U ε g k :=
      (sub_eq_zero.mp hzero).symm
    calc
      committorFluxPairing U.U ε P.m.val (A.radius P.m) q T =
          committorFluxPairing U.U ε P.m.val (A.radius P.m) q φ := by
        apply setIntegral_congr_fun isClosed_frontier.measurableSet
        intro x hx
        dsimp only [φ]
        rw [hone.self_of_nhdsSet x (isClosed_closedBall.frontier_subset hx), one_mul]
      _ = gibbsEnergy U.U ε g (gradient φ) := by
        have hconst : TauCeti.HasWeakFDerivOn volume ⟨ball P.m.val (A.radius P.m), isOpen_ball⟩ q
            (fun _ => (0 : (EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ)) := by
          apply ((contDiffOn_const : ContDiffOn ℝ 1
            (fun _ : EuclideanSpace ℝ (Fin d) => (1 : ℝ))
            (ball P.m.val (A.radius P.m))).hasWeakFDerivOn_fderiv.congr_ae ?_).congr_ae_deriv
          · exact ae_of_all _ fun x => congrFun (fderiv_const (1 : ℝ)) x
          · exact ae_restrict_of_forall_mem isOpen_ball.measurableSet
              (fun x hx => (hr.2.1 (ball_subset_closedBall hx)).symm)
        have he : g =ᵐ[volume.restrict (ball P.m.val (A.radius P.m))] 0 :=
          ((hq.1.1.1.hasWeakFDerivOn ⟨ball P.m.val (A.radius P.m), isOpen_ball⟩).ae_eq hconst).mono
            (fun x hx => (innerSL_inj (𝕜 := ℝ)).mp (hx.trans (map_zero _).symm))
        have hclosed : g =ᵐ[volume.restrict (closedBall P.m.val (A.radius P.m))] 0 := by
          rw [volume.restrict_closedBall_eq_restrict_ball_of_ne_zero P.m.val
            (A.radius_pos P.m).ne']
          exact he
        have hgzero : ∀ᵐ x ∂gibbs U.U ε, x ∈ closedBall P.m.val (A.radius P.m) → g x = 0 :=
          gibbs_absolutelyContinuous U.U ε
            ((ae_restrict_iff' isClosed_closedBall.measurableSet).mp hclosed)
        apply flux_compact_test_pairing U.U U.smooth U.dim_pos ε P.m.val
          (A.radius_pos P.m) hrR hBc hR q g hq.1.1.1
          hr.2.2.2.1 hr.2.2.2.2 hwgen φ hφ hφsupp
        filter_upwards [hgzero] with x hx hxA
        rw [hx hxA, inner_zero_left]
      _ = gibbsEnergy U.U ε g k := henergy
  · rw [gibbsEnergy_comm]
    exact hT.2 q g ⟨hq.1.1, hq.1.2.2⟩

end Analytic

end EyringKramer.Multiwell

end
