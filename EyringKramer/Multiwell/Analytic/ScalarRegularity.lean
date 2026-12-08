/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Analytic.DirichletData
public import EyringKramer.Poisson.Objects
import EyringKramer.Poisson.Boundary
import EyringKramer.Poisson.Elliptic
import EyringKramer.Poisson.Green.Normals
import EyringKramer.Poisson.RegularityGenerator
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.PDE.Regularity.Classical
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-!
# Scalar Gibbs regularity and Green's formula

At fixed positive noise, the smooth positive Gibbs coefficient satisfies the scalar elliptic
interior estimate. Boundary charts give one-sided smoothness with prescribed local Dirichlet
data. The interior smooth representative also solves the equation pointwise.
The weighted Gauss–Green identity uses gradients taken within the closure of the domain.
-/

public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped InnerProductSpace RealInnerProductSpace Laplacian

namespace EyringKramer.Multiwell.Analytic

variable {d : ℕ}

local notation "𝓔" => EuclideanSpace ℝ (Fin d)

private theorem uniqueDiffOn_closure_of_hasC1Boundary {D : Set 𝓔}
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

private theorem contDiffOn_closure_of_smoothUpTo {D : Set 𝓔} (hD : IsOpen D)
    {f : 𝓔 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f D)
    (hbd : Poisson.SmoothUpTo f D (frontier D)) : ContDiffOn ℝ (⊤ : ℕ∞) f (closure D) := by
  intro p hp
  by_cases hpD : p ∈ D
  · exact (hf.contDiffAt (hD.mem_nhds hpD)).contDiffWithinAt
  obtain ⟨O, hO, hpO, g, hg, he⟩ := hbd p ⟨hp, hD.interior_eq.symm ▸ hpD⟩
  rw [← closure_eq_self_union_frontier] at he
  rw [← contDiffWithinAt_inter (hO.mem_nhds hpO), inter_comm]
  exact ((hg.contDiffAt (hO.mem_nhds hpO)).contDiffWithinAt :
    ContDiffWithinAt ℝ (⊤ : ℕ∞) g (O ∩ closure D) p).congr_of_mem he.symm ⟨hpO, hp⟩

private theorem divergence_gibbs_test {U w φ : 𝓔 → ℝ} {x : 𝓔}
    (hU : DifferentiableAt ℝ U x) (hw : ContDiffAt ℝ (⊤ : ℕ∞) w x)
    (hφ : DifferentiableAt ℝ φ x) (ε : Ioc (0 : ℝ) 1) :
    (∑ i : Fin d, (fderiv ℝ
      (fun y => (φ y * ((ε : ℝ) * gibbsDensity U ε y)) • gradient w y) x
      (EuclideanSpace.single i 1)) i) =
      ((ε : ℝ) * gibbsDensity U ε x) * ⟪gradient w x, gradient φ x⟫ +
        gibbsDensity U ε x * (φ x * gibbsGenerator U ε w x) := by
  let a : 𝓔 → ℝ := fun y => (ε : ℝ) * gibbsDensity U ε y
  let X : 𝓔 → 𝓔 := fun y => a y • gradient w y
  have hg := (hw.gradient_right (m := 1) (by simp)).differentiableAt one_ne_zero
  -- The weight derivative is the calculation from
  -- `Poisson.gibbs_divMatrixGradient_eq_gibbsDensity_mul_ekGenerator` for arbitrary smooth U.
  have ha : HasFDerivAt a ((ε : ℝ) • (gibbsDensity U ε x •
      ((ε : ℝ)⁻¹ • -fderiv ℝ U x))) x := by
    simpa only [a, gibbsDensity, div_eq_mul_inv, Pi.neg_apply] using
      ((hU.hasFDerivAt.neg.mul_const (ε : ℝ)⁻¹).exp).const_mul (ε : ℝ)
  have hDa : fderiv ℝ a x = -(gibbsDensity U ε x) • fderiv ℝ U x := by
    rw [ha.fderiv]
    ext v
    simp only [smul_apply, neg_apply, smul_eq_mul]
    field_simp [ε.property.1.ne']
  have hXd : DifferentiableAt ℝ X x := ha.differentiableAt.smul hg
  have htrace : LinearMap.trace ℝ 𝓔 (fderiv ℝ (fun y => φ y • X y) x).toLinearMap =
      ∑ i : Fin d, (fderiv ℝ (fun y => φ y • X y) x (EuclideanSpace.single i 1)) i := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      conj_trivial, one_mul]
    rfl
  have hfield : (fun y => (φ y * a y) • gradient w y) = fun y => φ y • X y := by
    funext y
    exact mul_smul (φ y) (a y) (gradient w y)
  change (∑ i : Fin d, (fderiv ℝ
    (fun y => (φ y * a y) • gradient w y) x (EuclideanSpace.single i 1)) i) = _
  rw [hfield, ← htrace]
  have hlap : LinearMap.trace ℝ 𝓔 (fderiv ℝ (gradient w) x).toLinearMap = Δ w x := by
    rw [TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
      TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero]
  rw [TauCeti.trace_fderiv_smul hφ hXd, show X = (fun y => a y • gradient w y) from rfl,
    TauCeti.trace_fderiv_smul ha.differentiableAt hg, hlap, hDa, ← inner_gradient_left (f := φ)]
  simp only [smul_apply, smul_eq_mul, ← inner_gradient_left (f := U), real_inner_smul_right,
    real_inner_comm (gradient φ x), gibbsGenerator, a]
  ring

private theorem outwardNormal_eq_neg_radial_of_ball_compl {D : Set 𝓔}
    (hD : Poisson.HasC1Boundary D) (hd : 1 ≤ d) {ν : 𝓔 → 𝓔}
    (hν : Poisson.IsOutwardNormal (closure D) ν)
    {m p : 𝓔} {r : ℝ} (hr : 0 < r) (hp : p ∈ frontier (Metric.closedBall m r))
    {O : Set 𝓔} (hO : IsOpen O) (hpO : p ∈ O) (hside : O ∩ D = O ∩ (Metric.closedBall m r)ᶜ) :
    ν p = -(r⁻¹ • (p - m)) := by
  have hlocal : ∀ᶠ x in 𝓝 p, x ∈ D ↔ x ∈ (Metric.closedBall m r)ᶜ := by
    filter_upwards [hO.mem_nhds hpO] with x hx
    exact ⟨fun h => (show x ∈ O ∩ (Metric.closedBall m r)ᶜ from hside ▸ ⟨hx, h⟩).2,
      fun h => (show x ∈ O ∩ D from hside.symm ▸ ⟨hx, h⟩).2⟩
  have hpD : p ∈ frontier D := (Poisson.Green.mem_frontier_congr hlocal).mpr (by
    rwa [frontier_compl])
  have hpK : p ∈ frontier (closure D) := by
    have hm : d = d - 1 + 1 := by omega
    rw [(Poisson.Green.HasC1Boundary.isGraphDomain hD hm).frontier_closure]
    exact hpD
  obtain ⟨P, hP, hpP, f, hf, hfn, hfK, hνp⟩ := hν p hpK
  have hfc := hf.contDiffAt (hP.mem_nhds hpP)
  have hfp : f p = 0 := by
    apply le_antisymm ((hfK p hpP).mp (isClosed_closure.frontier_subset hpK))
    exact le_of_not_gt fun hneg => hpK.2 (mem_interior_iff_mem_nhds.mpr <| by
      filter_upwards [hP.mem_nhds hpP, hfc.continuousAt.eventually (eventually_lt_nhds hneg)]
        with x hx hfx
      exact (hfK x hx).mpr hfx.le)
  have hclos (x : 𝓔) (hx : x ∈ O) : x ∈ closure D ↔ x ∈ closure (Metric.closedBall m r)ᶜ :=
    ⟨fun h => closure_mono inter_subset_right (hside ▸ hO.inter_closure ⟨hx, h⟩),
      fun h => closure_mono inter_subset_right (hside.symm ▸ hO.inter_closure ⟨hx, h⟩)⟩
  let g : 𝓔 → ℝ := fun x => r ^ 2 - ‖x - m‖ ^ 2
  have hg : ContDiff ℝ 1 g :=
    contDiff_const.sub ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  have hpr : ‖p - m‖ = r := by
    simpa only [Metric.mem_sphere, dist_eq_norm] using Metric.frontier_closedBall_subset_sphere hp
  have hgp : g p = 0 := by simp only [g, hpr, sub_self]
  have hgradg : gradient g p = -((2 : ℝ) • (p - m)) := by
    rw [show g = -(fun x : 𝓔 => ‖x - m‖ ^ 2 + -(r ^ 2)) from
      funext fun _ => by dsimp only [g, Pi.neg_apply]; ring,
      TauCeti.gradient_neg, TauCeti.gradient_add_const, TauCeti.gradient_norm_sq_sub]
  have hgn : gradient g p ≠ 0 := by
    rw [hgradg, neg_ne_zero, smul_ne_zero_iff]
    exact ⟨two_ne_zero, norm_ne_zero_iff.mp (hpr ▸ hr.ne')⟩
  have hfg : ∀ᶠ x in 𝓝 p, f x ≤ 0 ↔ g x ≤ 0 := by
    filter_upwards [hP.mem_nhds hpP, hO.mem_nhds hpO] with x hxP hxO
    rw [← hfK x hxP, hclos x hxO, closure_compl, interior_closedBall m hr.ne']
    change x ∉ Metric.ball m r ↔ r ^ 2 - ‖x - m‖ ^ 2 ≤ 0
    rw [Metric.mem_ball, dist_eq_norm, not_lt, sub_nonpos, sq_le_sq₀ hr.le (norm_nonneg _)]
  rw [hνp, Poisson.Green.normalized_gradient_eq_of_sublevel_germ
    (hfc.differentiableAt one_ne_zero) (hg.differentiable one_ne_zero p) hfp hgp hfn hgn hfg,
    hgradg, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hpr,
    smul_neg, smul_smul]
  congr 2
  field_simp [hr.ne']

/-- Green's formula for the Gibbs energy, with the inward radial normal on a removed ball
and counting measure in dimension one. -/
theorem gibbs_green_identity (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (hd : 1 ≤ d) (ε : Ioc (0 : ℝ) 1)
    (D : Set (EuclideanSpace ℝ (Fin d))) (hD : IsSmoothBoundedOpen D)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν : Poisson.IsOutwardNormal (closure D) ν) (w φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w D) (hwbd : Poisson.SmoothUpTo w D (frontier D))
    (hφ : ContDiffOn ℝ (⊤ : ℕ∞) φ D) (hφbd : Poisson.SmoothUpTo φ D (frontier D)) :
    let gw := fun x => gradientWithin w (closure D) x
    gibbsEnergyOn U ε D gw (fun x => gradientWithin φ (closure D) x) =
      -(∫ x in D, φ x * gibbsGenerator U ε w x ∂gibbs U ε) +
        (∫ x in frontier D, φ x * ((ε : ℝ) * gibbsDensity U ε x) * ⟪gw x, ν x⟫ ∂μHE[d - 1]) ∧
      (∀ (m : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r →
        ∀ p ∈ frontier (Metric.closedBall m r),
          (∃ O : Set (EuclideanSpace ℝ (Fin d)),
            IsOpen O ∧ p ∈ O ∧ O ∩ D = O ∩ (Metric.closedBall m r)ᶜ) →
          ν p = -(r⁻¹ • (p - m))) ∧
      (d = 1 → (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) = Measure.count) := by
  have hC1 : Poisson.HasC1Boundary D := by
    refine ⟨hD.1, hD.2.1, fun p hp => ?_⟩
    obtain ⟨O, hO, hpO, ψ, hψ, hgrad, hside⟩ := hD.2.2 p hp
    exact ⟨O, hO, hpO, ψ, (hψ.of_le (by simp)).contDiffOn, hgrad, hside⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · let gw := gradientWithin w (closure D)
    let gφ := gradientWithin φ (closure D)
    let ρ := gibbsDensity U ε
    let a : 𝓔 → ℝ := fun x => (ε : ℝ) * ρ x
    let F : 𝓔 → 𝓔 := fun x => (φ x * a x) • gw x
    let A : 𝓔 → ℝ := fun x => a x * ⟪gw x, gφ x⟫
    let B : 𝓔 → ℝ := fun x => ρ x * (φ x * gibbsGenerator U ε w x)
    let div (x : 𝓔) := ∑ i : Fin d, (fderiv ℝ F x (EuclideanSpace.single i 1)) i
    have huniq := uniqueDiffOn_closure_of_hasC1Boundary hC1
    have hwc := contDiffOn_closure_of_smoothUpTo hC1.1 hw hwbd
    have hφc := contDiffOn_closure_of_smoothUpTo hC1.1 hφ hφbd
    have hgrad {f : 𝓔 → ℝ} (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (closure D)) :
        ContDiffOn ℝ (⊤ : ℕ∞) (gradientWithin f (closure D)) (closure D) :=
      (InnerProductSpace.toDual ℝ 𝓔).symm.contDiff.comp_contDiffOn
        (hf.fderivWithin huniq (by simp))
    have hra : ContDiff ℝ (⊤ : ℕ∞) a := contDiff_const.mul (hU.neg.div_const (ε : ℝ)).exp
    have hF : ContDiffOn ℝ 1 F (closure D) :=
      ((hφc.mul hra.contDiffOn).smul (hgrad hwc)).of_le (by simp)
    have hnhds {x : 𝓔} (hx : x ∈ D) : closure D ∈ 𝓝 x :=
      mem_of_superset (hC1.1.mem_nhds hx) subset_closure
    have hgEq (f : 𝓔 → ℝ) {x : 𝓔} (hx : x ∈ D) :
        gradientWithin f (closure D) x = gradient f x := by
      rw [gradientWithin, gradient, fderivWithin_of_mem_nhds (hnhds hx)]
    have hdiv : EqOn div (A + B) D := by
      intro x hx
      have hF' : F =ᶠ[𝓝 x] fun y => (φ y * a y) • gradient w y := by
        filter_upwards [hC1.1.mem_nhds hx] with y hy
        simp only [F, gw, hgEq w hy]
      dsimp only [div, Pi.add_apply, A, B, gw, gφ]
      rw [hF'.fderiv_eq, hgEq w hx, hgEq φ hx]
      exact divergence_gibbs_test (hU.differentiable (by simp) x)
        (hw.contDiffAt (hC1.1.mem_nhds hx))
        ((hφ.contDiffAt (hC1.1.mem_nhds hx)).differentiableAt (by simp)) ε
    have hK := hC1.2.1.isCompact_closure
    have hAi : IntegrableOn A D :=
      (hra.continuous.continuousOn.mul ((hgrad hwc).continuousOn.inner (𝕜 := ℝ)
        (hgrad hφc).continuousOn)).integrableOn_compact hK |>.mono_set subset_closure
    have hdivi : IntegrableOn div D := by
      have hcont : ContinuousOn
          (fun x => ∑ i : Fin d, (fderivWithin ℝ F (closure D) x (EuclideanSpace.single i 1)) i)
          (closure D) := by
        apply continuousOn_finsetSum
        intro i _
        exact (EuclideanSpace.proj i).continuous.comp_continuousOn
          ((hF.continuousOn_fderivWithin huniq le_rfl).clm_apply continuousOn_const)
      apply ((hcont.integrableOn_compact hK).mono_set subset_closure).congr_fun
      · intro x hx
        simp only [div, fderivWithin_of_mem_nhds (hnhds hx)]
      · exact hC1.1.measurableSet
    have hBi : IntegrableOn B D := by
      apply (hdivi.sub hAi).congr_fun
      · intro x hx
        change div x - A x = B x
        rw [hdiv hx, Pi.add_apply, add_sub_cancel_left]
      · exact hC1.1.measurableSet
    have hρ := (continuous_gibbsDensity hU.continuous ε).measurable
    have hweight (f : 𝓔 → ℝ) :
        (∫ x in D, f x ∂gibbs U ε) = ∫ x in D, ρ x * f x := by
      rw [gibbs_eq_withDensity, restrict_withDensity hC1.1.measurableSet,
        TauCeti.MeasureTheory.integral_withDensity_ofReal hρ.aemeasurable
          (Eventually.of_forall fun x => (gibbsDensity_pos U ε x).le)]
      rfl
    have hsum : (∫ x in D, A x) + (∫ x in D, B x) =
        ∫ x in frontier D, (φ x * a x) * ⟪gw x, ν x⟫ ∂μHE[d - 1] := by
      rw [← integral_add hAi hBi]
      calc
        _ = ∫ x in D, div x := setIntegral_congr_fun hC1.1.measurableSet hdiv.symm
        _ = ∫ x in frontier D, ⟪F x, ν x⟫ ∂μHE[d - 1] := Poisson.gauss_green D hC1 ν hν F hF
        _ = _ := by simp only [F, real_inner_smul_left]
    rw [gibbsEnergyOn, hweight, hweight, ← integral_const_mul]
    simpa only [A, B, a, ρ, gw, gφ, mul_assoc, sub_eq_neg_add] using
      (eq_sub_of_add_eq hsum)
  · intro m r hr p hp hO
    obtain ⟨O, hO, hpO, hside⟩ := hO
    exact outwardNormal_eq_neg_radial_of_ball_compl hC1 hd hν hr hp hO hpO hside
  · intro he
    rw [he, Nat.sub_self]
    ext s hs
    rw [TauCeti.euclideanHausdorffMeasure_zero_apply, Measure.count_apply hs]

-- Adapted from the Apache-2.0 proof of
-- `EyringKramer.Poisson.gibbsDensity_mul_ekGenerator_eq_neg_of_isWeakEllipticSolution`.
-- Here the coefficient is only smooth on W, and the representative may differ a.e.
private theorem scalar_equation_of_smooth_representative
    {W : Opens 𝓔} {a f w v : 𝓔 → ℝ} {g : 𝓔 → 𝓔}
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a W)
    (hf : ContinuousOn f W) (hv : ContDiffOn ℝ (⊤ : ℕ∞) v W)
    (hvw : v =ᵐ[volume.restrict (W : Set 𝓔)] w)
    (hw : EyringKramer.Poisson.IsWeakEllipticSolution W a f w g) :
    ∀ x ∈ W, -(a x * Δ v x + ⟪gradient a x, gradient v x⟫) = f x := by
  let M := fun x => a x • (1 : Matrix (Fin d) (Fin d) ℝ)
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hgrad : ContDiffOn ℝ (⊤ : ℕ∞) (gradient v) W :=
    (InnerProductSpace.toDual ℝ 𝓔).symm.contDiff.comp_contDiffOn
      (hv.fderiv_of_isOpen W.isOpen (by simp))
  have hflux (i : Fin d) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => TauCeti.PDE.matrixBilinearForm (M x) (b i) (gradient v x)) W := by
    simpa only [M, TauCeti.PDE.matrixBilinearForm_smul_one_apply,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      ha.mul (hgrad.inner ℝ (contDiffOn_const (c := b i)))
  let D := TauCeti.PDE.divMatrixGradient M v
  have hD : ContinuousOn D W := by
    have hcont : ContinuousOn
        (fun x => ∑ i, fderiv ℝ
          (fun y => TauCeti.PDE.matrixBilinearForm (M y) (b i) (gradient v y)) x (b i)) W := by
      apply continuousOn_finsetSum
      intro i _
      exact ((hflux i).continuousOn_fderiv_of_isOpen W.isOpen (by simp)).clm_apply
        continuousOn_const
    apply hcont.congr
    intro x hx
    dsimp only [D]
    rw [TauCeti.PDE.divMatrixGradient_def]
    apply Finset.sum_congr rfl
    intro i _
    exact ((hflux i).differentiableOn (by simp) |>.differentiableAt
      (W.isOpen.mem_nhds hx)).lineDeriv_eq_fderiv
  have hg : g =ᵐ[volume.restrict (W : Set 𝓔)] gradient v :=
    ((hw.1.1.congr_ae hvw.symm).ae_eq
      (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hv.of_le (by simp)))).mono
        fun _ hx => (innerSL_inj (𝕜 := ℝ)).mp hx
  have henergy (φ : TestFunction W ℝ ⊤) :
      (∫ x, TauCeti.PDE.matrixBilinearForm (M x)
        (gradient (φ : 𝓔 → ℝ) x) (gradient v x)) = ∫ x, f x * φ x := by
    have he := hw.2 φ φ.contDiff φ.hasCompactSupport φ.tsupport_subset
    have hfull : (∫ x in W, TauCeti.PDE.matrixBilinearForm (M x)
        (gradient (φ : 𝓔 → ℝ) x) (gradient v x)) =
        ∫ x, TauCeti.PDE.matrixBilinearForm (M x)
          (gradient (φ : 𝓔 → ℝ) x) (gradient v x) := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [TauCeti.gradient_of_notMem_tsupport (fun hs => hx (φ.tsupport_subset hs)),
        map_zero, zero_apply]
    rw [← hfull]
    calc
      _ = ∫ x in W, a x * ⟪g x, gradient (φ : 𝓔 → ℝ) x⟫ := by
        apply integral_congr_ae
        filter_upwards [hg] with x hx
        rw [hx, TauCeti.PDE.matrixBilinearForm_smul_one_apply]
        congr 1
      _ = ∫ x, f x * φ x := he.trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [φ.zero_on_compl hx, Pi.zero_apply, mul_zero])
  have htest (φ : TestFunction W ℝ ⊤) : (∫ x, φ x * (D x + f x)) = 0 := by
    have hi := TauCeti.PDE.integral_matrixBilinearForm_gradient_eq_neg_integral_divMatrixGradient
      (mu := volume) (fun i => (hflux i).of_le (by simp)) φ
    rw [henergy φ] at hi
    have hDi := φ.integrable_smul (hD.locallyIntegrableOn (μ := volume) W.isOpen.measurableSet)
    have hfi := φ.integrable_smul (hf.locallyIntegrableOn (μ := volume) W.isOpen.measurableSet)
    simp only [smul_eq_mul] at hDi hfi
    simp_rw [mul_add]
    rw [integral_add hDi hfi]
    have hcomm : (∫ x, φ x * f x) = ∫ x, f x * φ x :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
    rw [hcomm]
    change (∫ x, φ x * D x) + (∫ x, f x * φ x) = 0
    rw [add_comm]
    exact eq_neg_iff_add_eq_zero.mp hi
  have hazero : ∀ᵐ x, x ∈ W → D x + f x = 0 :=
    W.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hD.add hf).locallyIntegrableOn W.isOpen.measurableSet) fun φ hφ hc hs => by
        simpa only [smul_eq_mul, TestFunction.coe_mk] using htest ⟨φ, hφ, hc, hs⟩
  have hpoint : EqOn (fun x => D x + f x) 0 W :=
    Measure.eqOn_open_of_ae_eq
      ((ae_restrict_iff' W.isOpen.measurableSet).2 hazero) W.isOpen
      (hD.add hf) continuousOn_const
  intro x hx
  have hfd : DifferentiableAt ℝ (fderiv ℝ v) x :=
    ((hv.fderiv_of_isOpen W.isOpen
      (by simp : (1 : WithTop ℕ∞) + 1 ≤ ↑(⊤ : ℕ∞))).differentiableOn
      one_ne_zero).differentiableAt (W.isOpen.mem_nhds hx)
  have hzero := hpoint hx
  dsimp only [D, M, Pi.zero_apply] at hzero
  rw [EyringKramer.Poisson.scalar_divMatrixGradient_eq
    ((ha.differentiableOn (by simp)).differentiableAt (W.isOpen.mem_nhds hx)) hfd] at hzero
  exact neg_eq_iff_add_eq_zero.mpr hzero

/-- At fixed positive noise, a weak scalar Gibbs solution has a smooth classical
representative and uniform interior derivative estimates on each compact subset. -/
theorem scalar_gibbs_interior_estimate (_hd : 1 ≤ d)
    (W : Opens 𝓔) (U : 𝓔 → ℝ) (hU : ContDiffOn ℝ (⊤ : ℕ∞) U W)
    (ε : ℝ) (hε : 0 < ε) (K : Set 𝓔) (hK : IsCompact K) (hKW : K ⊆ (W : Set 𝓔))
    (j : ℕ) :
    ∃ O : Opens 𝓔, K ⊆ (O : Set 𝓔) ∧ IsCompact (closure (O : Set 𝓔)) ∧
      closure (O : Set 𝓔) ⊆ (W : Set 𝓔) ∧ ∃ C > 0,
        ∀ (f w : 𝓔 → ℝ) (g : 𝓔 → 𝓔), ContDiffOn ℝ (⊤ : ℕ∞) f W →
          EyringKramer.Poisson.IsWeakEllipticSolution W
            (fun x => ε * Real.exp (-U x / ε)) f w g →
          ∃ v : 𝓔 → ℝ, v =ᵐ[volume.restrict (W : Set 𝓔)] w ∧
            ContDiffOn ℝ (⊤ : ℕ∞) v W ∧
            (∀ x ∈ W, -(ε * Real.exp (-U x / ε) * Δ v x +
              ⟪gradient (fun x => ε * Real.exp (-U x / ε)) x, gradient v x⟫) = f x) ∧
            ∀ x ∈ K, ‖iteratedFDeriv ℝ j v x‖ ≤ C *
              (Real.sqrt (∫ y in O, (w y)^2) +
                ∑ i ∈ Finset.range (j + d + 2),
                  sSup ((fun y => ‖iteratedFDeriv ℝ i f y‖) '' closure (O : Set 𝓔))) := by
  have ha : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ε * Real.exp (-U x / ε)) W :=
    contDiffOn_const.mul ((hU.neg.div_const ε).exp)
  obtain ⟨O, hKO, hO, hOW, C, hC, hbound⟩ :=
    EyringKramer.Poisson.scalar_elliptic_interior_regularity W _ ha
      (fun x _ => mul_pos hε (Real.exp_pos _)) K hK hKW j
  refine ⟨O, hKO, hO, hOW, C, hC, ?_⟩
  intro f w g hf hw
  obtain ⟨v, hv, hvw, hvbound⟩ := hbound f w g hf hw
  exact ⟨v, hvw, hv,
    scalar_equation_of_smooth_representative ha hf.continuousOn hv hvw hw, hvbound⟩

/-- Apply the relatively open boundary theorem after extending the data off the open side.
Only values on `W` enter the weak equation and its trace condition. -/
private theorem scalar_boundary_patch
    (W : Opens 𝓔) {O : Set 𝓔} (hO : IsOpen O) {p : 𝓔}
    (hpO : p ∈ O) (hpW : p ∈ frontier (W : Set 𝓔))
    {ψ : 𝓔 → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hgrad : ∀ x ∈ O, gradient ψ x ≠ 0)
    (hside : ∀ x ∈ O, x ∈ W ↔ ψ x < 0)
    (a f b A F B w : 𝓔 → ℝ) (g : 𝓔 → 𝓔)
    (ha : ContDiffOn ℝ (⊤ : ℕ∞) a W)
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f W)
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A O)
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F O)
    (hB : ContDiffOn ℝ (⊤ : ℕ∞) B O)
    (hAa : EqOn A a (O ∩ (W : Set 𝓔)))
    (hFf : EqOn F f (O ∩ (W : Set 𝓔)))
    (hBb : EqOn B b (O ∩ (W : Set 𝓔)))
    (hpos : ∀ x ∈ W, 0 < a x) (hApos : ∀ x ∈ O, 0 < A x)
    (hw : EyringKramer.Poisson.IsWeakEllipticSolution W a f w g)
    (hb : ∀ χ : 𝓔 → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → HasCompactSupport χ →
      tsupport χ ⊆ O → ∃ z : TauCeti.W1p0 volume W 2,
        (TauCeti.W1p.value (z : TauCeti.W1p volume W 2) : 𝓔 → ℝ)
          =ᵐ[volume.restrict (W : Set 𝓔)] fun x => χ x * (w x - b x)) :
    ∃ (J : Opens 𝓔) (q : 𝓔 → ℝ), p ∈ J ∧ ContDiffOn ℝ (⊤ : ℕ∞) q J ∧
      (J : Set 𝓔) ⊆ O ∧ EqOn q B ((J : Set 𝓔) ∩ frontier (W : Set 𝓔)) ∧
      q =ᵐ[volume.restrict (W ⊓ J : Opens 𝓔)] w := by
  classical
  let Γ := O ∩ frontier (W : Set 𝓔)
  let a' := (W : Set 𝓔).piecewise a A
  let f' := (W : Set 𝓔).piecewise f F
  let b' := (W : Set 𝓔).piecewise b B
  have haW : EqOn a' a W := piecewise_eqOn _ _ _
  have hfW : EqOn f' f W := piecewise_eqOn _ _ _
  have hbW : EqOn b' b W := piecewise_eqOn _ _ _
  have hext {k K : 𝓔 → ℝ} (he : EqOn K k (O ∩ (W : Set 𝓔))) :
      EqOn ((W : Set 𝓔).piecewise k K) K O :=
    (Set.eqOn_piecewise (W : Set 𝓔)).mpr ⟨he.symm, fun _ _ => rfl⟩
  have haO : EqOn a' A O := hext hAa
  have hfO : EqOn f' F O := hext hFf
  have hbO : EqOn b' B O := hext hBb
  have hup {k : 𝓔 → ℝ} (hk : ContDiffOn ℝ (⊤ : ℕ∞) k O) :
      EyringKramer.Poisson.SmoothUpTo k W Γ :=
    fun _ hx => ⟨O, hO, hx.1, k, hk, fun _ _ => rfl⟩
  have hbd : ∀ x ∈ Γ, ∃ P : Set 𝓔, IsOpen P ∧ x ∈ P ∧ ∃ φ : 𝓔 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ (∀ y ∈ P, gradient φ y ≠ 0) ∧
      (∀ y ∈ P, y ∈ W ↔ φ y < 0) ∧
      (∀ y ∈ P ∩ frontier (W : Set 𝓔), y ∈ Γ) :=
    fun _ hx => ⟨O, hO, hx.1, ψ, hψ, hgrad, hside, fun _ hy => hy⟩
  have hlow : ∀ x ∈ Γ, ∃ P ∈ 𝓝 x, ∃ c : ℝ,
      0 < c ∧ ∀ y ∈ P ∩ (W : Set 𝓔), c ≤ a' y := by
    intro x hx
    have hc : 0 < A x / 2 := half_pos (hApos x hx.1)
    have he : ∀ᶠ y in 𝓝 x, A x / 2 < A y :=
      (hA.continuousOn.continuousAt (hO.mem_nhds hx.1)).eventually
        (lt_mem_nhds (half_lt_self (hApos x hx.1)))
    refine ⟨O ∩ {y | A x / 2 < A y}, inter_mem (hO.mem_nhds hx.1) he,
      A x / 2, hc, fun y hy => ?_⟩
    rw [haO hy.1.1]
    exact hy.1.2.le
  have hw' : EyringKramer.Poisson.IsWeakEllipticSolution W a' f' w g := by
    refine ⟨hw.1, fun φ hφ hc hs => ?_⟩
    calc
      _ = ∫ x in W, a x * ⟪g x, gradient φ x⟫ :=
        setIntegral_congr_fun W.isOpen.measurableSet fun x hx => by rw [haW hx]
      _ = ∫ x in W, f x * φ x := hw.2 φ hφ hc hs
      _ = ∫ x in W, f' x * φ x :=
        setIntegral_congr_fun W.isOpen.measurableSet fun x hx => by rw [hfW hx]
  have hb' : EyringKramer.Poisson.HasLocalDirichletData W Γ w b' := by
    intro x hx
    refine ⟨O, hO, hx.1, fun χ hχ hc hs => ?_⟩
    obtain ⟨z, hz⟩ := hb χ hχ hc hs
    refine ⟨z, hz.trans ?_⟩
    filter_upwards [ae_restrict_mem W.isOpen.measurableSet] with y hy
    rw [hbW hy]
  obtain ⟨v, hvw, hvup, hvb⟩ := EyringKramer.Poisson.scalar_elliptic_boundary_regularity
    W Γ inter_subset_right hbd a' f' b' w g (ha.congr haW) (hf.congr hfW)
    (hup (hA.congr haO)) (hup (hF.congr hfO)) (hup (hB.congr hbO))
    (fun x hx => (haW hx).symm ▸ hpos x hx) hlow hw' hb'
  obtain ⟨J, hJ, hpJ, q, hq, hqv⟩ := hvup p ⟨hpO, hpW⟩
  let K : Opens 𝓔 := ⟨J ∩ O, hJ.inter hO⟩
  refine ⟨K, q, ⟨hpJ, hpO⟩, hq.mono inter_subset_left, inter_subset_right, ?_, ?_⟩
  · intro x hx
    have hxΓ : x ∈ Γ := ⟨hx.1.2, hx.2⟩
    exact (hqv ⟨hx.1.1, Or.inr hxΓ⟩).trans ((hvb x hxΓ).trans (hbO hx.1.2))
  · filter_upwards [ae_restrict_mem (W ⊓ K).isOpen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hvw] with x hx he
    exact (hqv ⟨hx.2.1, Or.inl hx.1⟩).trans he

/-- A weak scalar Gibbs solution has a smooth representative with the prescribed data on
any smooth boundary portion, including the endpoints in dimension one. -/
theorem scalar_gibbs_boundary_regularity (hd : 1 ≤ d)
    (W : Opens 𝓔) (Γ : Set 𝓔) (hΓ : Γ ⊆ frontier (W : Set 𝓔))
    (hΓs : ∀ x ∈ Γ, ∃ O : Set 𝓔, IsOpen O ∧ x ∈ O ∧ ∃ ψ : 𝓔 → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) ψ ∧ (∀ y ∈ O, gradient ψ y ≠ 0) ∧
      (∀ y ∈ O, y ∈ W ↔ ψ y < 0))
    (ε : ℝ) (hε : 0 < ε) (U f b w : 𝓔 → ℝ) (g : 𝓔 → 𝓔)
    (hU : ContDiffOn ℝ (⊤ : ℕ∞) U W) (hf : ContDiffOn ℝ (⊤ : ℕ∞) f W)
    (hUΓ : EyringKramer.Poisson.SmoothUpTo U W Γ)
    (hfΓ : EyringKramer.Poisson.SmoothUpTo f W Γ)
    (hbΓ : EyringKramer.Poisson.SmoothUpTo b W Γ)
    (hw : EyringKramer.Poisson.IsWeakEllipticSolution W
      (fun x => ε * Real.exp (-U x / ε)) f w g)
    (hb : EyringKramer.Poisson.HasLocalDirichletData W Γ w b) :
    ∃ v : 𝓔 → ℝ, v =ᵐ[volume.restrict (W : Set 𝓔)] w ∧
      ContDiffOn ℝ (⊤ : ℕ∞) v W ∧ EyringKramer.Poisson.SmoothUpTo v W Γ ∧
      EqOn v b Γ := by
  classical
  have ha : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => ε * Real.exp (-U x / ε)) W :=
    contDiffOn_const.mul ((hU.neg.div_const ε).exp)
  obtain ⟨_, _, _, _, _, _, hregular⟩ :=
    scalar_gibbs_interior_estimate hd W U hU ε hε ∅ isCompact_empty (empty_subset _) 0
  obtain ⟨v₀, hv₀w, hv₀, _, _⟩ := hregular f w g hf hw
  have hlocal (p : 𝓔) (hp : p ∈ Γ) : ∃ (J : Opens 𝓔) (q : 𝓔 → ℝ), p ∈ J ∧
      ContDiffOn ℝ (⊤ : ℕ∞) q J ∧ EqOn q b ((J : Set 𝓔) ∩ Γ) ∧
      EqOn q v₀ (W ⊓ J : Opens 𝓔) := by
    obtain ⟨O, hO, hpO, ψ, hψ, hgrad, hside⟩ := hΓs p hp
    obtain ⟨OU, hOU, hpU, U₀, hU₀, heU⟩ := hUΓ p hp
    obtain ⟨Of, hOf, hpf, F, hF, heF⟩ := hfΓ p hp
    obtain ⟨Ob, hOb, hpb, B, hB, heB⟩ := hbΓ p hp
    obtain ⟨Ot, hOt, hpt, htrace⟩ := hb p hp
    let P := O ∩ OU ∩ Of ∩ Ob ∩ Ot
    have hP : IsOpen P := (((hO.inter hOU).inter hOf).inter hOb).inter hOt
    have hpP : p ∈ P := ⟨⟨⟨⟨hpO, hpU⟩, hpf⟩, hpb⟩, hpt⟩
    have hPO : P ⊆ O := fun _ hx => hx.1.1.1.1
    have hPU : P ⊆ OU := fun _ hx => hx.1.1.1.2
    have hPf : P ⊆ Of := fun _ hx => hx.1.1.2
    have hPb : P ⊆ Ob := fun _ hx => hx.1.2
    have hPt : P ⊆ Ot := fun _ hx => hx.2
    obtain ⟨J, q, hpJ, hq, hJP, hqB, hqw⟩ := scalar_boundary_patch W hP hpP (hΓ hp)
      hψ (fun x hx => hgrad x (hPO hx)) (fun x hx => hside x (hPO hx))
      (fun x => ε * Real.exp (-U x / ε)) f b
      (fun x => ε * Real.exp (-U₀ x / ε)) F B w g ha hf
      (contDiffOn_const.mul (((hU₀.mono hPU).neg.div_const ε).exp))
      (hF.mono hPf) (hB.mono hPb)
      (fun x hx => congrArg (fun t : ℝ => ε * Real.exp (-t / ε))
        (heU ⟨hPU hx.1, Or.inl hx.2⟩))
      (fun x hx => heF ⟨hPf hx.1, Or.inl hx.2⟩)
      (fun x hx => heB ⟨hPb hx.1, Or.inl hx.2⟩)
      (fun x _ => mul_pos hε (Real.exp_pos _))
      (fun x _ => mul_pos hε (Real.exp_pos _)) hw
      (fun χ hχ hc hs => htrace χ hχ hc (hs.trans hPt))
    refine ⟨J, q, hpJ, hq, ?_, ?_⟩
    · intro x hx
      exact (hqB ⟨hx.1, hΓ hx.2⟩).trans (heB ⟨hPb (hJP hx.1), Or.inr hx.2⟩)
    · exact Measure.eqOn_open_of_ae_eq (μ := volume)
        (hqw.trans (ae_restrict_of_ae_restrict_of_subset inter_subset_left hv₀w.symm))
        (W ⊓ J).isOpen (hq.continuousOn.mono inter_subset_right)
        (hv₀.continuousOn.mono inter_subset_left)
  let v := (W : Set 𝓔).piecewise v₀ b
  have hvW : EqOn v v₀ W := piecewise_eqOn _ _ _
  have hvΓ : EqOn v b Γ := by
    intro x hx
    apply piecewise_eq_of_notMem
    simpa only [W.isOpen.interior_eq] using (hΓ hx).2
  refine ⟨v, ?_, hv₀.congr hvW, ?_, hvΓ⟩
  · filter_upwards [ae_restrict_mem W.isOpen.measurableSet, hv₀w] with x hx he
    exact (hvW hx).trans he
  · intro p hp
    obtain ⟨J, q, hpJ, hq, hqb, he⟩ := hlocal p hp
    refine ⟨J, J.isOpen, hpJ, q, hq, fun x hx => ?_⟩
    rcases hx.2 with hxW | hxΓ
    · exact (he ⟨hxW, hx.1⟩).trans (hvW hxW).symm
    · exact (hqb ⟨hx.1, hxΓ⟩).trans (hvΓ hxΓ).symm

end EyringKramer.Multiwell.Analytic
