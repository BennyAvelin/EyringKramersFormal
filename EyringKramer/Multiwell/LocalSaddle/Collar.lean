/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.LocalSaddle.BoxDefs
import EyringKramer.Multiwell.LocalSaddle.BoxLifting
import EyringKramer.Foundations.WeakGradient
import EyringKramer.Frozen.Thm.Multiwell.HeightSaddleAxisSpec
import EyringKramer.Multiwell.Analytic.SobolevCalculus
import EyringKramer.Multiwell.Geometry.Sublevels
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Multiwell.LocalSaddle.BoxTrace
import EyringKramer.Poisson.Sobolev
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity

/-! # Axial barrier and collar estimates for the local Dirichlet minimizer -/

public noncomputable section

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Laplacian RealInnerProductSpace Topology

namespace EyringKramer.Multiwell.LocalSaddle

private abbrev X (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} {z : HeightSaddle L}

private def axial (z : HeightSaddle L) (x : X d) : ℝ := ⟪x - z.val, z.axis⟫

private theorem axial_smooth : ContDiff ℝ (⊤ : ℕ∞) (axial z) :=
  (contDiff_id.sub contDiff_const).inner ℝ contDiff_const

private theorem axial_hasFDerivAt (x : X d) :
    HasFDerivAt (axial z) (innerSL ℝ z.axis) x := by
  rw [show axial z = fun y : X d => innerSL ℝ z.axis y - innerSL ℝ z.axis z.val by
    funext y
    rw [← map_sub, innerSL_apply_apply]
    exact real_inner_comm _ _]
  exact (innerSL ℝ z.axis).hasFDerivAt.sub_const _

private theorem axial_ne_zero_of_cut (N : SaddleBox z) {x : X d}
    (hx : N.r / 256 < (saddleQuadratics z x).1) : axial z x ≠ 0 := by
  intro he
  change N.r / 256 < z.lam * axial z x ^ 2 / 2 at hx
  rw [he, zero_pow (by decide), mul_zero, zero_div] at hx
  exact (not_lt_of_ge (div_nonneg N.radius_pos.le (by norm_num))) hx

private def barrierSlope (z : HeightSaddle L) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  -(3 * z.lam / (4 * (ε : ℝ)))

private theorem barrier_smooth (N : SaddleBox z) (ε : Ioc (0 : ℝ) 1) :
    ContDiff ℝ (⊤ : ℕ∞) (barrier N ε) :=
  (contDiff_const.mul
    (((contDiff_const.mul ((axial_smooth (z := z)).pow 2)).div_const 2).sub
      contDiff_const) |>.div_const _).exp

private theorem barrier_gradient (N : SaddleBox z) (ε : Ioc (0 : ℝ) 1) (x : X d) :
    gradient (barrier N ε) x =
      (barrierSlope z ε * axial z x * barrier N ε x) • z.axis := by
  have he : barrier N ε = fun y =>
      Real.exp (barrierSlope z ε / 2 * axial z y ^ 2 + 3 * (N.r / 256) / (4 * (ε : ℝ))) := by
    funext y
    unfold barrier barrierSlope
    change Real.exp (-3 * (z.lam * axial z y ^ 2 / 2 - N.r / 256) / (4 * (ε : ℝ))) = _
    congr 1
    ring
  have hd := (((axial_hasFDerivAt (z := z) x).pow 2).const_mul
    (barrierSlope z ε / 2)).add_const (3 * (N.r / 256) / (4 * (ε : ℝ)))
  rw [he, gradient, hd.exp.fderiv, map_smul, map_smul, map_smul,
    show (innerSL ℝ z.axis) = toDual ℝ (X d) z.axis from rfl,
    LinearIsometryEquiv.symm_apply_apply]
  simp only [nsmul_eq_mul, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by decide, pow_one,
    smul_smul]
  congr 1
  ring

private theorem barrier_coefficient_derivative (N : SaddleBox z) (ε : Ioc (0 : ℝ) 1)
    (x : X d) :
    fderiv ℝ (fun y => barrierSlope z ε * axial z y * barrier N ε y) x z.axis =
      (barrierSlope z ε + (barrierSlope z ε * axial z x) ^ 2) * barrier N ε x := by
  have he : ⟪z.axis, z.axis⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, z.axis_spec.2.1, one_pow]
  have hV := (barrier_smooth N ε).differentiable (by simp) x
  have hd := ((axial_hasFDerivAt (z := z) x).const_mul (barrierSlope z ε)).mul
    hV.hasFDerivAt
  change fderiv ℝ ((fun y => barrierSlope z ε * axial z y) * barrier N ε) x z.axis = _
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, he, mul_one]
  rw [← inner_gradient_left, barrier_gradient, real_inner_smul_left, he, mul_one]
  ring

private theorem barrier_generator (N : SaddleBox z) (ε : Ioc (0 : ℝ) 1) (x : X d) :
    gibbsGenerator U.U ε (barrier N ε) x =
      ((ε : ℝ) * (barrierSlope z ε + (barrierSlope z ε * axial z x) ^ 2) -
        barrierSlope z ε * axial z x * fderiv ℝ U.U x z.axis) * barrier N ε x := by
  have hc : DifferentiableAt ℝ (fun y => barrierSlope z ε * axial z y * barrier N ε y) x :=
    (((axial_hasFDerivAt (z := z) x).const_mul _).mul
      ((barrier_smooth N ε).differentiable (by simp) x).hasFDerivAt).differentiableAt
  have hgrad := funext (barrier_gradient N ε)
  rw [gibbsGenerator, TauCeti.laplacian_eq_trace_iteratedGradientChain_one,
    TauCeti.iteratedGradientChain_succ, TauCeti.iteratedGradientChain_zero, hgrad,
    TauCeti.trace_fderiv_smul_const hc, barrier_coefficient_derivative,
    real_inner_smul_right, ← inner_gradient_left]
  ring

private theorem barrier_generator_neg (N : SaddleBox z) (ε : Ioc (0 : ℝ) 1)
    {x : X d} (hx : x ∈ N.domain) (ha : N.r / 256 < (saddleQuadratics z x).1) :
    gibbsGenerator U.U ε (barrier N ε) x < 0 := by
  let s := axial z x
  let D := fderiv ℝ U.U x z.axis
  have hs : s ≠ 0 := axial_ne_zero_of_cut N ha
  have hd := N.derivative x ha.le hx.1.le hx.2.le
  change (SignType.sign s : ℝ) * D ≤ -(7 / 8) * z.lam * |s| at hd
  have hprod : s * D ≤ -(7 / 8) * z.lam * s ^ 2 := by
    rcases lt_or_gt_of_ne hs with hn | hp
    · rw [sign_neg hn, SignType.coe_neg, abs_of_neg hn] at hd
      change (-1 : ℝ) * D ≤ -(7 / 8) * z.lam * -s at hd
      have hh := mul_le_mul_of_nonneg_left hd (neg_nonneg.mpr hn.le)
      nlinarith only [hh]
    · rw [sign_pos hp, abs_of_pos hp] at hd
      change (1 : ℝ) * D ≤ -(7 / 8) * z.lam * s at hd
      have hh := mul_le_mul_of_nonneg_left hd hp.le
      nlinarith only [hh]
  let a := barrierSlope z ε
  have hε := ε.property.1
  have hl := z.axis_spec.1
  have ha0 : a < 0 := neg_neg_of_pos (div_pos (mul_pos (by norm_num) hl) (by positivity))
  have hae : (ε : ℝ) * a = -(3 / 4) * z.lam := by
    dsimp [a, barrierSlope]
    field_simp [hε.ne']
  have hterm : (ε : ℝ) * a * s ^ 2 - s * D ≥ 0 := by
    rw [hae]
    nlinarith only [hprod, mul_nonneg hl.le (sq_nonneg s)]
  rw [barrier_generator]
  apply mul_neg_of_neg_of_pos _ (Real.exp_pos _)
  have hc := mul_nonpos_of_nonpos_of_nonneg ha0.le hterm
  change (ε : ℝ) * (a + (a * s) ^ 2) - a * s * D < 0
  linarith only [mul_neg_of_pos_of_neg hε ha0, hc,
    show (ε : ℝ) * (a + (a * s) ^ 2) - a * s * D =
      (ε : ℝ) * a + a * ((ε : ℝ) * a * s ^ 2 - s * D) by ring]

private theorem continuous_memLp_on_compact {F : Type*} [NormedAddCommGroup F]
    {f : X d → F} (hf : Continuous f) {K : Set (X d)} (hK : IsCompact K) :
    MemLp f 2 (volume.restrict K) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact hf.continuousOn hK hK.measurableSet
    subset_rfl 2

private theorem barrier_ge_one (N : SaddleBox z) (ε : Ioc (0 : ℝ) 1) {x : X d}
    (hx : (saddleQuadratics z x).1 ≤ N.r / 256) : 1 ≤ barrier N ε x := by
  apply Real.one_le_exp_iff.mpr
  exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num) (sub_nonpos.mpr hx))
    (mul_nonneg (by norm_num) ε.property.1.le)

private theorem barrier_weighted_derivative (N : SaddleBox z) (ε : Ioc (0 : ℝ) 1)
    (x : X d) :
    fderiv ℝ (fun y =>
      (((ε : ℝ) * gibbsDensity U.U ε y) *
        (barrierSlope z ε * axial z y * barrier N ε y))) x z.axis =
      gibbsDensity U.U ε x * gibbsGenerator U.U ε (barrier N ε) x := by
  let a := fun y => (ε : ℝ) * gibbsDensity U.U ε y
  let b := fun y => barrierSlope z ε * axial z y * barrier N ε y
  have ha : HasFDerivAt a (-(gibbsDensity U.U ε x) • fderiv ℝ U.U x) x := by
    have h := (((U.smooth.differentiable (by simp) x).hasFDerivAt.neg.mul_const
      (ε : ℝ)⁻¹).exp).const_mul (ε : ℝ)
    have he : (fun y => (ε : ℝ) * Real.exp ((-U.U) y * (ε : ℝ)⁻¹)) = a := by
      simp only [a, gibbsDensity, div_eq_mul_inv, Pi.neg_apply]
    rw [he] at h
    have hlinear : (ε : ℝ) • Real.exp ((-U.U) x * (ε : ℝ)⁻¹) •
        (ε : ℝ)⁻¹ • -fderiv ℝ U.U x = -(gibbsDensity U.U ε x) • fderiv ℝ U.U x := by
      ext y
      simp only [smul_apply, neg_apply, smul_eq_mul, Pi.neg_apply, gibbsDensity, div_eq_mul_inv]
      field_simp [ε.property.1.ne']
    rw [← hlinear]
    exact h
  have hbSmooth : ContDiff ℝ (⊤ : ℕ∞) b :=
    (contDiff_const.mul axial_smooth).mul (barrier_smooth N ε)
  have hb := hbSmooth.differentiable (by simp) x
  change fderiv ℝ (a * b) x z.axis = _
  rw [(ha.mul hb.hasFDerivAt).fderiv, add_apply, smul_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, barrier_generator]
  rw [show fderiv ℝ b x z.axis = _ from barrier_coefficient_derivative N ε x]
  dsimp only [a, b]
  ring

private theorem gibbsEnergyOn_eq_integral_density (N : SaddleBox z) (ε : Ioc (0 : ℝ) 1)
    (hN : IsOpen N.domain) (g k : X d → X d) :
    gibbsEnergyOn U.U ε N.domain g k =
      ∫ x in N.domain, ((ε : ℝ) * gibbsDensity U.U ε x) * ⟪g x, k x⟫ := by
  rw [gibbsEnergyOn, gibbs_eq_withDensity,
    restrict_withDensity hN.measurableSet,
    TauCeti.MeasureTheory.integral_withDensity_ofReal
      (continuous_gibbsDensity U.smooth.continuous ε).aemeasurable
      (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le), ← integral_const_mul]
  exact setIntegral_congr_fun hN.measurableSet fun _ _ => by simp only [smul_eq_mul, mul_assoc]

private theorem barrier_energy_ibp (N : SaddleBox z) (ε : Ioc (0 : ℝ) 1)
    (hN : IsOpen N.domain) {K : Set (X d)} (hK : IsCompact K) (hNK : N.domain ⊆ K)
    {u : X d → ℝ} {k : X d → X d} (hu : IsWeakGradient u k)
    (hu0 : ∀ᵐ x ∂volume, x ∉ N.domain → u x = 0)
    (hk0 : ∀ᵐ x ∂volume, x ∉ N.domain → k x = 0) :
    gibbsEnergyOn U.U ε N.domain (gradient (barrier N ε)) k =
      ∫ x in N.domain, -(gibbsDensity U.U ε x * gibbsGenerator U.U ε (barrier N ε) x) *
        u x := by
  let a := fun x => (ε : ℝ) * gibbsDensity U.U ε x
  let b := fun x => barrierSlope z ε * axial z x * barrier N ε x
  let F := a * b
  have hF : ContDiff ℝ (⊤ : ℕ∞) F :=
    (contDiff_const.mul (U.smooth.neg.div_const _).exp).mul
      ((contDiff_const.mul (axial_smooth (z := z))).mul (barrier_smooth N ε))
  obtain ⟨χ, hχ, _, hχone, hχc, _⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (subset_univ _)
  have he (x : X d) (hx : x ∈ N.domain) : χ * F =ᶠ[𝓝 x] F :=
    (hχone x (hNK hx)).mono fun y hy => by rw [Pi.mul_apply, hy, one_mul]
  have hibp := hu.2.2 (χ * F) (hχ.mul hF) hχc.mul_right z.axis
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (hu0.mono fun x hx hxN =>
      by rw [hx hxN, zero_mul]),
    ← setIntegral_eq_integral_of_ae_compl_eq_zero (hk0.mono fun x hx hxN =>
      by rw [hx hxN, inner_zero_left, zero_mul])] at hibp
  have hl : (∫ x in N.domain, u x * fderiv ℝ (χ * F) x z.axis) =
      ∫ x in N.domain, u x *
        (gibbsDensity U.U ε x * gibbsGenerator U.U ε (barrier N ε) x) := by
    refine setIntegral_congr_fun hN.measurableSet fun x hx => ?_
    rw [(he x hx).fderiv_eq, show fderiv ℝ F x z.axis = _ from
      barrier_weighted_derivative N ε x]
  have hr : (∫ x in N.domain, ⟪k x, z.axis⟫ * (χ * F) x) =
      gibbsEnergyOn U.U ε N.domain (gradient (barrier N ε)) k := by
    rw [gibbsEnergyOn_eq_integral_density N ε hN]
    refine setIntegral_congr_fun hN.measurableSet fun x hx => ?_
    rw [(he x hx).eq_of_nhds, barrier_gradient, real_inner_smul_left, real_inner_comm (k x)]
    dsimp only [F, a, b, Pi.mul_apply]
    ring
  rw [hl, hr] at hibp
  rw [← neg_neg (gibbsEnergyOn _ _ _ _ _), ← hibp, ← integral_neg]
  exact setIntegral_congr_fun hN.measurableSet fun x _ => by ring

private theorem signed_variation_le_barrier (N : SaddleBox z) (ε : Ioc (0 : ℝ) 1)
    {v : X d → ℝ} {g : X d → X d} (hv : MemVariation N v g)
    (hq : ∀ᵐ x ∂volume.restrict N.domain, lifting N x + v x ∈ Icc (0 : ℝ) 1)
    (hstat : ∀ (u : X d → ℝ) (k : X d → X d), MemVariation N u k →
      gibbsEnergyOn U.U ε N.domain (fun x => gradient (lifting N) x + g x) k = 0)
    {c : ℝ} (hc : c = 1 ∨ c = -1) :
    ∀ᵐ x ∂volume.restrict N.domain, c * v x ≤ barrier N ε x := by
  obtain ⟨hN, _, _, _⟩ := affine_trace_class N
  obtain ⟨hvg, hvLp, hgLp, hv0⟩ := (memVariation_iff N v g).mp hv
  let V := barrier N ε
  let W := c • v - V
  let G := c • g - gradient V
  let u := fun x => max (W x) 0
  let k := {x | 0 < W x}.indicator G
  have hV := barrier_smooth N ε
  have hDV := hV.continuous_gradient (by simp)
  have hVweak : IsWeakGradient V (gradient V) :=
    Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
      (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn (hV.of_le (by simp)).contDiffOn)
  have hW : Poisson.MemH1LocOn ⊤ W G := by
    refine ⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp
      ((hvg.const_smul c).sub hVweak), fun K hK _ => ?_⟩
    exact ⟨((hvLp.const_smul c).restrict K).sub (continuous_memLp_on_compact hV.continuous hK),
      ((hgLp.const_smul c).restrict K).sub (continuous_memLp_on_compact hDV hK)⟩
  have hu := (Analytic.sobolev_parts_clip_powers U.dim_pos ⊤ W G hW).1.2.1
  have hu0 : ∀ᵐ x ∂volume, x ∉ N.domain → u x = 0 := by
    filter_upwards [hv0] with x hx hxN
    change max (c * v x - V x) 0 = 0
    rw [hx hxN, mul_zero, zero_sub]
    exact max_eq_right (neg_nonpos.mpr (show 0 ≤ V x from (Real.exp_pos _).le))
  have hk0 : ∀ᵐ x ∂volume, x ∉ N.domain → k x = 0 := by
    filter_upwards [hu0] with x hx hxN
    exact indicator_of_notMem (fun hw => (not_lt_of_ge
      (max_eq_right_iff.mp (hx hxN))) hw) _
  -- On the opposite side the signed variation is nonpositive. At the inner cut
  -- and between the cuts its upper bound is one, which the smooth exponential dominates.
  have hactive : ∀ᵐ x ∂volume.restrict N.domain, 0 < W x →
      N.r / 256 < (saddleQuadratics z x).1 ∧ c * axial z x < 0 := by
    filter_upwards [hq] with x hx hw
    have hw' : V x < c * v x := sub_pos.mp hw
    obtain ⟨hp0, hp1⟩ := N.bounds (axial z x)
    change 0 ≤ lifting N x at hp0
    change lifting N x ≤ 1 at hp1
    have hone : c * v x ≤ 1 := by
      rcases hc with rfl | rfl
      · linarith only [hx.2, hp0]
      · linarith only [hx.1, hp1]
    have hcut : N.r / 256 < (saddleQuadratics z x).1 :=
      lt_of_not_ge fun h => hw'.not_ge (hone.trans (barrier_ge_one N ε h))
    refine ⟨hcut, ?_⟩
    have hstep : lifting N x = if 0 < axial z x then 1 else 0 :=
      N.step (axial z x) hcut.le
    have hvpos : 0 < c * v x := (Real.exp_pos _).trans hw'
    rcases hc with rfl | rfl
    · rw [one_mul]
      by_contra hn
      have hpos := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm (axial_ne_zero_of_cut N hcut))
      rw [ite_eq_left hpos] at hstep
      linarith only [hvpos, hx.2, hstep]
    · rw [neg_one_mul, neg_lt_zero]
      by_contra hn
      rw [ite_eq_right hn] at hstep
      linarith only [hvpos, hx.1, hstep]
  let K := {x | U.U x ≤ L.H + 2 * N.r}
  have hK : IsCompact K := Geometry.isCompact_sublevel U _
  have hNK : N.domain ⊆ K := box_subset_potential_sublevel N
  have hLp {F : Type} [NormedAddCommGroup F] {f : X d → F}
      (hf : MemLp f 2 (volume.restrict K))
      (hf0 : ∀ᵐ x ∂volume, x ∉ N.domain → f x = 0) : MemLp f 2 volume := by
    have hi := (memLp_indicator_iff_restrict hN.measurableSet.nullMeasurableSet).mpr
      (hf.mono_measure (Measure.restrict_mono hNK le_rfl))
    exact hi.ae_eq (indicator_ae_eq_of_restrict_compl_ae_eq_zero hN.measurableSet
      ((ae_restrict_iff' hN.measurableSet.compl).mpr hf0))
  obtain ⟨huLp, hkLp⟩ := hu.2 K hK (subset_univ _)
  have huweak : IsWeakGradient u k := Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr hu.1
  have huk : MemVariation N u k := ⟨huweak, hLp huLp hu0, hLp hkLp hk0, hu0⟩
  let μ : Measure (X d) := volume.restrict N.domain
  let a := fun x => (ε : ℝ) * gibbsDensity U.U ε x
  have ha : Continuous a :=
    continuous_const.mul (continuous_gibbsDensity U.smooth.continuous ε)
  have ha0 (x : X d) : 0 ≤ a x := mul_nonneg ε.property.1.le (gibbsDensity_pos U.U ε x).le
  have hrestrict : volume.restrict N.domain ≤ volume.restrict K :=
    Measure.restrict_mono hNK le_rfl
  have hgradp : Continuous (gradient (lifting N)) :=
    (lifting_contDiff_one N).continuous_gradient one_ne_zero
  have hInt {f : X d → X d} (hf : MemLp f 2 μ) :
      Integrable (fun x => a x * ⟪f x, k x⟫) μ := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
    have hi := memLp_one_iff_integrable.mp
      ((innerSL ℝ).memLp_of_bilin 1 hf (hkLp.mono_measure hrestrict))
    exact hi.bdd_mul ha.aestronglyMeasurable
      ((ae_restrict_mem hN.measurableSet).mono fun x hx => hC x (hNK hx))
  have htest (x : X d) (hx : 0 < W x) : k x = c • g x - gradient V x :=
    indicator_of_mem hx _
  have hcompare : gibbsEnergyOn U.U ε N.domain (gradient V) k ≤ 0 := by
    have hmono : gibbsEnergyOn U.U ε N.domain (gradient V) k ≤
        gibbsEnergyOn U.U ε N.domain (fun x => c • (gradient (lifting N) x + g x)) k := by
      rw [gibbsEnergyOn_eq_integral_density N ε hN, gibbsEnergyOn_eq_integral_density N ε hN]
      refine integral_mono_ae
        (hInt ((continuous_memLp_on_compact hDV hK).mono_measure hrestrict))
        (hInt ((((continuous_memLp_on_compact hgradp hK).mono_measure hrestrict).add
          (hgLp.restrict _)).const_smul c)) ?_
      filter_upwards [hactive] with x hx
      apply mul_le_mul_of_nonneg_left _ (ha0 x)
      by_cases hw : 0 < W x
      · have hk := htest x hw
        rw [lifting_gradient_eq_zero N (hx hw).1, zero_add]
        have hn : 0 ≤ ⟪k x, k x⟫_ℝ := real_inner_self_nonneg
        rw [hk, inner_sub_left, sub_nonneg] at hn
        simpa only [hk] using hn
      · rw [show k x = 0 from indicator_of_notMem hw _, inner_zero_right, inner_zero_right]
    refine hmono.trans_eq ?_
    have hs := hstat u k huk
    simp only [gibbsEnergyOn, real_inner_smul_left, integral_const_mul] at hs ⊢
    rw [mul_left_comm, hs, mul_zero]
  let J := fun x => -(gibbsDensity U.U ε x * gibbsGenerator U.U ε V x)
  have hJ : Continuous J := by
    dsimp only [J, V]
    simp_rw [barrier_generator N ε]
    refine ((continuous_gibbsDensity U.smooth.continuous ε).mul
      ((continuous_const.mul (continuous_const.add
        ((continuous_const.mul (axial_smooth (z := z)).continuous).pow 2))).sub
        ?_ |>.mul hV.continuous)).neg
    exact (continuous_const.mul (axial_smooth (z := z)).continuous).mul
      ((U.smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hJu : Integrable (J * u) μ :=
    (continuous_memLp_on_compact hJ hK |>.mono_measure hrestrict).integrable_mul
      (huLp.mono_measure hrestrict)
  have hnonneg : 0 ≤ᵐ[μ] J * u := by
    filter_upwards [hactive, ae_restrict_mem hN.measurableSet] with x hx hxN
    change 0 ≤ J x * max (W x) 0
    by_cases hw : 0 < W x
    · exact mul_nonneg
        (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
          (gibbsDensity_pos U.U ε x).le (barrier_generator_neg N ε hxN (hx hw).1).le))
        (le_max_right _ _)
    · rw [max_eq_right (le_of_not_gt hw), mul_zero]
  have hle : (∫ x, (J * u) x ∂μ) ≤ 0 :=
    (barrier_energy_ibp N ε hN hK hNK huweak hu0 hk0).symm.trans_le hcompare
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hnonneg hJu).mp
    (le_antisymm hle (integral_nonneg_of_ae hnonneg))
  filter_upwards [hzero, hactive, ae_restrict_mem hN.measurableSet] with x hx ha' hxN
  refine le_of_not_gt fun hw => ?_
  have hw' : 0 < W x := sub_pos.mpr hw
  have hJpos : 0 < J x := neg_pos.mpr
    (mul_neg_of_pos_of_neg (gibbsDensity_pos U.U ε x) (barrier_generator_neg N ε hxN (ha' hw').1))
  exact (mul_pos hJpos (hw'.trans_le (le_max_left _ _))).ne' hx

/-- The axial exponential is a supersolution and bounds the signed Dirichlet minimizer
beyond the inner axial cut. -/
theorem box_axial_barrier {d : ℕ} {U : MorsePotential d} {L : CommonHeight U} {z : HeightSaddle L}
    (N : SaddleBox z) : ∀ ε : Ioc (0 : ℝ) 1,
    ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
      (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    MemVariation N v g →
    (∀ (w : EuclideanSpace ℝ (Fin d) → ℝ)
      (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), MemVariation N w h →
      gibbsEnergyOn U.U ε (N.domain) (fun x => gradient (lifting N) x + g x)
          (fun x => gradient (lifting N) x + g x) ≤
        gibbsEnergyOn U.U ε (N.domain) (fun x => gradient (lifting N) x + h x)
          (fun x => gradient (lifting N) x + h x)) →
    (∀ x ∈ N.domain, N.r / 256 < (saddleQuadratics z x).1 →
      gibbsGenerator U.U ε (barrier N ε) x ≤ 0) ∧
    (∀ᵐ x ∂volume.restrict N.domain, N.r / 256 < (saddleQuadratics z x).1 →
      (if ⟪x - z.val, z.axis⟫ < 0 then (fun x => lifting N x + v x) x
        else 1 - (fun x => lifting N x + v x) x) ≤ barrier N ε x) := by
  intro ε v g hv hmin
  refine ⟨fun x hx ha => (barrier_generator_neg N ε hx ha).le, ?_⟩
  obtain ⟨v₀, g₀, hv₀, hmin₀, hstat₀, hunique⟩ := box_minimizer_exists_unique N ε
  obtain ⟨_, hg⟩ := hunique v g hv (le_antisymm (hmin v₀ g₀ hv₀) (hmin₀ v g hv))
  have hstat (w : X d → ℝ) (k : X d → X d) (hw : MemVariation N w k) :
      gibbsEnergyOn U.U ε N.domain (fun x => gradient (lifting N) x + g x) k = 0 := by
    rw [← hstat₀ w k hw, gibbsEnergyOn, gibbsEnergyOn]
    congr 1
    apply integral_congr_ae
    have hg' := (ae_gibbs_iff U.smooth.continuous.measurable ε).2 hg
    filter_upwards [ae_restrict_of_ae hg'] with x hx
    rw [hx]
  have hq := box_minimizer_mem_Icc N ε v g hv hmin
  filter_upwards [signed_variation_le_barrier N ε hv hq hstat (Or.inl rfl : (1 : ℝ) = 1 ∨ _),
    signed_variation_le_barrier N ε hv hq hstat (Or.inr rfl : (-1 : ℝ) = 1 ∨ _)]
    with x hneg hpos hx
  have hstep : lifting N x = if 0 < axial z x then 1 else 0 :=
    N.step (axial z x) hx.le
  change (if axial z x < 0 then lifting N x + v x else 1 - (lifting N x + v x)) ≤ _
  split_ifs with hs
  · rw [hstep, ite_eq_right (not_lt_of_gt hs), zero_add]
    simpa only [one_mul] using hneg
  · have hs' : 0 < axial z x :=
      lt_of_le_of_ne (le_of_not_gt hs) (Ne.symm (axial_ne_zero_of_cut N hx))
    rw [hstep, ite_eq_left hs']
    linarith only [hpos]

/-- The squared difference from the boundary lifting has a uniform exponential gap
on the outer collar. -/
theorem collar_difference_bound {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : Ioc (0 : ℝ) 1,
      ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemVariation N v g →
      (∀ (w : EuclideanSpace ℝ (Fin d) → ℝ)
        (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), MemVariation N w h →
        gibbsEnergyOn U.U ε N.domain (fun x => gradient (lifting N) x + g x)
            (fun x => gradient (lifting N) x + g x) ≤
          gibbsEnergyOn U.U ε N.domain (fun x => gradient (lifting N) x + h x)
            (fun x => gradient (lifting N) x + h x)) →
      (∀ᵐ x ∂volume.restrict (collar N), N.r / 256 < (saddleQuadratics z x).1 →
        |v x| ^ 2 * gibbsDensity U.U ε x ≤ Real.exp (-L.H / ε) *
          Real.exp (-(3 * (saddleQuadratics z x).1 / 8 +
            7 * (saddleQuadratics z x).2 / 8 - 3 * (N.r / 256) / 2) / ε)) ∧
      (∀ x ∈ collar N, (saddleQuadratics z x).1 ≤ N.r / 256 →
        7 * N.r / 32 - 9 * (N.r / 256) / 8 ≤ U.U x - L.H) ∧
      (∫ x in collar N, |v x| ^ 2 ∂gibbs U.U ε) ≤
        C * Real.exp (-(L.H + N.r / 16) / ε) := by
  have hN := (affine_trace_class N).1
  let K := {x | U.U x ≤ L.H + 2 * N.r}
  have hK : IsCompact K := Geometry.isCompact_sublevel U _
  have hNK : N.domain ⊆ K := box_subset_potential_sublevel N
  have hCK : collar N ⊆ K := fun x hx => hNK hx.1
  have hCfin : volume (collar N) < ⊤ :=
    measure_lt_top_of_subset hCK hK.measure_lt_top.ne
  let : IsFiniteMeasure (volume.restrict (collar N)) :=
    isFiniteMeasure_restrict.mpr hCfin.ne
  refine ⟨volume.real K + 1, by positivity, ?_⟩
  intro ε v g hv hmin
  have hε := ε.property.1
  have hq := box_minimizer_mem_Icc N ε v g hv hmin
  have hb := (box_axial_barrier N ε v g hv hmin).2
  have hlower (x : X d) (hx : x ∈ N.domain) :
      -(9 / 8) * (saddleQuadratics z x).1 + 7 / 8 * (saddleQuadratics z x).2 ≤
        U.U x - L.H := by
    have ht := (abs_le.mp (N.taylor x hx.1.le hx.2.le)).1
    linarith only [ht]
  have hsmall (x : X d) (hx : x ∈ collar N)
      (ha : (saddleQuadratics z x).1 ≤ N.r / 256) :
      7 * N.r / 32 - 9 * (N.r / 256) / 8 ≤ U.U x - L.H := by
    have ht := hlower x hx.1
    rcases hx.2 with hg | hj
    · linarith only [hg, ha, N.radius_pos]
    · linarith only [ht, ha, hj]
  have hlarge : ∀ᵐ x ∂volume.restrict N.domain,
      N.r / 256 < (saddleQuadratics z x).1 →
      |v x| ^ 2 * gibbsDensity U.U ε x ≤ Real.exp (-L.H / ε) *
        Real.exp (-(3 * (saddleQuadratics z x).1 / 8 +
          7 * (saddleQuadratics z x).2 / 8 - 3 * (N.r / 256) / 2) / ε) := by
    filter_upwards [hq, hb, ae_restrict_mem hN.measurableSet] with x hx hbx hxN ha
    have hstep : lifting N x = if 0 < axial z x then 1 else 0 :=
      N.step (axial z x) ha.le
    have hvabs : |v x| ≤ barrier N ε x := by
      specialize hbx ha
      change (if axial z x < 0 then lifting N x + v x
        else 1 - (lifting N x + v x)) ≤ _ at hbx
      by_cases hs : axial z x < 0
      · have hp : lifting N x = 0 := hstep.trans (ite_eq_right (not_lt_of_gt hs))
        rw [ite_eq_left hs, hp, zero_add] at hbx
        rw [hp, zero_add] at hx
        rwa [abs_of_nonneg hx.1]
      · have hs' : 0 < axial z x :=
          lt_of_le_of_ne (le_of_not_gt hs) (Ne.symm (axial_ne_zero_of_cut N ha))
        have hp : lifting N x = 1 := hstep.trans (ite_eq_left hs')
        rw [ite_eq_right hs, hp] at hbx
        rw [hp] at hx
        rw [abs_of_nonpos (by linarith only [hx.2] : v x ≤ 0)]
        linarith only [hbx]
    calc
      |v x| ^ 2 * gibbsDensity U.U ε x ≤ barrier N ε x ^ 2 * gibbsDensity U.U ε x :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hvabs 2)
          (gibbsDensity_pos U.U ε x).le
      _ = Real.exp ((-3 * ((saddleQuadratics z x).1 - N.r / 256) / 2 - U.U x) / ε) := by
        rw [barrier, gibbsDensity, pow_two, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp ((-L.H - (3 * (saddleQuadratics z x).1 / 8 +
          7 * (saddleQuadratics z x).2 / 8 - 3 * (N.r / 256) / 2)) / ε) := by
        apply Real.exp_le_exp.mpr
        apply (div_le_div_iff_of_pos_right hε).2
        linarith only [hlower x hxN]
      _ = _ := by
        rw [← Real.exp_add]
        congr 1
        ring
  have hrestrict : volume.restrict (collar N) ≤ volume.restrict N.domain :=
    Measure.restrict_mono (show collar N ⊆ N.domain from inter_subset_left) le_rfl
  have hlargeC := ae_mono hrestrict hlarge
  refine ⟨hlargeC, hsmall, ?_⟩
  have hQ : Continuous (saddleQuadratics z) := by
    unfold saddleQuadratics
    fun_prop
  have hCmeas : MeasurableSet (collar N) :=
    hN.measurableSet.inter
      ((isClosed_le continuous_const hQ.fst).measurableSet.union
        (isClosed_le continuous_const hQ.snd).measurableSet)
  have hvone : ∀ᵐ x ∂volume.restrict N.domain, |v x| ≤ 1 := by
    filter_upwards [hq] with x hx
    have hp := N.bounds (axial z x)
    change 0 ≤ lifting N x ∧ lifting N x ≤ 1 at hp
    exact abs_le.mpr ⟨by linarith only [hx.1, hp.2], by linarith only [hx.2, hp.1]⟩
  have hbound : ∀ᵐ x ∂volume.restrict (collar N),
      |v x| ^ 2 * gibbsDensity U.U ε x ≤ Real.exp (-(L.H + N.r / 16) / ε) := by
    filter_upwards [hlargeC, ae_mono hrestrict hvone,
      ae_restrict_mem hCmeas] with x hx hxo hxC
    by_cases ha : N.r / 256 < (saddleQuadratics z x).1
    · refine (hx ha).trans ?_
      have hg0 : 0 ≤ (saddleQuadratics z x).1 := by
        change 0 ≤ z.lam * axial z x ^ 2 / 2
        exact div_nonneg (mul_nonneg z.axis_spec.1.le (sq_nonneg _)) (by norm_num)
      have hj0 : 0 ≤ (saddleQuadratics z x).2 := by
        apply div_nonneg _ (by norm_num : (0 : ℝ) ≤ 2)
        simpa only [star_trivial] using
          z.axis_spec.2.2.2.2.2.2.1.posSemidef.dotProduct_mulVec_nonneg _
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hgap : N.r / 16 ≤ 3 * (saddleQuadratics z x).1 / 8 +
          7 * (saddleQuadratics z x).2 / 8 - 3 * (N.r / 256) / 2 := by
        rcases hxC.2 with hg | hj
        · linarith only [hg, hj0, N.radius_pos]
        · linarith only [hj, hg0, N.radius_pos]
      calc
        -L.H / (ε : ℝ) +
            -(3 * (saddleQuadratics z x).1 / 8 + 7 * (saddleQuadratics z x).2 / 8 -
              3 * (N.r / 256) / 2) / ε =
            (-L.H - (3 * (saddleQuadratics z x).1 / 8 +
              7 * (saddleQuadratics z x).2 / 8 - 3 * (N.r / 256) / 2)) / ε := by ring
        _ ≤ _ := (div_le_div_iff_of_pos_right hε).2 (by linarith only [hgap])
    · have hgap := hsmall x hxC (le_of_not_gt ha)
      calc
        |v x| ^ 2 * gibbsDensity U.U ε x ≤ 1 ^ 2 * gibbsDensity U.U ε x :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hxo 2)
            (gibbsDensity_pos U.U ε x).le
        _ = Real.exp (-U.U x / ε) := by rw [one_pow, one_mul, gibbsDensity]
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          apply (div_le_div_iff_of_pos_right hε).2
          linarith only [hgap, N.radius_pos]
  rw [gibbs_eq_withDensity,
    setIntegral_withDensity_eq_setIntegral_toReal_smul
      (continuous_gibbsDensity U.smooth.continuous ε).measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _ hCmeas]
  simp only [ENNReal.toReal_ofReal (gibbsDensity_pos U.U ε _).le, smul_eq_mul]
  calc
    (∫ x in collar N, gibbsDensity U.U ε x * |v x| ^ 2) ≤
        ∫ _ in collar N, Real.exp (-(L.H + N.r / 16) / ε) :=
      integral_mono_of_nonneg (ae_of_all _ fun x =>
        mul_nonneg (gibbsDensity_pos U.U ε x).le (sq_nonneg _))
        (integrable_const _) (by
          filter_upwards [hbound] with x hx
          change gibbsDensity U.U ε x * |v x| ^ 2 ≤ _
          rwa [mul_comm])
    _ = volume.real (collar N) * Real.exp (-(L.H + N.r / 16) / ε) := by
      rw [setIntegral_const, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((measureReal_mono hCK hK.measure_lt_top.ne).trans (le_add_of_nonneg_right zero_le_one))
      (Real.exp_pos _).le

private theorem exists_collar_gradient_cutoff (N : SaddleBox z) :
    ∃ (θ : X d → ℝ) (M : ℝ), ContDiff ℝ (⊤ : ℕ∞) θ ∧ (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ innerCollar N, θ x = 1) ∧
      (∀ x ∈ N.domain, x ∉ collar N → θ x = 0 ∧ gradient θ x = 0) ∧
      ∀ x, ‖gradient θ x‖ ≤ M := by
  let A := {x | (saddleQuadratics z x).1 ≤ N.r ∧ (saddleQuadratics z x).2 ≤ N.r / 4}
  let B := {x | (saddleQuadratics z x).1 < 2 * N.r ∧ (saddleQuadratics z x).2 < N.r / 2}
  let K := {x | U.U x ≤ L.H + 2 * N.r}
  have hK : IsCompact K := Geometry.isCompact_sublevel U _
  have hQ : Continuous (saddleQuadratics z) := by
    unfold saddleQuadratics
    fun_prop
  have hAB : A ⊆ B := fun x hx =>
    ⟨hx.1.trans_lt (by linarith [N.radius_pos]), hx.2.trans_lt (by linarith [N.radius_pos])⟩
  have hBN : B ⊆ N.domain := fun x hx =>
    ⟨hx.1.trans (by linarith [N.radius_pos]), hx.2.trans (by linarith [N.radius_pos])⟩
  have hAc : IsCompact A :=
    hK.of_isClosed_subset ((isClosed_le hQ.fst continuous_const).inter
      (isClosed_le hQ.snd continuous_const))
      (hAB.trans (hBN.trans (box_subset_potential_sublevel N)))
  have hBo : IsOpen B := (isOpen_lt hQ.fst continuous_const).inter
    (isOpen_lt hQ.snd continuous_const)
  obtain ⟨χ, hχ, hχrange, hχone, _, hχsupport⟩ :=
    hAc.exists_contDiff_cutoff_eventuallyEq_one hBo hAB
  -- The complementary cutoff is one near the outer boundary of the box.
  let θ := fun x => 1 - χ x
  have hθ : ContDiff ℝ (⊤ : ℕ∞) θ := contDiff_const.sub hχ
  have hθconst {x : X d} (hx : x ∉ tsupport χ) : θ =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx] with y hy
    simp only [θ, image_eq_zero_of_notMem_tsupport hy, sub_zero]
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (hθ.continuous_gradient (by simp)).continuousOn
  refine ⟨θ, max M 0, hθ, ?_, ?_, ?_, ?_⟩
  · intro x
    have hx := hχrange (mem_range_self x)
    exact ⟨sub_nonneg.mpr hx.2, sub_le_self _ hx.1⟩
  · intro x hx
    apply Filter.EventuallyEq.eq_of_nhds (hθconst fun ht => ?_)
    exact hx.2.elim (fun h => (hχsupport ht).1.not_ge h) (fun h => (hχsupport ht).2.not_ge h)
  · intro x hx hxc
    have ha : x ∈ A :=
      ⟨(lt_of_not_ge fun h => hxc ⟨hx, Or.inl h⟩).le,
        (lt_of_not_ge fun h => hxc ⟨hx, Or.inr h⟩).le⟩
    have hzero : θ =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [hχone x ha] with y hy
      simp only [θ, hy, sub_self]
    exact ⟨hzero.eq_of_nhds, hzero.gradient_eq.trans (gradient_const x 0)⟩
  · intro x
    by_cases hx : x ∈ K
    · exact (hM x hx).trans (le_max_left _ _)
    · rw [(hθconst fun ht =>
        hx (box_subset_potential_sublevel N (hBN (hχsupport ht)))).gradient_eq,
        gradient_fun_const, norm_zero]
      exact le_max_right _ _

private theorem collar_mul_variation (N : SaddleBox z) {θ : X d → ℝ}
    (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (hθLp : MemLp θ ∞ volume)
    (hgradθLp : MemLp (gradient θ) ∞ volume) {v : X d → ℝ} {g : X d → X d}
    (hv : MemVariation N v g) :
    MemVariation N (θ • v) (θ • g + v • gradient θ) := by
  obtain ⟨hw, hvLp, hgLp, hv0⟩ := (memVariation_iff N v g).mp hv
  refine ⟨Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mpr
    ((Poisson.isWeakGradient_iff_hasWeakFDerivOn_top.mp hw).contDiff_smul_gradient hθ),
    hθLp.smul hvLp, (hθLp.smul hgLp).add (hvLp.smul hgradθLp), ?_⟩
  filter_upwards [hv0] with x hx
  intro hxN
  change θ x • v x = 0
  rw [hx hxN, smul_zero]

private theorem collar_young (a b c : X d) :
    ‖a‖ ^ 2 ≤ 8 * (‖b‖ ^ 2 + ‖c‖ ^ 2) + 2 * ⟪a, a - b + (2 : ℝ) • c⟫_ℝ := by
  rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hb := real_inner_le_norm a b
  have hc := (abs_le.mp (abs_real_inner_le_norm a c)).1
  nlinarith only [hb, hc, sq_nonneg (‖a‖ - 2 * ‖b‖), sq_nonneg (‖a‖ - 4 * ‖c‖),
    sq_nonneg ‖b‖]

/-- The energy on the inner collar is controlled by the weighted cutoff errors,
which have an exponential gap above the saddle height. -/
theorem collar_gradient_bound {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) :
    ∃ (θ : (EuclideanSpace ℝ (Fin d)) → ℝ) (C σ : ℝ), ContDiff ℝ (⊤ : ℕ∞) θ ∧
      (∀ x, θ x ∈ Icc (0 : ℝ) 1) ∧ 0 < C ∧ 0 < σ ∧
      (∀ x ∈ innerCollar N, θ x = 1) ∧ (∀ x ∈ N.domain, x ∉ collar N → θ x = 0) ∧
      ∀ ε : Ioc (0 : ℝ) 1, ∀ (v : (EuclideanSpace ℝ (Fin d)) → ℝ)
        (g : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))),
      MemVariation N v g →
      (∀ (w : (EuclideanSpace ℝ (Fin d)) → ℝ)
        (h : (EuclideanSpace ℝ (Fin d)) → (EuclideanSpace ℝ (Fin d))), MemVariation N w h →
        gibbsEnergyOn U.U ε (N.domain) ((fun x => gradient (lifting N) x + g x))
            ((fun x => gradient (lifting N) x + g x)) ≤
          gibbsEnergyOn U.U ε (N.domain) ((fun x => gradient (lifting N) x + h x))
            ((fun x => gradient (lifting N) x + h x))) →
      gibbsEnergyOn U.U ε (innerCollar N) ((fun x => gradient (lifting N) x + g x))
          ((fun x => gradient (lifting N) x + g x)) ≤
        C * (ε : ℝ) * (∫ x in N.domain,
          (θ x) ^ 2 * ‖gradient (lifting N) x‖ ^ 2 + ‖gradient θ x‖ ^ 2 * |v x| ^ 2
            ∂gibbs U.U ε) ∧
      C * (ε : ℝ) * (∫ x in N.domain,
          (θ x) ^ 2 * ‖gradient (lifting N) x‖ ^ 2 + ‖gradient θ x‖ ^ 2 * |v x| ^ 2
            ∂gibbs U.U ε) ≤ C ^ 2 * Real.exp (- (L.H + σ) / ε) := by
  obtain ⟨θ, M, hθ, hθrange, hθone, hθzero, hM⟩ := exists_collar_gradient_cutoff N
  obtain ⟨D, hD, hdiff⟩ := collar_difference_bound N
  let K := {x | U.U x ≤ L.H + 2 * N.r}
  have hK : IsCompact K := Geometry.isCompact_sublevel U _
  have hNK : N.domain ⊆ K := box_subset_potential_sublevel N
  have hN := (affine_trace_class N).1
  have hQ : Continuous (saddleQuadratics z) := by
    unfold saddleQuadratics
    fun_prop
  let p := gradient (lifting N)
  have hp : Continuous p :=
    (lifting_contDiff_one N).continuous_gradient one_ne_zero
  obtain ⟨P₀, hP₀⟩ := hK.exists_bound_of_continuousOn hp.continuousOn
  let P := max P₀ 0
  have hP (x : X d) (hx : x ∈ K) : ‖p x‖ ≤ P := (hP₀ x hx).trans (le_max_left _ _)
  let C := 8 + (P ^ 2 * volume.real K + M ^ 2 * D)
  have hC8 : 8 ≤ C := le_add_of_nonneg_right (by positivity)
  have hC : 0 < C := (by norm_num : (0 : ℝ) < 8).trans_le hC8
  refine ⟨θ, C, N.r / 16, hθ, hθrange, hC, div_pos N.radius_pos (by norm_num), hθone,
    fun x hx hxc => (hθzero x hx hxc).1, ?_⟩
  intro ε v g hv hmin
  let μ := gibbs U.U ε
  let Q := fun x => p x + g x
  let f := fun x => θ x ^ 2 * ‖p x‖ ^ 2
  let j := fun x => ‖gradient θ x‖ ^ 2 * |v x| ^ 2
  let a := fun x => θ x • Q x
  let b := fun x => θ x • p x
  let c := fun x => v x • gradient θ x
  let k := θ • (θ • g + v • gradient θ) + (θ • v) • gradient θ
  have hθabs (x : X d) : ‖θ x‖ ≤ 1 :=
    (abs_of_nonneg (hθrange x).1).trans_le (hθrange x).2
  have hθLp : MemLp θ ∞ volume :=
    memLp_top_of_bound hθ.continuous.aestronglyMeasurable 1 (ae_of_all _ hθabs)
  have hgradθ := hθ.continuous_gradient (by simp)
  have hgradθLp : MemLp (gradient θ) ∞ volume :=
    memLp_top_of_bound hgradθ.aestronglyMeasurable M (ae_of_all _ hM)
  -- Multiplying twice preserves the zero extension of the variation.
  have hk : MemVariation N (θ • (θ • v)) k :=
    collar_mul_variation N hθ hθLp hgradθLp (collar_mul_variation N hθ hθLp hgradθLp hv)
  obtain ⟨v₀, g₀, hv₀, hmin₀, hstat₀, hunique⟩ := box_minimizer_exists_unique N ε
  obtain ⟨_, hg⟩ := hunique v g hv (le_antisymm (hmin v₀ g₀ hv₀) (hmin₀ v g hv))
  have hstat : gibbsEnergyOn U.U ε N.domain Q k = 0 := by
    rw [← hstat₀ _ _ hk, gibbsEnergyOn, gibbsEnergyOn]
    congr 1
    apply integral_congr_ae
    have hg' := (ae_gibbs_iff U.smooth.continuous.measurable ε).2 hg
    filter_upwards [ae_restrict_of_ae hg'] with x hx
    dsimp only [Q]
    rw [hx]
  have hρ := continuous_gibbsDensity U.smooth.continuous ε
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hρ.continuousOn
  have hdom : μ.restrict N.domain ≤ ENNReal.ofReal R • volume.restrict N.domain := by
    dsimp only [μ]
    rw [gibbs_eq_withDensity, restrict_withDensity hN.measurableSet, ← withDensity_const]
    apply withDensity_mono
    exact ae_restrict_of_forall_mem hN.measurableSet fun x hx =>
      ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hR x (hNK hx)))
  have hw {F : Type} [NormedAddCommGroup F] {u : X d → F} {q : ℝ≥0∞}
      (hu : MemLp u q (volume.restrict N.domain)) : MemLp u q (μ.restrict N.domain) :=
    hu.of_measure_le_smul ENNReal.ofReal_ne_top hdom
  have hpLp := hw ((continuous_memLp_on_compact hp hK).mono_measure
    (Measure.restrict_mono hNK le_rfl))
  have hQLp : MemLp Q 2 (μ.restrict N.domain) := hpLp.add (hw (hv.2.2.1.restrict _))
  have hkLp := hw (hk.2.2.1.restrict _)
  have hθw := hw (hθLp.restrict _)
  have hvLp := hw (hv.2.1.restrict _)
  have haLp : MemLp a 2 (μ.restrict N.domain) := hθw.smul hQLp
  have hbLp : MemLp b 2 (μ.restrict N.domain) := hθw.smul hpLp
  have hcLp : MemLp c 2 (μ.restrict N.domain) := hvLp.smul (hw (hgradθLp.restrict _))
  have hf : Integrable f (μ.restrict N.domain) := by
    simpa only [b, f, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] using
      hbLp.norm.integrable_sq
  have hj : Integrable j (μ.restrict N.domain) := by
    simpa only [c, j, norm_smul, mul_pow, Real.norm_eq_abs, mul_comm] using
      hcLp.norm.integrable_sq
  have hQk : Integrable (fun x => ⟪Q x, k x⟫_ℝ) (μ.restrict N.domain) :=
    hQLp.integrable_inner hkLp
  have hQk0 : (∫ x in N.domain, ⟪Q x, k x⟫_ℝ ∂μ) = 0 :=
    (mul_eq_zero.mp hstat).resolve_left ε.property.1.ne'
  -- The weak test contributes a zero integral after the pointwise Young estimate.
  have henergy : (∫ x in N.domain, ‖a x‖ ^ 2 ∂μ) ≤
      8 * (∫ x in N.domain, f x + j x ∂μ) := by
    have hi := integral_mono haLp.norm.integrable_sq
      (((hf.add hj).const_mul 8).add (hQk.const_mul 2)) fun x => by
        have htest : k x = θ x • (a x - b x + (2 : ℝ) • c x) := by
          change θ x • (θ x • g x + v x • gradient θ x) + (θ x * v x) • gradient θ x =
            θ x • (θ x • (p x + g x) - θ x • p x + (2 : ℝ) • (v x • gradient θ x))
          simp only [smul_add, add_sub_cancel_left, smul_smul]
          module
        have hinner : ⟪Q x, k x⟫_ℝ = ⟪a x, a x - b x + (2 : ℝ) • c x⟫_ℝ := by
          rw [htest, real_inner_smul_right]
          exact (real_inner_smul_left _ _ _).symm
        have hb : ‖b x‖ ^ 2 = f x := by
          simp only [b, f, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
        have hc : ‖c x‖ ^ 2 = j x := by
          simp only [c, j, norm_smul, mul_pow, Real.norm_eq_abs, mul_comm]
        simpa only [Pi.add_apply, ← hinner, hb, hc] using collar_young (a x) (b x) (c x)
    change (∫ x in N.domain, ‖a x‖ ^ 2 ∂μ) ≤
      ∫ x in N.domain, 8 * (f + j) x + 2 * ⟪Q x, k x⟫_ℝ ∂μ at hi
    rwa [integral_add ((hf.add hj).const_mul 8) (hQk.const_mul 2), integral_const_mul,
      integral_const_mul, hQk0, mul_zero, add_zero] at hi
  have hinner : innerCollar N ⊆ N.domain := inter_subset_left
  have hinnerMeas : MeasurableSet (innerCollar N) :=
    hN.measurableSet.inter ((isClosed_le continuous_const hQ.fst).measurableSet.union
      (isClosed_le continuous_const hQ.snd).measurableSet)
  have hrestrictEnergy : (∫ x in innerCollar N, ⟪Q x, Q x⟫_ℝ ∂μ) ≤
      ∫ x in N.domain, ‖a x‖ ^ 2 ∂μ := by
    calc
      _ = ∫ x in innerCollar N, ‖a x‖ ^ 2 ∂μ :=
        setIntegral_congr_fun hinnerMeas fun x hx => by
          simp only [a, hθone x hx, one_smul, real_inner_self_eq_norm_sq]
      _ ≤ _ := setIntegral_mono_set haLp.norm.integrable_sq
        (ae_of_all _ fun x => sq_nonneg ‖a x‖) (ae_of_all _ hinner)
  let E := Real.exp (-(L.H + N.r / 16) / ε)
  obtain ⟨_, hgap, hdecay⟩ := hdiff ε v g hv hmin
  -- The lifting gradient can contribute only on the small-axial part of the collar.
  have hfBound : (∫ x in N.domain, f x ∂μ) ≤ P ^ 2 * volume.real K * E := by
    have hNfin : volume N.domain < ⊤ := measure_lt_top_of_subset hNK hK.measure_lt_top.ne
    let : IsFiniteMeasure (volume.restrict N.domain) := isFiniteMeasure_restrict.mpr hNfin.ne
    dsimp only [μ]
    rw [gibbs_eq_withDensity, restrict_withDensity hN.measurableSet,
      TauCeti.MeasureTheory.integral_withDensity_ofReal hρ.aemeasurable
        (ae_of_all _ fun x => (gibbsDensity_pos U.U ε x).le)]
    calc
      _ ≤ ∫ _ in N.domain, P ^ 2 * E :=
        integral_mono_of_nonneg (ae_of_all _ fun x =>
          mul_nonneg (gibbsDensity_pos U.U ε x).le (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
          (integrable_const _) <| (ae_restrict_mem hN.measurableSet).mono fun x hx => by
            by_cases hxc : x ∈ collar N
            · by_cases hxp : N.r / 256 < (saddleQuadratics z x).1
              · simp only [p, lifting_gradient_eq_zero N hxp, norm_zero,
                  zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]
                exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
              · have hU := hgap x hxc (le_of_not_gt hxp)
                have hρE : gibbsDensity U.U ε x ≤ E := by
                  apply Real.exp_le_exp.mpr
                  apply (div_le_div_iff_of_pos_right ε.property.1).2
                  linarith only [hU, N.radius_pos]
                have hfP : f x ≤ P ^ 2 := by
                  dsimp only [f]
                  calc
                    _ ≤ 1 ^ 2 * P ^ 2 := mul_le_mul
                      (pow_le_pow_left₀ (hθrange x).1 (hθrange x).2 2)
                      (pow_le_pow_left₀ (norm_nonneg _) (hP x (hNK hx)) 2)
                      (sq_nonneg _) (sq_nonneg _)
                    _ = _ := by rw [one_pow, one_mul]
                change gibbsDensity U.U ε x * f x ≤ _
                rw [mul_comm (gibbsDensity U.U ε x)]
                exact mul_le_mul hfP hρE (gibbsDensity_pos U.U ε x).le (sq_nonneg P)
            · simp only [(hθzero x hx hxc).1, zero_pow (by decide : (2 : ℕ) ≠ 0),
                zero_mul, mul_zero]
              exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
      _ = P ^ 2 * volume.real N.domain * E := by
        rw [setIntegral_const, smul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (measureReal_mono hNK hK.measure_lt_top.ne) (sq_nonneg P))
        (Real.exp_pos _).le
  have hjBound : (∫ x in N.domain, j x ∂μ) ≤ M ^ 2 * D * E := by
    have hjc : (∫ x in N.domain, j x ∂μ) = ∫ x in collar N, j x ∂μ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hN.measurableSet inter_subset_left
      intro x hx
      simp only [j, (hθzero x hx.1 hx.2).2, norm_zero, pow_two, zero_mul]
    have hvC := hvLp.mono_measure
      (Measure.restrict_mono (show collar N ⊆ N.domain from inter_subset_left) le_rfl)
    have hvSq : Integrable (fun x => |v x| ^ 2) (μ.restrict (collar N)) := by
      simpa only [sq_abs] using hvC.integrable_sq
    rw [hjc]
    calc
      _ ≤ ∫ x in collar N, M ^ 2 * |v x| ^ 2 ∂μ :=
        integral_mono (hj.mono_measure (Measure.restrict_mono
          (show collar N ⊆ N.domain from inter_subset_left) le_rfl))
          (hvSq.const_mul _) fun x =>
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hM x) 2) (sq_nonneg _)
      _ ≤ _ := by
        rw [integral_const_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left hdecay (sq_nonneg _)
  have hnonneg : 0 ≤ ∫ x in N.domain, f x + j x ∂μ :=
    integral_nonneg fun x => by dsimp [f, j]; positivity
  have hsum : (∫ x in N.domain, f x + j x ∂μ) ≤ C * E := by
    rw [integral_add hf hj]
    calc
      _ ≤ P ^ 2 * volume.real K * E + M ^ 2 * D * E := add_le_add hfBound hjBound
      _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (Real.exp_pos _).le
  change gibbsEnergyOn U.U ε (innerCollar N) Q Q ≤
    C * (ε : ℝ) * (∫ x in N.domain, f x + j x ∂μ) ∧
    C * (ε : ℝ) * (∫ x in N.domain, f x + j x ∂μ) ≤ C ^ 2 * E
  constructor
  · calc
      _ ≤ (ε : ℝ) * (8 * ∫ x in N.domain, f x + j x ∂μ) :=
        mul_le_mul_of_nonneg_left (hrestrictEnergy.trans henergy) ε.property.1.le
      _ = 8 * (ε : ℝ) * (∫ x in N.domain, f x + j x ∂μ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC8 ε.property.1.le) hnonneg
  · calc
      _ ≤ C * 1 * (C * E) := mul_le_mul
        (mul_le_mul_of_nonneg_left ε.property.2 hC.le) hsum hnonneg (by positivity)
      _ = _ := by ring

/-- The squared difference on the outer collar and the energy on the inner collar
share a uniform exponential gap above the saddle height. -/
theorem collar_estimate {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) :
    ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ ε : Ioc (0 : ℝ) 1,
      ∀ (v : EuclideanSpace ℝ (Fin d) → ℝ)
        (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      MemVariation N v g →
      (∀ (w : EuclideanSpace ℝ (Fin d) → ℝ)
        (h : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)), MemVariation N w h →
        gibbsEnergyOn U.U ε N.domain (fun x => gradient (lifting N) x + g x)
            (fun x => gradient (lifting N) x + g x) ≤
          gibbsEnergyOn U.U ε N.domain (fun x => gradient (lifting N) x + h x)
            (fun x => gradient (lifting N) x + h x)) →
      (∫ x in collar N, |v x| ^ 2 ∂gibbs U.U ε) +
        gibbsEnergyOn U.U ε (innerCollar N) (fun x => gradient (lifting N) x + g x)
          (fun x => gradient (lifting N) x + g x) ≤ C * Real.exp (-(L.H + σ) / ε) := by
  obtain ⟨D, hD, hDifference⟩ := collar_difference_bound N
  obtain ⟨_, G, τ, _, _, hG, hτ, _, _, hGradient⟩ := collar_gradient_bound N
  let σ := min (N.r / 16) τ
  refine ⟨D + G ^ 2, σ, add_pos hD (pow_pos hG 2),
    lt_min (div_pos N.radius_pos (by norm_num)) hτ, ?_⟩
  intro ε v g hv hmin
  have hExp {a : ℝ} (ha : σ ≤ a) :
      Real.exp (-(L.H + a) / ε) ≤ Real.exp (-(L.H + σ) / ε) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (add_le_add_right ha L.H)) ε.property.1.le)
  have hdiff := (hDifference ε v g hv hmin).2.2
  obtain ⟨henergy, hdecay⟩ := hGradient ε v g hv hmin
  rw [add_mul]
  exact add_le_add
    (hdiff.trans (mul_le_mul_of_nonneg_left (hExp (min_le_left _ _)) hD.le))
    (henergy.trans (hdecay.trans
      (mul_le_mul_of_nonneg_left (hExp (min_le_right _ _)) (sq_nonneg G))))

end EyringKramer.Multiwell.LocalSaddle

end
