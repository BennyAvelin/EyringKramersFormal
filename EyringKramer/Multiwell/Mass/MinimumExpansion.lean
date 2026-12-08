/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Foundations.BallUnions
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.Jet
public import EyringKramer.Multiwell.Foundations.Gibbs
public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
public import EyringKramer.Frozen.Defs.Multiwell.MinimumMassLeading
import EyringKramer.Multiwell.Geometry.Minima
import EyringKramer.Multiwell.Mass.MinimumGap
import EyringKramer.Multiwell.Mass.MinimumCoefficients
import EyringKramer.Multiwell.LocalSaddle.TaylorWeights
import EyringKramer.Multiwell.LocalSaddle.JetIdentities
import EyringKramer.Multiwell.LocalSaddle.GaussianBounds
import EyringKramer.Time.GaussianMoments
import EyringKramer.Lib.Gaussian.Normalization
import EyringKramer.Lib.Calculus.RescaledTaylor
import EyringKramer.Setting.SaddleTaylor
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Algebra.BigOperators.Finset.Range

/-! # The all-orders mass expansion at a supplied minimum

The rescaling and finite-sum calculation are adapted from
`Time/LaplaceMass.lean` (Apache 2.0). The Taylor weight and annular gap are
taken from the multiwell Gaussian estimates, as are the polynomial tail bounds
and the identification of even Gaussian moments with minimum mass coefficients.
-/

public noncomputable section

open MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal Pointwise

namespace EyringKramer.Multiwell.Mass

open LocalSaddle

variable {d : ℕ}

private theorem minimum_quadratic (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (hu : ContDiff ℝ (⊤ : ℕ∞) u) (a y : EuclideanSpace ℝ (Fin d)) :
    quadraticTerm u a y = quadraticPhase (hessianMatrix u hu a) y := by
  rw [quadraticTerm, iteratedFDeriv_two_apply,
    fderiv_fderiv_apply_eq_dotProduct_hessianMatrix u hu a y y,
    quadraticPhase_eq_dotProduct]

private theorem minimum_weight_integrated {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (m : ↥A.minima)
    (hH : (hessianMatrix U.U U.smooth m.val).PosDef) (r : ℝ) (hr : 0 < r)
    (hrem : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ r →
      |U.U (m.val + y) - U.U m.val -
        quadraticPhase (hessianMatrix U.U U.smooth m.val) y| ≤
          quadraticPhase (hessianMatrix U.U U.smooth m.val) y / 8) (M : ℕ) :
    ∃ C > 0, ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      IntegrableOn (fun ξ : EuclideanSpace ℝ (Fin d) =>
        quadraticDensity (hessianMatrix U.U U.smooth m.val) 1 ξ *
          |normalizedWeight U.U m.val δ ξ - ∑ j ∈ Finset.range (2 * M + 2),
            eval (WithLp.ofLp ξ) (weightPoly (jet U.U U.smooth m.val) j) * δ ^ j|)
        (Metric.ball 0 (r / δ)) ∧
      (∫ ξ in Metric.ball 0 (r / δ),
        quadraticDensity (hessianMatrix U.U U.smooth m.val) 1 ξ *
          |normalizedWeight U.U m.val δ ξ - ∑ j ∈ Finset.range (2 * M + 2),
            eval (WithLp.ofLp ξ) (weightPoly (jet U.U U.smooth m.val) j) * δ ^ j|) ≤
        C * δ ^ (2 * M + 2) := by
  classical
  let H := hessianMatrix U.U U.smooth m.val
  let S := (7 / 8 : ℝ) • H
  have hS : S.PosDef := hH.smul (by norm_num : (0 : ℝ) < 7 / 8)
  have hcrit := ((A.mem_minima m.val).mp m.property).fderiv_eq_zero
  have hR := (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).starConvex
    (Metric.mem_closedBall_self hr.le)
  have hrem' : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r,
      |U.U (m.val + y) - U.U m.val - quadraticTerm U.U m.val y| ≤
        precisionQuadratic H y / 8 := by
    intro y hy
    rw [minimum_quadratic U.U U.smooth,
      show precisionQuadratic H y = quadraticPhase H y from
        (quadraticPhase_eq_dotProduct H y).symm]
    exact hrem y (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy)
  obtain ⟨K, hK, hbound⟩ := normalized_weight_remainder U.U U.smooth m.val _ hR H hH
    hcrit hrem' (2 * M + 1)
  let g : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun ξ => quadraticDensity S 1 ξ * (1 + ‖ξ‖) ^ (3 * (2 * M + 2))
  have hg (ξ) : 0 ≤ g ξ := by dsimp [g, quadraticDensity]; positivity
  have hgInt : Integrable g := by
    obtain ⟨_, hZ, _, hμ, _⟩ := gaussian_precision_density S hS
    have hm := (Time.gaussian_moments_and_rescaled_tails S hS).2.2.2.2.1
      (3 * (2 * M + 2))
    rw [hμ] at hm
    have hd : Measurable (fun ξ => ENNReal.ofReal
        (quadraticDensity S 1 ξ / quadraticNormalization S 1)) := by
      unfold quadraticDensity quadraticPhase
      fun_prop
    have h := (integrable_withDensity_iff_integrable_smul' hd
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hm
    have hn (ξ) : 0 ≤ quadraticDensity S 1 ξ / quadraticNormalization S 1 :=
      div_nonneg (Real.exp_nonneg _) hZ.le
    simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul] at h
    convert h.const_mul (quadraticNormalization S 1) using 1
    ext ξ
    dsimp only [g]
    field_simp [hZ.ne']
  have hgIntegral : 0 ≤ ∫ ξ, g ξ := integral_nonneg hg
  refine ⟨K * ((∫ ξ, g ξ) + 1), by positivity, fun δ hδ hδ₁ => ?_⟩
  let T := fun ξ : EuclideanSpace ℝ (Fin d) => ∑ j ∈ Finset.range (2 * M + 2),
    eval (WithLp.ofLp ξ) (weightPoly (jet U.U U.smooth m.val) j) * δ ^ j
  let f := fun ξ => quadraticDensity H 1 ξ * |normalizedWeight U.U m.val δ ξ - T ξ|
  let ball := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / δ)
  change IntegrableOn f ball ∧ (∫ ξ in ball, f ξ) ≤ _
  have hf (ξ) : 0 ≤ f ξ := mul_nonneg (Real.exp_nonneg _) (abs_nonneg _)
  have hpoint (ξ) (hξ : ξ ∈ ball) : f ξ ≤ (K * δ ^ (2 * M + 2)) * g ξ := by
    have hnorm : ‖ξ‖ < r / δ := by
      simpa only [ball, Metric.mem_ball, dist_zero_right] using hξ
    have hξR : δ • ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hδ]
      exact (mul_comm δ ‖ξ‖).trans_le ((lt_div_iff₀ hδ).mp hnorm).le
    have hb := hbound δ hδ.le hδ₁ ξ hξR
    simp only [show 2 * M + 1 + 1 = 2 * M + 2 by omega, mul_comm (δ ^ _) (eval _ _)] at hb
    have hprod : quadraticDensity H 1 ξ * Real.exp (precisionQuadratic H ξ / 8) =
        quadraticDensity S 1 ξ := by
      have hphase : quadraticPhase S ξ = (7 / 8) * precisionQuadratic H ξ := by
        rw [quadraticPhase_eq_dotProduct]
        simp only [S, precisionQuadratic, smul_mulVec, dotProduct_smul, smul_eq_mul]
        ring
      rw [quadraticDensity, quadraticDensity, hphase, quadraticPhase_eq_dotProduct,
        ← Real.exp_add, div_one, div_one]
      change Real.exp (-precisionQuadratic H ξ + precisionQuadratic H ξ / 8) = _
      congr 1
      ring
    calc
      f ξ ≤ quadraticDensity H 1 ξ *
          (K * δ ^ (2 * M + 2) * (1 + ‖ξ‖) ^ (3 * (2 * M + 2)) *
            Real.exp (precisionQuadratic H ξ / 8)) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)
      _ = _ := by dsimp only [g]; rw [← hprod]; ring
  have hs := (rescaled_taylor_continuation_and_remainder U.U U.smooth m.val _
    (isCompact_closedBall m.val (1 : ℝ)) (convex_closedBall _ _)
    (Metric.mem_closedBall_self one_pos.le)).1
  have hw : Continuous (normalizedWeight U.U m.val δ) :=
    Real.continuous_exp.comp
      ((hs.continuous.comp (continuous_const.prodMk continuous_id)).neg)
  have hT : Continuous T := continuous_finsetSum _ fun j _ =>
    ((weightPoly _ j).continuous_eval.comp (PiLp.continuous_ofLp 2 _)).mul continuous_const
  have hInt : IntegrableOn f ball := by
    refine (hgInt.const_mul (K * δ ^ (2 * M + 2))).integrableOn.mono' ?_ ?_
    · have hden : Continuous (quadraticDensity H 1) := by
        unfold quadraticDensity
        exact ((continuous_quadraticPhase H).neg.div_const 1).rexp
      exact (hden.mul (hw.sub hT).abs).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball] with ξ hξ
      rw [Real.norm_of_nonneg (hf ξ)]
      exact hpoint ξ hξ
  refine ⟨hInt, ?_⟩
  calc
    (∫ ξ in ball, f ξ) ≤ ∫ ξ in ball, (K * δ ^ (2 * M + 2)) * g ξ :=
      setIntegral_mono_on hInt (hgInt.const_mul _).integrableOn measurableSet_ball hpoint
    _ ≤ ∫ ξ, (K * δ ^ (2 * M + 2)) * g ξ :=
      setIntegral_le_integral (hgInt.const_mul _)
        (ae_of_all _ fun ξ => mul_nonneg (by positivity) (hg ξ))
    _ = K * (∫ ξ, g ξ) * δ ^ (2 * M + 2) := by rw [integral_const_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hK.le)
      (pow_nonneg hδ.le _)

private theorem minimum_mass_rescaled {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (m : ↥A.minima)
    (hH : (hessianMatrix U.U U.smooth m.val).PosDef)
    (r : ℝ) (ε : Ioc (0 : ℝ) 1) :
    (∫ x in Metric.ball m.val r, gibbsDensity U.U ε x) /
      (((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-U.U m.val / ε)) *
        quadraticNormalization (hessianMatrix U.U U.smooth m.val) 1) =
      ∫ ξ in Metric.ball 0 (r / Real.sqrt (ε : ℝ)),
        normalizedWeight U.U m.val (Real.sqrt (ε : ℝ)) ξ
          ∂gaussianOfPrecision (hessianMatrix U.U U.smooth m.val) hH := by
  let H := hessianMatrix U.U U.smooth m.val
  let δ := Real.sqrt (ε : ℝ)
  have hδ : 0 < δ := Real.sqrt_pos.mpr ε.property.1
  have hδsq : δ ^ 2 = (ε : ℝ) := Real.sq_sqrt ε.property.1.le
  have hcrit := ((A.mem_minima m.val).mp m.property).fderiv_eq_zero
  have htaylor (y : EuclideanSpace ℝ (Fin d)) :
      taylorValue U.U m.val 2 y = U.U m.val + quadraticPhase H y := by
    rw [← minimum_quadratic U.U U.smooth]
    simp only [taylorValue, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply,
      hcrit, zero_apply, quadraticTerm]
    norm_num [Nat.factorial]
  obtain ⟨_, hid, _⟩ :=
    rescaled_taylor_continuation_and_remainder U.U U.smooth m.val _
      (isCompact_closedBall m.val (1 : ℝ)) (convex_closedBall _ _)
      (Metric.mem_closedBall_self one_pos.le)
  have hweight (ξ : EuclideanSpace ℝ (Fin d)) :
      Real.exp (-U.U (m.val + δ • ξ) / (ε : ℝ)) =
        Real.exp (-U.U m.val / (ε : ℝ)) *
          (quadraticDensity H 1 ξ * normalizedWeight U.U m.val δ ξ) := by
    have ht := hid δ ξ
    rw [htaylor, quadraticPhase_smul, hδsq] at ht
    simp only [quadraticDensity, normalizedWeight_apply, div_one, ← Real.exp_add]
    congr 1
    field_simp [ε.property.1.ne']
    linarith only [ht]
  have hshift := (measurePreserving_add_right volume m.val).setIntegral_preimage_emb
    (Homeomorph.addRight m.val).measurableEmbedding
    (fun x => Real.exp (-U.U x / ε)) (Metric.ball m.val r)
  have hpre : (fun x => x + m.val) ⁻¹' Metric.ball m.val r = Metric.ball 0 r := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]
  rw [hpre] at hshift
  have hball : δ • Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / δ) =
      Metric.ball 0 r := by
    rw [smul_ball hδ.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hδ,
      mul_div_cancel₀ _ hδ.ne']
  have hdilate := Measure.setIntegral_comp_smul_of_pos volume
    (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-U.U (x + m.val) / ε))
    (Metric.ball 0 (r / δ)) hδ
  rw [hball, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul,
    hshift] at hdilate
  have hmass : (∫ x in Metric.ball m.val r, gibbsDensity U.U ε x) =
      δ ^ d * Real.exp (-U.U m.val / (ε : ℝ)) *
      (∫ ξ in Metric.ball 0 (r / δ), quadraticDensity H 1 ξ * normalizedWeight U.U m.val δ ξ) := by
    have hidensity : (∫ ξ in Metric.ball 0 (r / δ),
        Real.exp (-U.U (δ • ξ + m.val) / (ε : ℝ))) =
        Real.exp (-U.U m.val / (ε : ℝ)) *
          (∫ ξ in Metric.ball 0 (r / δ),
            quadraticDensity H 1 ξ * normalizedWeight U.U m.val δ ξ) := by
      simp_rw [add_comm (δ • _) m.val, hweight]
      exact integral_const_mul _ _
    rw [hidensity] at hdilate
    change _ = _ * (∫ x in Metric.ball m.val r, gibbsDensity U.U ε x) at hdilate
    have h := (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero d hδ.ne')).mp hdilate
    simpa only [mul_assoc] using h.symm
  have hp : δ ^ d = (ε : ℝ) ^ ((d : ℝ) / 2) := by
    dsimp only [δ]
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul ε.property.1.le]
    congr 1
    ring
  obtain ⟨_, hZpos, _, hμ, _⟩ := gaussian_precision_density H hH
  have hm : Measurable (fun ξ => ENNReal.ofReal
      (quadraticDensity H 1 ξ / quadraticNormalization H 1)) := by
    unfold quadraticDensity quadraticPhase
    fun_prop
  have hn (ξ) : 0 ≤ quadraticDensity H 1 ξ / quadraticNormalization H 1 :=
    div_nonneg (Real.exp_nonneg _) hZpos.le
  rw [hμ, setIntegral_withDensity_eq_setIntegral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_ball]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul, div_mul_eq_mul_div, integral_div]
  rw [hmass, hp]
  change _ / ((_ * _) * quadraticNormalization H 1) = _
  field_simp [hZpos.ne', Real.exp_ne_zero,
    (Real.rpow_pos_of_pos ε.property.1 ((d : ℝ) / 2)).ne']
  rfl

private theorem minimum_gaussian_polynomial_sum {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (m : ↥A.minima)
    (hH : (hessianMatrix U.U U.smooth m.val).PosDef) (M : ℕ)
    (ε : Ioc (0 : ℝ) 1) :
    (∑ j ∈ Finset.range (2 * M + 2),
      gaussMean (hessianMatrix U.U U.smooth m.val) hH
        (weightPoly (jet U.U U.smooth m.val) j) *
          (Real.sqrt (ε : ℝ)) ^ j) =
      ∑ n ∈ Finset.range (M + 1),
        massCoeff (hessianMatrix U.U U.smooth m.val) hH
          (jet U.U U.smooth m.val) n * (ε : ℝ) ^ n := by
  have hc := ((A.mem_minima m.val).mp m.property).fderiv_eq_zero
  have hodd (n : ℕ) :
      gaussMean (hessianMatrix U.U U.smooth m.val) hH
        (weightPoly (jet U.U U.smooth m.val) (2 * n + 1)) = 0 := by
    apply (Time.gaussian_moments_and_rescaled_tails _ hH).2.2.2.2.2.1
    intro ξ
    rw [weight_polynomial_parity U.U U.smooth m.val hc, pow_add, pow_mul, neg_one_sq,
      one_pow, one_mul, pow_one, neg_one_mul]
  rw [show 2 * M + 2 = 2 * (M + 1) by omega, Finset.sum_range_two_mul]
  simp only [hodd, zero_mul, Finset.sum_const_zero, add_zero, pow_mul,
    Real.sq_sqrt ε.property.1.le, minimum_massCoeff_eq_gaussMean A m hH]


private theorem minimum_small_ball_expansion {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (m : ↥A.minima)
    (hH : (hessianMatrix U.U U.smooth m.val).PosDef) (r : ℝ) (hr : 0 < r)
    (hrem : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ≤ r →
      |U.U (m.val + y) - U.U m.val -
        quadraticPhase (hessianMatrix U.U U.smooth m.val) y| ≤
          quadraticPhase (hessianMatrix U.U U.smooth m.val) y / 8) (M : ℕ) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |(∫ x in Metric.ball m.val r, gibbsDensity U.U ε x) /
        (((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-U.U m.val / ε)) *
          quadraticNormalization (hessianMatrix U.U U.smooth m.val) 1) -
        ∑ n ∈ Finset.range (M + 1),
          massCoeff (hessianMatrix U.U U.smooth m.val) hH
            (jet U.U U.smooth m.val) n * (ε : ℝ) ^ n| ≤ C * (ε : ℝ) ^ (M + 1) := by
  classical
  let H := hessianMatrix U.U U.smooth m.val
  obtain ⟨K, hK, hrem⟩ := minimum_weight_integrated A m hH r hr hrem M
  let p := fun j => weightPoly (jet U.U U.smooth m.val) j
  let μ := gaussianOfPrecision H hH
  let Z := quadraticNormalization H 1
  have hZ : 0 < Z := (gaussian_precision_density H hH).2.1
  have hp (j : ℕ) : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      eval (WithLp.ofLp ξ) (p j)) μ :=
    (Time.gaussian_moments_and_rescaled_tails H hH).2.2.2.1 (p j)
  choose B c hB hc htail using fun j : ℕ =>
    ((gaussian_normalization_moments_tails H hH).1 1 zero_lt_one).2.2.2 (p j) r hr
  let D := fun j => (B j / Z) * ((M + 1).factorial : ℝ) / c j ^ (M + 1)
  let s := Finset.range (2 * M + 2)
  refine ⟨K / Z + ∑ j ∈ s, D j, 1, one_pos, fun ε _ => ?_⟩
  let δ := Real.sqrt (ε : ℝ)
  let ball := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / δ)
  let T := fun ξ : EuclideanSpace ℝ (Fin d) =>
    ∑ j ∈ s, eval (WithLp.ofLp ξ) (p j) * δ ^ j
  have hδ : 0 < δ := Real.sqrt_pos.mpr ε.property.1
  have hδsq : δ ^ 2 = (ε : ℝ) := Real.sq_sqrt ε.property.1.le
  have hδone : δ ≤ 1 := by
    have h := ε.property.2
    nlinarith only [h, hδsq, hδ.le]
  obtain ⟨_, hbound⟩ := hrem δ hδ hδone
  change (∫ ξ in ball, quadraticDensity H 1 ξ * |normalizedWeight U.U m.val δ ξ - T ξ|) ≤
    K * δ ^ (2 * M + 2) at hbound
  have hT : IntegrableOn T ball μ :=
    integrable_finsetSum s fun j _ => ((hp j).mul_const (δ ^ j)).integrableOn
  obtain ⟨hsm, _⟩ :=
    rescaled_taylor_continuation_and_remainder U.U U.smooth m.val _
      (isCompact_closedBall m.val (1 : ℝ)) (convex_closedBall _ _)
      (Metric.mem_closedBall_self one_pos.le)
  have hw : Continuous (normalizedWeight U.U m.val δ) :=
    (Real.continuous_exp.comp
      ((hsm.continuous.comp (continuous_const.prodMk continuous_id)).neg))
  have hwi : IntegrableOn (normalizedWeight U.U m.val δ) ball μ := by
    have hclosed := hw.continuousOn.integrableOn_compact (μ := μ)
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (r / δ))
    exact hclosed.mono_set Metric.ball_subset_closedBall
  have hμ : μ = volume.withDensity (fun ξ => ENNReal.ofReal
      (quadraticDensity H 1 ξ / Z)) := (gaussian_precision_density H hH).2.2.2.1
  have hm : Measurable (fun ξ => ENNReal.ofReal (quadraticDensity H 1 ξ / Z)) := by
    unfold quadraticDensity quadraticPhase
    fun_prop
  have hn (ξ) : 0 ≤ quadraticDensity H 1 ξ / Z :=
    div_nonneg (Real.exp_nonneg _) hZ.le
  have hpow : δ ^ (2 * M + 2) = (ε : ℝ) ^ (M + 1) := by
    rw [show 2 * M + 2 = 2 * (M + 1) by omega, pow_mul, hδsq]
  have hR : |(∫ ξ in ball, normalizedWeight U.U m.val δ ξ ∂μ) - ∫ ξ in ball, T ξ ∂μ| ≤
      (K / Z) * (ε : ℝ) ^ (M + 1) := by
    rw [← integral_sub hwi hT]
    calc
      _ ≤ ∫ ξ in ball, |normalizedWeight U.U m.val δ ξ - T ξ| ∂μ :=
        abs_integral_le_integral_abs
      _ = (∫ ξ in ball, quadraticDensity H 1 ξ *
          |normalizedWeight U.U m.val δ ξ - T ξ|) / Z := by
        rw [hμ, setIntegral_withDensity_eq_setIntegral_toReal_smul hm
          (.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_ball]
        simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul,
          div_mul_eq_mul_div, integral_div]
        rfl
      _ ≤ (K * δ ^ (2 * M + 2)) / Z := div_le_div_of_nonneg_right hbound hZ.le
      _ = _ := by rw [hpow]; ring
  let a := fun j => gaussMean H hH (p j)
  have hS : |(∫ ξ in ball, T ξ ∂μ) - ∑ j ∈ s, a j * δ ^ j| ≤
      (∑ j ∈ s, D j) * (ε : ℝ) ^ (M + 1) := by
    have hsum : (∫ ξ in ball, T ξ ∂μ) =
        ∑ j ∈ s, (∫ ξ in ball, eval (WithLp.ofLp ξ) (p j) ∂μ) * δ ^ j := by
      rw [show (∫ ξ in ball, T ξ ∂μ) =
        ∫ ξ in ball, ∑ j ∈ s, eval (WithLp.ofLp ξ) (p j) * δ ^ j ∂μ from rfl,
        integral_finsetSum s (fun j _ => ((hp j).mul_const _).integrableOn)]
      simp only [integral_mul_const]
    rw [hsum, ← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j ∈ s, |(∫ ξ in ball, eval (WithLp.ofLp ξ) (p j) ∂μ) * δ ^ j -
          a j * δ ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ s, D j * (ε : ℝ) ^ (M + 1) := by
        apply Finset.sum_le_sum
        intro j _
        have htailμ : (∫ ξ in ballᶜ, |eval (WithLp.ofLp ξ) (p j)| ∂μ) ≤
            (B j / Z) * Real.exp (-c j / (ε : ℝ)) := by
          rw [hμ, setIntegral_withDensity_eq_setIntegral_toReal_smul hm
            (.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_ball.compl]
          simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul,
            div_mul_eq_mul_div, integral_div]
          have hset : ballᶜ = {ξ : EuclideanSpace ℝ (Fin d) |
              r / Real.sqrt (ε : ℝ) ≤ ‖ξ‖} := by
            ext ξ
            simp only [ball, δ, mem_compl_iff, Metric.mem_ball, dist_zero_right,
              not_lt, mem_ofPred_eq]
          have ht : (∫ ξ in ballᶜ,
              quadraticDensity H 1 ξ * |eval (WithLp.ofLp ξ) (p j)|) ≤
                B j * Real.exp (-c j / (ε : ℝ)) := by
            rw [hset]
            simpa only [quadraticDensity, div_one, quadraticPhase_eq_dotProduct,
              precisionQuadratic, neg_one_mul, mul_comm (Real.exp _) (|_|)] using htail j ε
          exact (div_le_div_of_nonneg_right ht hZ.le).trans_eq (by ring)
        have hexp : Real.exp (-c j / (ε : ℝ)) ≤
            (((M + 1).factorial : ℝ) / c j ^ (M + 1)) * (ε : ℝ) ^ (M + 1) := by
          have ht := TauCeti.exp_neg_le_factorial_div_pow (div_pos (hc j) ε.property.1)
            (M + 1)
          rw [← neg_div, div_pow] at ht
          convert ht using 1
          field_simp
        have herror : |(∫ ξ in ball, eval (WithLp.ofLp ξ) (p j) ∂μ) - a j| ≤
            D j * (ε : ℝ) ^ (M + 1) := by
          have hid : (∫ ξ in ball, eval (WithLp.ofLp ξ) (p j) ∂μ) - a j =
              -(∫ ξ in ballᶜ, eval (WithLp.ofLp ξ) (p j) ∂μ) := by
            dsimp only [a]
            rw [setIntegral_compl measurableSet_ball (hp j), gaussMean_eq_integral]
            ring
          rw [hid, abs_neg, ← Real.norm_eq_abs]
          calc
            _ ≤ ∫ ξ in ballᶜ, ‖eval (WithLp.ofLp ξ) (p j)‖ ∂μ :=
              norm_integral_le_integral_norm _
            _ ≤ (B j / Z) * Real.exp (-c j / (ε : ℝ)) := by
              simpa only [Real.norm_eq_abs] using htailμ
            _ ≤ (B j / Z) *
                ((((M + 1).factorial : ℝ) / c j ^ (M + 1)) * (ε : ℝ) ^ (M + 1)) :=
              mul_le_mul_of_nonneg_left hexp (div_nonneg (hB j).le hZ.le)
            _ = _ := by dsimp only [D]; ring
        rw [← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg hδ.le _)]
        calc
          _ ≤ |(∫ ξ in ball, eval (WithLp.ofLp ξ) (p j) ∂μ) - a j| * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hδ.le hδone) (abs_nonneg _)
          _ ≤ D j * (ε : ℝ) ^ (M + 1) := by
            rw [mul_one]
            exact herror
      _ = _ := (Finset.sum_mul _ _ _).symm
  rw [minimum_mass_rescaled A m hH r ε,
    ← minimum_gaussian_polynomial_sum A m hH M ε]
  exact (abs_sub_le (∫ ξ in ball, normalizedWeight U.U m.val δ ξ ∂μ)
    (∫ ξ in ball, T ξ ∂μ) (∑ j ∈ s, a j * δ ^ j)).trans
      ((add_le_add hR hS).trans_eq (by ring))


/-- The mass of each supplied minimum ball has its all-orders Gaussian expansion. -/
theorem minimum_ball_mass_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (m : ↥A.minima)
    (hQ : (hessianMatrix U.U U.smooth m.val).PosDef) (N : ℕ) :
    ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |(∫ x in A.ball m, gibbsDensity U.U ε x) /
        ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-U.U m.val / ε)) -
        minimumMassLeading A m * ∑ n ∈ Finset.range (N + 1),
          massCoeff (hessianMatrix U.U U.smooth m.val) hQ
            (jet U.U U.smooth m.val) n * (ε : ℝ) ^ n| ≤ C * (ε : ℝ) ^ (N + 1) := by
  obtain ⟨r, hr, hrA, hrem, gap, hgap, hgapBound⟩ := minimum_ball_gap A m hQ
  obtain ⟨K, η, hη, hsmall⟩ := minimum_small_ball_expansion A m hQ r hr hrem N
  let Z := quadraticNormalization (hessianMatrix U.U U.smooth m.val) 1
  have hZ : 0 < Z := (gaussian_precision_density _ hQ).2.1
  have hleading : minimumMassLeading A m = Z := by
    simp only [minimumMassLeading, Z, quadraticNormalization, mul_one]
  let p : ℝ := (d : ℝ) / 2
  let σ : ℝ := p + (N + 1 : ℕ)
  obtain ⟨D, hD, hbound⟩ := TauCeti.exists_rpow_mul_exp_neg_mul_le
    (show 0 ≤ σ by dsimp [σ, p]; positivity) hgap
  let R := A.ball m \ Metric.ball m.val r
  let v := volume.real R
  refine ⟨Z * K + v * D, η, hη, fun ε hε => ?_⟩
  let scale := (ε : ℝ) ^ p * Real.exp (-U.U m.val / ε)
  let series := ∑ n ∈ Finset.range (N + 1),
    massCoeff (hessianMatrix U.U U.smooth m.val) hQ
      (jet U.U U.smooth m.val) n * (ε : ℝ) ^ n
  have he := ε.property.1
  have hscale : 0 < scale := mul_pos (Real.rpow_pos_of_pos he _) (Real.exp_pos _)
  have hscaled : |(∫ x in Metric.ball m.val r, gibbsDensity U.U ε x) / scale -
      Z * series| ≤ (Z * K) * (ε : ℝ) ^ (N + 1) := by
    have h := mul_le_mul_of_nonneg_left (hsmall ε hε) hZ.le
    have hid : (∫ x in Metric.ball m.val r, gibbsDensity U.U ε x) / scale - Z * series =
        Z * ((∫ x in Metric.ball m.val r, gibbsDensity U.U ε x) / (scale * Z) -
          series) := by field_simp [hZ.ne']
    rw [hid, abs_mul, abs_of_pos hZ]
    exact h.trans_eq (mul_assoc _ _ _).symm
  have hint : IntegrableOn (gibbsDensity U.U ε) (A.ball m) :=
    (continuous_gibbsDensity U.smooth.continuous ε).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)
  have hsubset : Metric.ball m.val r ⊆ A.ball m :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrA.le)
  have hdiff : (∫ x in R, gibbsDensity U.U ε x) =
      (∫ x in A.ball m, gibbsDensity U.U ε x) -
        ∫ x in Metric.ball m.val r, gibbsDensity U.U ε x :=
    setIntegral_sdiff measurableSet_ball hint hsubset
  have hvol : volume R < ⊤ :=
    (measure_mono sdiff_subset).trans_lt measure_closedBall_lt_top
  have hnum : |(∫ x in A.ball m, gibbsDensity U.U ε x) -
      ∫ x in Metric.ball m.val r, gibbsDensity U.U ε x| ≤
        v * Real.exp (-(U.U m.val + gap) / (ε : ℝ)) := by
    rw [← hdiff, ← Real.norm_eq_abs, mul_comm]
    refine norm_setIntegral_le_of_norm_le_const hvol fun x hx => ?_
    rw [Real.norm_of_nonneg (gibbsDensity_pos U.U ε x).le, gibbsDensity]
    exact Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg (hgapBound x hx)) he.le)
  have hpoly : ((ε : ℝ) ^ p)⁻¹ * Real.exp (-gap / (ε : ℝ)) ≤
      D * (ε : ℝ) ^ (N + 1) := by
    have hb : (ε : ℝ) ^ (-σ) * Real.exp (-gap / (ε : ℝ)) ≤ D := by
      simpa only [Real.rpow_neg_eq_inv_rpow, div_eq_mul_inv, neg_mul] using
        hbound ((ε : ℝ)⁻¹) (inv_nonneg.mpr he.le)
    have hp : (ε : ℝ) ^ σ = (ε : ℝ) ^ p * (ε : ℝ) ^ (N + 1) := by
      rw [show σ = p + (N + 1 : ℕ) from rfl, Real.rpow_add he, Real.rpow_natCast]
    have hid : ((ε : ℝ) ^ p)⁻¹ * Real.exp (-gap / (ε : ℝ)) =
        ((ε : ℝ) ^ (-σ) * Real.exp (-gap / (ε : ℝ))) * (ε : ℝ) ^ (N + 1) := by
      rw [Real.rpow_neg he.le, hp]
      field_simp [he.ne', (Real.rpow_pos_of_pos he p).ne']
    rw [hid]
    exact mul_le_mul_of_nonneg_right hb (pow_nonneg he.le _)
  have hann : |(∫ x in A.ball m, gibbsDensity U.U ε x) / scale -
      (∫ x in Metric.ball m.val r, gibbsDensity U.U ε x) / scale| ≤
        (v * D) * (ε : ℝ) ^ (N + 1) := by
    rw [← sub_div, abs_div, abs_of_pos hscale]
    calc
      _ ≤ (v * Real.exp (-(U.U m.val + gap) / (ε : ℝ))) / scale :=
        div_le_div_of_nonneg_right hnum hscale.le
      _ = v * (((ε : ℝ) ^ p)⁻¹ * Real.exp (-gap / (ε : ℝ))) := by
        rw [show -(U.U m.val + gap) / (ε : ℝ) =
          -gap / (ε : ℝ) + -U.U m.val / (ε : ℝ) by ring, Real.exp_add]
        dsimp only [scale]
        field_simp [Real.exp_ne_zero]
      _ ≤ v * (D * (ε : ℝ) ^ (N + 1)) :=
        mul_le_mul_of_nonneg_left hpoly measureReal_nonneg
      _ = _ := (mul_assoc _ _ _).symm
  rw [hleading]
  exact (abs_sub_le ((∫ x in A.ball m, gibbsDensity U.U ε x) / scale)
    ((∫ x in Metric.ball m.val r, gibbsDensity U.U ε x) / scale) (Z * series)).trans
      ((add_le_add hann hscaled).trans_eq (by ring))

/-- Normalizing at the starting depth leaves an exponential factor for a higher minimum. -/
theorem higher_minimum_mass_bound {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (v : {v : ↥G.V // v.val ∉ P.D}) (m : ↥A.minima) (_hm : m.val ∈ v.val.val)
    (_hh : P.h < U.U m.val) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |(∫ x in A.ball m, gibbsDensity U.U ε x) /
        ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-P.h / ε))| ≤
        C * Real.exp (-(U.U m.val - P.h) / ε) := by
  have hQ := Geometry.hessian_posDef_of_isLocalMin U m.val ((A.mem_minima m.val).mp m.property)
  obtain ⟨K, ε₀, hε₀, hseries⟩ := minimum_ball_mass_expansion A m hQ 0
  let a := minimumMassLeading A m *
    massCoeff (hessianMatrix U.U U.smooth m.val) hQ (jet U.U U.smooth m.val) 0
  refine ⟨|a| + |K| + 1, ε₀, by positivity, hε₀, fun ε hε => ?_⟩
  let mass := ∫ x in A.ball m, gibbsDensity U.U ε x
  let p := (ε : ℝ) ^ ((d : ℝ) / 2)
  have herr : |mass / (p * Real.exp (-U.U m.val / ε)) - a| ≤ K * (ε : ℝ) := by
    simpa only [mass, p, a, Nat.zero_add, Finset.sum_range_one, pow_zero, mul_one, pow_one]
      using hseries ε hε
  have hbound : |mass / (p * Real.exp (-U.U m.val / ε))| ≤ |a| + |K| + 1 := by
    have hK : K * (ε : ℝ) ≤ |K| :=
      (mul_le_mul_of_nonneg_right (le_abs_self K) ε.property.1.le).trans
        (mul_le_of_le_one_right (abs_nonneg K) ε.property.2)
    have hdiff := (abs_sub_abs_le_abs_sub _ _).trans (herr.trans hK)
    exact (sub_le_iff_le_add'.mp hdiff).trans (le_add_of_nonneg_right zero_le_one)
  have hgap : -(U.U m.val - P.h) / (ε : ℝ) = -U.U m.val / ε - (-P.h / ε) := by
    ring
  have hscale : mass / (p * Real.exp (-P.h / ε)) =
      (mass / (p * Real.exp (-U.U m.val / ε))) * Real.exp (-(U.U m.val - P.h) / ε) := by
    rw [hgap, Real.exp_sub, div_mul_div_comm]
    field_simp [Real.exp_ne_zero, (Real.rpow_pos_of_pos ε.property.1 ((d : ℝ) / 2)).ne']
  change |mass / (p * Real.exp (-P.h / ε))| ≤ _
  rw [hscale, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right hbound (Real.exp_nonneg _)

end EyringKramer.Multiwell.Mass

end
