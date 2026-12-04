/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Time.Objects
public import EyringKramer.Frozen.Defs.WellMass
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.Jet
import EyringKramer.Time.MinimumWeight
import EyringKramer.Time.MinimumWeights
import EyringKramer.Time.Precisions
import EyringKramer.Time.GaussianMoments
import EyringKramer.Time.MassBallComparison
import EyringKramer.Localization.WellMass
import EyringKramer.Lib.Gaussian.Normalization
import EyringKramer.Lib.Calculus.RescaledTaylor
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Algebra.BigOperators.Finset.Range

/-!
# The all-orders Laplace expansion on every admissible mass ball

The ratio `wellMass Ba ε / wellMassLeading V ε` has coefficients given by the Gaussian
means of the even minimum weight polynomials, with a remainder of order `ε ^ (M + 1)`
after truncation at order `M`, for every fixed admissible mass ball.
-/

public noncomputable section

open MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal Pointwise

namespace EyringKramer.Time

variable {d : ℕ}

private theorem gaussian_setIntegral (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (s : Set (EuclideanSpace ℝ (Fin d))) (hs : MeasurableSet s)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    (∫ x in s, f x ∂gaussianOfPrecision S hS) =
      (∫ x in s, quadraticDensity S 1 x * f x) / quadraticNormalization S 1 := by
  obtain ⟨_, hZ, _, hμ, _⟩ := gaussian_precision_density S hS
  have hm : AEMeasurable (fun x => quadraticDensity S 1 x / quadraticNormalization S 1)
      (volume.restrict s) := by
    unfold quadraticDensity quadraticPhase
    fun_prop
  rw [hμ, restrict_withDensity hs,
    TauCeti.MeasureTheory.integral_withDensity_ofReal hm
      (ae_of_all _ fun x => div_nonneg (Real.exp_nonneg _) hZ.le)]
  simp only [smul_eq_mul, div_mul_eq_mul_div, integral_div]

private theorem gaussian_integrableOn (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (s : Set (EuclideanSpace ℝ (Fin d))) (hs : MeasurableSet s)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : IntegrableOn (fun x => quadraticDensity S 1 x * f x) s) :
    IntegrableOn f s (gaussianOfPrecision S hS) := by
  obtain ⟨_, hZ, _, hμ, _⟩ := gaussian_precision_density S hS
  have hm : AEMeasurable (fun x => quadraticDensity S 1 x / quadraticNormalization S 1)
      (volume.restrict s) := by
    unfold quadraticDensity quadraticPhase
    fun_prop
  rw [IntegrableOn, hμ, restrict_withDensity hs,
    TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff hm
      (ae_of_all _ fun x => div_nonneg (Real.exp_nonneg _) hZ.le)]
  simpa only [smul_eq_mul, div_mul_eq_mul_div] using hf.div_const _

private theorem well_mass_rescaled (V : EKPotential d)
    (hH : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef)
    (Ba : MassBall V) (ε : Ioc (0 : ℝ) 1) :
    wellMass Ba ε / wellMassLeading V ε =
      ∫ ξ in Metric.ball 0 (Ba.r / Real.sqrt (ε : ℝ)),
        minimumWeight V (Real.sqrt (ε : ℝ)) ξ
          ∂gaussianOfPrecision (hessianMatrix V.U V.isEKPotential.smooth V.mA) hH := by
  let H := hessianMatrix V.U V.isEKPotential.smooth V.mA
  let δ := Real.sqrt (ε : ℝ)
  have hδ : 0 < δ := Real.sqrt_pos.mpr ε.property.1
  have hδsq : δ ^ 2 = (ε : ℝ) := Real.sq_sqrt ε.property.1.le
  obtain ⟨_, hid, _⟩ :=
    rescaled_taylor_continuation_and_remainder V.U V.isEKPotential.smooth V.mA _
      (isCompact_closedBall V.mA (1 : ℝ)) (convex_closedBall _ _)
      (Metric.mem_closedBall_self one_pos.le)
  have hweight (ξ : EuclideanSpace ℝ (Fin d)) :
      Real.exp (-V.U (V.mA + δ • ξ) / (ε : ℝ)) =
        Real.exp (-V.U V.mA / (ε : ℝ)) *
          (quadraticDensity H 1 ξ * minimumWeight V δ ξ) := by
    have ht := hid δ ξ
    have hTaylor := minimum_taylorValue_two V δ ξ
    rw [hTaylor, hδsq] at ht
    simp only [quadraticDensity, minimumWeight, div_one, ← Real.exp_add]
    congr 1
    field_simp [ε.property.1.ne']
    linarith only [ht]
  have hshift := (measurePreserving_add_right volume V.mA).setIntegral_preimage_emb
    (Homeomorph.addRight V.mA).measurableEmbedding
    (fun x => Real.exp (-V.U x / ε)) (Metric.ball V.mA Ba.r)
  have hpre : (fun x => x + V.mA) ⁻¹' Metric.ball V.mA Ba.r = Metric.ball 0 Ba.r := by
    ext x
    simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, sub_zero]
  rw [hpre] at hshift
  have hball : δ • Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Ba.r / δ) =
      Metric.ball 0 Ba.r := by
    rw [smul_ball hδ.ne', smul_zero, Real.norm_eq_abs, abs_of_pos hδ,
      mul_div_cancel₀ _ hδ.ne']
  have hdilate := Measure.setIntegral_comp_smul_of_pos volume
    (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-V.U (x + V.mA) / ε))
    (Metric.ball 0 (Ba.r / δ)) hδ
  rw [hball, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul,
    hshift] at hdilate
  have hmass : wellMass Ba ε = δ ^ d * Real.exp (-V.U V.mA / (ε : ℝ)) *
      (∫ ξ in Metric.ball 0 (Ba.r / δ), quadraticDensity H 1 ξ * minimumWeight V δ ξ) := by
    have hidensity : (∫ ξ in Metric.ball 0 (Ba.r / δ),
        Real.exp (-V.U (δ • ξ + V.mA) / (ε : ℝ))) =
        Real.exp (-V.U V.mA / (ε : ℝ)) *
          (∫ ξ in Metric.ball 0 (Ba.r / δ),
            quadraticDensity H 1 ξ * minimumWeight V δ ξ) := by
      simp_rw [add_comm (δ • _) V.mA, hweight]
      exact integral_const_mul _ _
    rw [hidensity] at hdilate
    change _ = _ * wellMass Ba ε at hdilate
    have h := (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero d hδ.ne')).mp hdilate
    simpa only [mul_assoc] using h.symm
  have hZ : quadraticNormalization H ε = δ ^ d * quadraticNormalization H 1 := by
    have hp : δ ^ d = (ε : ℝ) ^ ((d : ℝ) / 2) := by
      dsimp only [δ]
      rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul ε.property.1.le]
      congr 1
      ring
    rw [hp, quadraticNormalization, quadraticNormalization, mul_one,
      Real.mul_rpow (by positivity : 0 ≤ 2 * Real.pi) ε.property.1.le]
    ring
  rw [gaussian_setIntegral H hH _ measurableSet_ball, hmass, wellMassLeading, hZ]
  have hZpos := (gaussian_precision_density H hH).2.1
  field_simp [hδ.ne', hZpos.ne', Real.exp_ne_zero]
  rfl

private theorem gaussian_ball_polynomial_error
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (p : MvPolynomial (Fin d) ℝ) (r : ℝ) (hr : 0 < r) (n : ℕ) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      |(∫ ξ in Metric.ball 0 (r / Real.sqrt (ε : ℝ)),
        eval (WithLp.ofLp ξ) p ∂gaussianOfPrecision S hS) - gaussMean S hS p| ≤
          C * (ε : ℝ) ^ n := by
  obtain ⟨_, _, _, hp, _, _, c, hc, htail⟩ := gaussian_moments_and_rescaled_tails S hS
  obtain ⟨C, hC, ε₀, hε₀, htail⟩ := htail p r hr
  let a := c * r ^ 2
  have ha : 0 < a := mul_pos hc (sq_pos_of_pos hr)
  refine ⟨C * ((n.factorial : ℝ) / a ^ n), by positivity, ε₀, hε₀, fun ε hε => ?_⟩
  have he : Real.exp (-c * r ^ 2 / (ε : ℝ)) ≤
      ((n.factorial : ℝ) / a ^ n) * (ε : ℝ) ^ n := by
    have h := TauCeti.exp_neg_le_factorial_div_pow (div_pos ha ε.property.1) n
    convert h using 1
    · congr 1
      dsimp [a]
      ring
    · rw [div_pow]
      field_simp
  have hid : (∫ ξ in Metric.ball 0 (r / Real.sqrt (ε : ℝ)),
      eval (WithLp.ofLp ξ) p ∂gaussianOfPrecision S hS) - gaussMean S hS p =
      -(∫ ξ in (Metric.ball 0 (r / Real.sqrt (ε : ℝ)))ᶜ,
        eval (WithLp.ofLp ξ) p ∂gaussianOfPrecision S hS) := by
    rw [setIntegral_compl measurableSet_ball (hp p), gaussMean_eq_integral]
    ring
  rw [hid, abs_neg, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ ξ in (Metric.ball 0 (r / Real.sqrt (ε : ℝ)))ᶜ,
        ‖eval (WithLp.ofLp ξ) p‖ ∂gaussianOfPrecision S hS :=
      norm_integral_le_integral_norm _
    _ ≤ C * Real.exp (-c * r ^ 2 / (ε : ℝ)) := by
      simpa only [Real.norm_eq_abs] using (htail ε hε).2
    _ ≤ C * (((n.factorial : ℝ) / a ^ n) * (ε : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left he hC.le
    _ = _ := (mul_assoc _ _ _).symm

private theorem minimum_gaussian_polynomial_sum (V : EKPotential d)
    (hH : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef) (M : ℕ)
    (ε : Ioc (0 : ℝ) 1) :
    (∑ j ∈ Finset.range (2 * M + 2),
      gaussMean (hessianMatrix V.U V.isEKPotential.smooth V.mA) hH
        (weightPoly (jet V.U V.isEKPotential.smooth V.mA) j) *
          (Real.sqrt (ε : ℝ)) ^ j) =
      ∑ n ∈ Finset.range (M + 1),
        massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hH
          (jet V.U V.isEKPotential.smooth V.mA) n * (ε : ℝ) ^ n := by
  have hodd (n : ℕ) :
      gaussMean (hessianMatrix V.U V.isEKPotential.smooth V.mA) hH
        (weightPoly (jet V.U V.isEKPotential.smooth V.mA) (2 * n + 1)) = 0 := by
    apply (gaussian_moments_and_rescaled_tails _ hH).2.2.2.2.2.1
    intro ξ
    rw [minimum_weight_parity, pow_add, pow_mul, neg_one_sq, one_pow, one_mul,
      pow_one, neg_one_mul]
  rw [show 2 * M + 2 = 2 * (M + 1) by omega, Finset.sum_range_two_mul]
  simp only [hodd, zero_mul, Finset.sum_const_zero, add_zero, pow_mul,
    Real.sq_sqrt ε.property.1.le, massCoeff]

/-- The normalized well mass has the Gaussian weight coefficients at every finite order. -/
theorem well_mass_small_ball_expansion (V : EKPotential d) :
    ∃ hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef,
      ∀ M : ℕ, ∃ r₀ > 0, ∀ Ba : MassBall V, Ba.r ≤ r₀ → ∃ C ε₀ : ℝ, 0 < ε₀ ∧
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |wellMass Ba ε / wellMassLeading V ε - ∑ n ∈ Finset.range (M + 1),
            massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
              (jet V.U V.isEKPotential.smooth V.mA) n * (ε : ℝ) ^ n| ≤
                C * (ε : ℝ) ^ (M + 1) := by
  classical
  let H := hessianMatrix V.U V.isEKPotential.smooth V.mA
  have hH : H.PosDef := (minimum_and_saddle_precisions V).2
  refine ⟨hH, fun M => ?_⟩
  obtain ⟨r₀, hr₀, hrem⟩ := (minimum_weight_integrated_remainder V M).2
  refine ⟨r₀, hr₀, fun Ba hBa => ?_⟩
  obtain ⟨A, hA, δ₀, hδ₀, hrem⟩ := hrem Ba.r Ba.r_pos hBa
  let p := fun j => weightPoly (jet V.U V.isEKPotential.smooth V.mA) j
  let μ := gaussianOfPrecision H hH
  let Z := quadraticNormalization H 1
  have hZ : 0 < Z := (gaussian_precision_density H hH).2.1
  have hp (j : ℕ) : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      eval (WithLp.ofLp ξ) (p j)) μ :=
    (gaussian_moments_and_rescaled_tails H hH).2.2.2.1 (p j)
  have hpc (j : ℕ) : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) =>
      eval (WithLp.ofLp ξ) (p j)) :=
    (p j).continuous_eval.comp (PiLp.continuous_ofLp 2 _)
  choose B hB e he htail using
    fun j => gaussian_ball_polynomial_error H hH (p j) Ba.r Ba.r_pos (M + 1)
  let s := Finset.range (2 * M + 2)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  let e₀ := s.inf' hs e
  have he₀ : 0 < e₀ := (Finset.lt_inf'_iff hs).mpr fun j _ => he j
  refine ⟨A / Z + ∑ j ∈ s, B j, min (δ₀ ^ 2) e₀,
    lt_min (sq_pos_of_pos hδ₀) he₀, fun ε hε => ?_⟩
  let δ := Real.sqrt (ε : ℝ)
  let ball := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (Ba.r / δ)
  let T := fun ξ : EuclideanSpace ℝ (Fin d) =>
    ∑ j ∈ s, eval (WithLp.ofLp ξ) (p j) * δ ^ j
  have hδ : 0 < δ := Real.sqrt_pos.mpr ε.property.1
  have hδsq : δ ^ 2 = (ε : ℝ) := Real.sq_sqrt ε.property.1.le
  have hδsmall : δ ≤ δ₀ := by
    have h := hε.trans (min_le_left _ _)
    nlinarith only [h, hδsq, hδ.le, hδ₀]
  have hδone : δ ≤ 1 := by
    have h := ε.property.2
    nlinarith only [h, hδsq, hδ.le]
  have hεj (j : ℕ) (hj : j ∈ s) : (ε : ℝ) ≤ e j :=
    (hε.trans (min_le_right _ _)).trans (Finset.inf'_le e hj)
  obtain ⟨hi, hbound⟩ := hrem δ hδ hδsmall
  change IntegrableOn (fun ξ => quadraticDensity H 1 ξ * |minimumWeight V δ ξ - T ξ|)
    ball at hi
  change (∫ ξ in ball, quadraticDensity H 1 ξ * |minimumWeight V δ ξ - T ξ|) ≤
    A * δ ^ (2 * M + 2) at hbound
  have hRabs : IntegrableOn (fun ξ => |minimumWeight V δ ξ - T ξ|) ball μ :=
    gaussian_integrableOn H hH ball measurableSet_ball _ hi
  have hT : IntegrableOn T ball μ :=
    integrable_finsetSum s fun j _ => ((hp j).mul_const (δ ^ j)).integrableOn
  have hTc : Continuous T := continuous_finsetSum s fun j _ => (hpc j).mul continuous_const
  obtain ⟨hsm, _⟩ :=
    rescaled_taylor_continuation_and_remainder V.U V.isEKPotential.smooth V.mA _
      (isCompact_closedBall V.mA (1 : ℝ)) (convex_closedBall _ _)
      (Metric.mem_closedBall_self one_pos.le)
  have hw : Continuous (minimumWeight V δ) :=
    (Real.continuous_exp.comp
      ((hsm.continuous.comp (continuous_const.prodMk continuous_id)).neg))
  have hRi : IntegrableOn (fun ξ => minimumWeight V δ ξ - T ξ) ball μ := by
    have hm : AEStronglyMeasurable (fun ξ => minimumWeight V δ ξ - T ξ)
        (μ.restrict ball) := by
      exact (hw.fun_sub hTc).aestronglyMeasurable
    apply (integrable_norm_iff hm).mp
    simpa only [Real.norm_eq_abs] using hRabs.integrable
  have hwi : IntegrableOn (minimumWeight V δ) ball μ := by
    simpa only [Pi.add_apply, sub_add_cancel] using hRi.fun_add hT
  have hpow : δ ^ (2 * M + 2) = (ε : ℝ) ^ (M + 1) := by
    rw [show 2 * M + 2 = 2 * (M + 1) by omega, pow_mul, hδsq]
  have hR : |(∫ ξ in ball, minimumWeight V δ ξ ∂μ) - ∫ ξ in ball, T ξ ∂μ| ≤
      (A / Z) * (ε : ℝ) ^ (M + 1) := by
    rw [← integral_sub hwi hT]
    calc
      _ ≤ ∫ ξ in ball, |minimumWeight V δ ξ - T ξ| ∂μ :=
        abs_integral_le_integral_abs
      _ = (∫ ξ in ball, quadraticDensity H 1 ξ * |minimumWeight V δ ξ - T ξ|) / Z :=
        gaussian_setIntegral H hH ball measurableSet_ball _
      _ ≤ (A * δ ^ (2 * M + 2)) / Z := div_le_div_of_nonneg_right hbound hZ.le
      _ = _ := by rw [hpow]; ring
  let a := fun j => gaussMean H hH (p j)
  have hS : |(∫ ξ in ball, T ξ ∂μ) - ∑ j ∈ s, a j * δ ^ j| ≤
      (∑ j ∈ s, B j) * (ε : ℝ) ^ (M + 1) := by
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
      _ ≤ ∑ j ∈ s, B j * (ε : ℝ) ^ (M + 1) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg hδ.le _)]
        calc
          _ ≤ |(∫ ξ in ball, eval (WithLp.ofLp ξ) (p j) ∂μ) - a j| * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ hδ.le hδone) (abs_nonneg _)
          _ ≤ B j * (ε : ℝ) ^ (M + 1) := by
            rw [mul_one]
            exact htail j ε (hεj j hj)
      _ = _ := (Finset.sum_mul _ _ _).symm
  rw [well_mass_rescaled V hH Ba ε, ← minimum_gaussian_polynomial_sum V hH M ε]
  exact (abs_sub_le (∫ ξ in ball, minimumWeight V δ ξ ∂μ)
    (∫ ξ in ball, T ξ ∂μ) (∑ j ∈ s, a j * δ ^ j)).trans
      ((add_le_add hR hS).trans_eq (by ring))

/-- Every fixed admissible mass ball has the same all-orders Laplace expansion. -/
theorem well_mass_expansion (V : EKPotential d) (Ba : MassBall V) :
    ∃ hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef,
      ∀ M : ℕ, ∃ C ε₀ : ℝ, 0 < ε₀ ∧
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |wellMass Ba ε / wellMassLeading V ε - ∑ n ∈ Finset.range (M + 1),
            massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
              (jet V.U V.isEKPotential.smooth V.mA) n * (ε : ℝ) ^ n| ≤
                C * (ε : ℝ) ^ (M + 1) := by
  classical
  obtain ⟨hHa, hsmall⟩ := well_mass_small_ball_expansion V
  refine ⟨hHa, fun M => ?_⟩
  obtain ⟨r₀, hr₀, hsmall⟩ := hsmall M
  let Bs : MassBall V :=
    ⟨min Ba.r r₀, lt_min Ba.r_pos hr₀,
      fun x hx => Ba.closedBall_subset (Metric.closedBall_subset_closedBall
        (min_le_left _ _) hx)⟩
  obtain ⟨A, η, hη, hsmall⟩ := hsmall Bs (min_le_right _ _)
  obtain ⟨B, hB, c, hc, θ, hθ, hcompare⟩ :=
    (well_mass_enlargement V Bs Ba (min_le_left _ _)).2
  obtain ⟨D, hD, ζ, hζ, hlower⟩ := Localization.well_mass_lower_bound V Bs
  let a := fun n => massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
    (jet V.U V.isEKPotential.smooth V.mA) n
  let K := |A| + ∑ n ∈ Finset.range (M + 1), |a n|
  let F : ℝ := ((M + 1).factorial : ℝ) / c ^ (M + 1)
  have hK : 0 ≤ K := add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨B * F * K + A, min η (min θ ζ), lt_min hη (lt_min hθ hζ), fun ε hε => ?_⟩
  have hεη := hε.trans (min_le_left _ _)
  have hεθ := (hε.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hεζ := (hε.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hmass : 0 < wellMass Bs ε :=
    (show 0 < D * (ε : ℝ) ^ ((d : ℝ) / 2) *
      Real.exp (-V.U V.mA / (ε : ℝ)) by positivity [ε.property.1]).trans_le (hlower ε hεζ)
  have hpoly : |∑ n ∈ Finset.range (M + 1), a n * (ε : ℝ) ^ n| ≤
      ∑ n ∈ Finset.range (M + 1), |a n| := by
    calc
      _ ≤ ∑ n ∈ Finset.range (M + 1), |a n * (ε : ℝ) ^ n| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro n _
        rw [abs_mul, abs_of_nonneg (pow_nonneg ε.property.1.le _)]
        exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ε.property.1.le ε.property.2)
  have hnormalized : |wellMass Bs ε / wellMassLeading V ε| ≤ K := by
    calc
      _ ≤ |wellMass Bs ε / wellMassLeading V ε -
          ∑ n ∈ Finset.range (M + 1), a n * (ε : ℝ) ^ n| +
          |∑ n ∈ Finset.range (M + 1), a n * (ε : ℝ) ^ n| := by
        simpa only [sub_add_cancel] using abs_add_le
          (wellMass Bs ε / wellMassLeading V ε -
            ∑ n ∈ Finset.range (M + 1), a n * (ε : ℝ) ^ n)
          (∑ n ∈ Finset.range (M + 1), a n * (ε : ℝ) ^ n)
      _ ≤ A * (ε : ℝ) ^ (M + 1) + ∑ n ∈ Finset.range (M + 1), |a n| :=
        add_le_add (hsmall ε hεη) hpoly
      _ ≤ K := by
        have hA := (mul_le_mul_of_nonneg_right (le_abs_self A)
          (pow_nonneg ε.property.1.le _)).trans
            (mul_le_of_le_one_right (abs_nonneg A)
              (pow_le_one₀ ε.property.1.le ε.property.2 (n := M + 1)))
        exact add_le_add hA (le_refl _)
  have hexp : Real.exp (-c / (ε : ℝ)) ≤ F * (ε : ℝ) ^ (M + 1) := by
    have h := TauCeti.exp_neg_le_factorial_div_pow (div_pos hc ε.property.1) (M + 1)
    rw [← neg_div, div_pow] at h
    convert h using 1
    dsimp only [F]
    field_simp
  have hdiff : |wellMass Ba ε / wellMassLeading V ε -
      wellMass Bs ε / wellMassLeading V ε| ≤ B * F * K * (ε : ℝ) ^ (M + 1) := by
    have hid : wellMass Ba ε / wellMassLeading V ε -
        wellMass Bs ε / wellMassLeading V ε =
        (wellMass Ba ε / wellMass Bs ε - 1) *
          (wellMass Bs ε / wellMassLeading V ε) := by
      rw [sub_mul, div_mul_div_cancel₀ hmass.ne', one_mul]
    rw [hid, abs_mul]
    calc
      _ ≤ (B * Real.exp (-c / (ε : ℝ))) * K :=
        mul_le_mul (hcompare ε hεθ) hnormalized (abs_nonneg _) (by positivity)
      _ ≤ (B * (F * (ε : ℝ) ^ (M + 1))) * K :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hB.le) hK
      _ = _ := by ring
  exact (abs_sub_le (wellMass Ba ε / wellMassLeading V ε)
    (wellMass Bs ε / wellMassLeading V ε)
    (∑ n ∈ Finset.range (M + 1), a n * (ε : ℝ) ^ n)).trans
      ((add_le_add hdiff (hsmall ε hεη)).trans_eq (by ring))

end EyringKramer.Time

end
