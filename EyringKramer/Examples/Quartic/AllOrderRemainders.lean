/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.Integrals
import EyringKramer.Examples.Quartic.MinimumChange
import EyringKramer.Examples.Quartic.Moments
import EyringKramer.Lib.Calculus.ScalarTaylor
import EyringKramer.Lib.Gaussian.Moments
import EyringKramer.Lib.Gaussian.Tails
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Finite-order Gaussian remainder estimates for the quartic well

At the saddle, the finite
exponential remainder is dominated on the fixed interval by a polynomial times
`exp (-x²/(4ε))`. At the minimum, Taylor's theorem applies to the inverse Jacobian
on the entire transformed closed interval. Gaussian scaling gives the required
powers of `ε`; odd full-line moments vanish. Replacing either fixed interval by
the whole line in a polynomial moment has exponentially small error. The scalar
Gaussian integrability uses Mathlib's real-power estimate; odd cancellation is a
coordinate projection of `gaussian_polynomial_moments`. The fixed-interval complements use
`quadratic_gaussian_polynomial_tails` in dimension one.
-/

public noncomputable section

open MeasureTheory Set ProbabilityTheory
open scoped NNReal

namespace EyringKramer.Quartic

private theorem gaussian_base_moment (v : ℝ≥0) (hv : v ≠ 0) (k : ℕ) :
    (∫ x : ℝ, x ^ k ∂gaussianReal 0 v) =
      (∫ x : ℝ, x ^ k * Real.exp (-x ^ 2 / (2 * v))) /
        Real.sqrt (2 * Real.pi * v) := by
  rw [integral_gaussianReal_eq_integral_smul hv, ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [gaussianPDFReal, sub_zero, smul_eq_mul]
  ring

private theorem standard_gaussian_odd_power (k : ℕ) (hk : Odd k) :
    (∫ x : ℝ, x ^ k * Real.exp (-x ^ 2 / 2)) = 0 := by
  have hS : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hmap : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) => x 0)
      (gaussianOfPrecision 1 hS) (gaussianReal 0 1) := by
    simpa only [inv_one, Matrix.one_apply_eq, Real.toNNReal_one] using
      measurePreserving_eval_gaussianOfPrecision 1 hS
  let p : MvPolynomial (Fin 1) ℝ := MvPolynomial.X 0 ^ k
  have hz := (gaussian_polynomial_moments 1 hS).2.1 p (by
    intro x
    simp only [p, MvPolynomial.eval_pow, MvPolynomial.eval_X, PiLp.neg_apply, hk.neg_pow])
  have htransfer : (∫ x : ℝ, x ^ k ∂gaussianReal 0 1) =
      ∫ x : EuclideanSpace ℝ (Fin 1), (x 0) ^ k ∂gaussianOfPrecision 1 hS := by
    rw [← hmap.map_eq, integral_map hmap.measurable.aemeasurable (by fun_prop)]
  have hzero : (∫ x : ℝ, x ^ k ∂gaussianReal 0 1) = 0 := by
    rw [htransfer]
    simpa only [gaussMean, gaussianOfPrecision, p, MvPolynomial.eval_pow,
      MvPolynomial.eval_X] using hz
  rw [gaussian_base_moment 1 one_ne_zero] at hzero
  simp only [NNReal.coe_one, mul_one] at hzero
  exact (div_eq_zero_iff).mp hzero |>.resolve_right
    (Real.sqrt_pos.mpr (by positivity)).ne'

private theorem integrable_gaussian_power {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (k : ℕ) : Integrable (fun x : ℝ => x ^ k * Real.exp (-a * x ^ 2 / ε)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (div_pos ha hε)
    (s := (k : ℝ)) (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg k))
  simp only [Real.rpow_natCast] at h
  convert h using 1
  ext x
  congr 2
  ring

private theorem integrable_gaussian_polynomial {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (s : Finset ℕ) (c : ℕ → ℝ) (degree : ℕ → ℕ) :
    Integrable (fun x : ℝ => (∑ k ∈ s, c k * x ^ degree k) *
      Real.exp (-a * x ^ 2 / ε)) := by
  simp_rw [Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum s fun k _ => (integrable_gaussian_power ha hε (degree k)).const_mul _

private theorem integral_gaussian_polynomial {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (s : Finset ℕ) (c : ℕ → ℝ) (degree : ℕ → ℕ) (D : Set ℝ) :
    (∫ x in D, (∑ k ∈ s, c k * x ^ degree k) * Real.exp (-a * x ^ 2 / ε)) =
      ∑ k ∈ s, c k * ∫ x in D, x ^ degree k * Real.exp (-a * x ^ 2 / ε) := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · intro k _
    exact ((integrable_gaussian_power ha hε (degree k)).const_mul (c k)).integrableOn

private theorem integrable_gaussian_abs_power {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (k : ℕ) : Integrable (fun x : ℝ => |x| ^ k * Real.exp (-a * x ^ 2 / ε)) := by
  simpa only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)] using
    (integrable_gaussian_power ha hε k).norm

private theorem gaussian_power_scale {a ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    (∫ x : ℝ, x ^ k * Real.exp (-a * x ^ 2 / ε)) =
      Real.sqrt ε ^ (k + 1) * ∫ x : ℝ, x ^ k * Real.exp (-a * x ^ 2) := by
  have hs := Real.sqrt_pos.mpr hε
  have heq (x : ℝ) :
      x ^ k * Real.exp (-a * x ^ 2 / ε) =
        Real.sqrt ε ^ k *
          (((Real.sqrt ε)⁻¹ * x) ^ k * Real.exp (-a * ((Real.sqrt ε)⁻¹ * x) ^ 2)) := by
    have hex : -a * ((Real.sqrt ε)⁻¹ * x) ^ 2 = -a * x ^ 2 / ε := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hε.le]
      ring
    rw [hex, mul_pow]
    rw [← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hs.ne', one_pow, one_mul]
  simp_rw [heq]
  rw [integral_const_mul,
    Measure.integral_comp_inv_mul_left
      (fun x : ℝ => x ^ k * Real.exp (-a * x ^ 2)) (Real.sqrt ε),
    abs_of_pos hs, smul_eq_mul, pow_succ]
  ring

private theorem gaussian_even_power_scale {a d ε : ℝ} (hd : 0 ≤ d) (hε : 0 < ε)
    (n : ℕ) :
    (∫ x : ℝ, x ^ (2 * n) * Real.exp (-a * x ^ 2 / ε)) / Real.sqrt (d * ε) =
      ε ^ n * ((∫ x : ℝ, x ^ (2 * n) * Real.exp (-a * x ^ 2)) / Real.sqrt d) := by
  rw [gaussian_power_scale hε, Real.sqrt_mul hd,
    pow_succ, pow_mul, Real.sq_sqrt hε.le]
  field_simp

private theorem gaussian_even_abs_bound {a : ℝ} (n : ℕ) :
    ∃ B > 0, ∀ ε : ℝ, 0 < ε →
      (∫ x : ℝ, |x| ^ (2 * n) * Real.exp (-a * x ^ 2 / ε)) /
        Real.sqrt (Real.pi * ε) ≤ B * ε ^ n := by
  let M := (∫ x : ℝ, |x| ^ (2 * n) * Real.exp (-a * x ^ 2)) / Real.sqrt Real.pi
  refine ⟨M + 1, by dsimp [M]; positivity, fun ε hε => ?_⟩
  have hscale :
      (∫ x : ℝ, |x| ^ (2 * n) * Real.exp (-a * x ^ 2 / ε)) /
        Real.sqrt (Real.pi * ε) = ε ^ n * M := by
    simpa only [(even_two_mul n).pow_abs, M] using
      gaussian_even_power_scale (a := a) Real.pi_pos.le hε n
  rw [hscale, mul_comm (ε ^ n) M]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

private theorem scalar_volume_preserving :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin 1) => x 0) volume volume := by
  exact (volume_preserving_piUnique (fun _ : Fin 1 => ℝ)).comp
    (PiLp.volume_preserving_ofLp (Fin 1))

private theorem gaussian_interval_abs_tail {a b q : ℝ} (ha : a < 0) (hb : 0 < b)
    (hq : 0 < q) (k : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ε : Ioc (0 : ℝ) 1,
      (∫ x in (Ioo a b)ᶜ, |x| ^ k * Real.exp (-q * x ^ 2 / ε)) /
        Real.sqrt (Real.pi * ε) ≤ C * Real.exp (-c / ε) := by
  let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ => 2 * q)
  have hS : S.PosDef := Matrix.posDef_diagonal_iff.mpr (fun _ => by positivity)
  let D : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Ioo a b}
  have hD : MeasurableSet D := measurableSet_Ioo.preimage (by fun_prop)
  have hD0 : D ∈ nhds (0 : EuclideanSpace ℝ (Fin 1)) := by
    apply IsOpen.mem_nhds
    · exact isOpen_Ioo.preimage (by fun_prop)
    · exact ⟨ha, hb⟩
  obtain ⟨C, hC, c, hc, htail⟩ :=
    quadratic_gaussian_polynomial_tails S hS D hD hD0 k 0 (by norm_num)
  have hqroot : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  refine ⟨(1 / Real.sqrt q) * C, c, by positivity, hc, fun ε => ?_⟩
  have hε := ε.property.1
  have hs : 0 < Real.sqrt (ε : ℝ) := Real.sqrt_pos.mpr hε
  have hZ : quadraticNormalization S ε =
      Real.sqrt (Real.pi * ε) / Real.sqrt q := by
    simp only [quadraticNormalization, S, Matrix.det_fin_one, Matrix.diagonal_apply_eq,
      Nat.cast_one, ← Real.sqrt_eq_rpow]
    rw [show 2 * Real.pi * (ε : ℝ) = 2 * (Real.pi * ε) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
  have hphase (x : EuclideanSpace ℝ (Fin 1)) : quadraticDensity S ε x =
      Real.exp (-q * (x 0) ^ 2 / ε) := by
    simp only [quadraticDensity, quadraticPhase, S, Fin.sum_univ_one,
      Matrix.diagonal_apply_eq]
    congr 1
    ring
  let F := fun x : EuclideanSpace ℝ (Fin 1) =>
    (1 + ‖x‖ / Real.sqrt (ε : ℝ)) ^ k * quadraticDensity S ε x /
      quadraticNormalization S ε
  have hpoint (x : EuclideanSpace ℝ (Fin 1)) :
      |x 0| ^ k * Real.exp (-q * (x 0) ^ 2 / ε) / Real.sqrt (Real.pi * ε) ≤
        (1 / Real.sqrt q) * F x := by
    have hnorm : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
    have hdiv : ‖x‖ ≤ ‖x‖ / Real.sqrt (ε : ℝ) :=
      (le_div_iff₀ hs).mpr (mul_le_of_le_one_right (norm_nonneg x)
        (Real.sqrt_le_one.mpr ε.property.2))
    have hp : |x 0| ^ k ≤ (1 + ‖x‖ / Real.sqrt (ε : ℝ)) ^ k :=
      pow_le_pow_left₀ (abs_nonneg _) (by linarith only [hnorm, hdiv]) k
    dsimp [F]
    rw [hZ, hphase]
    have heq : (1 / Real.sqrt q) *
        ((1 + ‖x‖ / Real.sqrt (ε : ℝ)) ^ k * Real.exp (-q * (x 0) ^ 2 / ε) /
          (Real.sqrt (Real.pi * ε) / Real.sqrt q)) =
        (1 + ‖x‖ / Real.sqrt (ε : ℝ)) ^ k * Real.exp (-q * (x 0) ^ 2 / ε) /
          Real.sqrt (Real.pi * ε) := by field_simp
    rw [heq]
    gcongr
  have hbound : (∫ x in Dᶜ,
      |x 0| ^ k * Real.exp (-q * (x 0) ^ 2 / ε) / Real.sqrt (Real.pi * ε)) ≤
        ((1 / Real.sqrt q) * C) * Real.exp (-c / ε) := by
    calc
      _ ≤ ∫ x in Dᶜ, (1 / Real.sqrt q) * F x :=
        setIntegral_mono_of_nonneg (fun _ _ => by positivity)
          (fun x _ => hpoint x) (((htail ε).1.1).const_mul _)
      _ = (1 / Real.sqrt q) * ∫ x in Dᶜ, F x := integral_const_mul _ _
      _ ≤ _ := by
        simpa only [mul_assoc] using
          mul_le_mul_of_nonneg_left (htail ε).1.2 (by positivity : 0 ≤ 1 / Real.sqrt q)
  have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toHomeomorph.measurableEmbedding
  have htransfer := scalar_volume_preserving.setIntegral_preimage_emb hemb
    (fun x : ℝ => |x| ^ k * Real.exp (-q * x ^ 2 / ε) / Real.sqrt (Real.pi * ε))
    (Ioo a b)ᶜ
  rw [← integral_div]
  exact htransfer ▸ hbound

private theorem gaussian_interval_tail {a b q : ℝ} (ha : a < 0) (hb : 0 < b)
    (hq : 0 < q) (k : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ε : Ioc (0 : ℝ) 1,
      |((∫ x in Ioo a b, x ^ k * Real.exp (-q * x ^ 2 / ε)) -
          ∫ x : ℝ, x ^ k * Real.exp (-q * x ^ 2 / ε)) /
        Real.sqrt (Real.pi * ε)| ≤ C * Real.exp (-c / ε) := by
  obtain ⟨C, c, hC, hc, htail⟩ := gaussian_interval_abs_tail ha hb hq k
  refine ⟨C, c, hC, hc, fun ε => ?_⟩
  have hε := ε.property.1
  have hi := integrable_gaussian_power hq hε k
  have heq : (∫ x in Ioo a b, x ^ k * Real.exp (-q * x ^ 2 / ε)) -
      (∫ x : ℝ, x ^ k * Real.exp (-q * x ^ 2 / ε)) =
        -(∫ x in (Ioo a b)ᶜ, x ^ k * Real.exp (-q * x ^ 2 / ε)) := by
    rw [setIntegral_compl measurableSet_Ioo hi]
    ring
  rw [heq, abs_div, abs_neg, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  apply le_trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)) (htail ε)
  calc
    _ ≤ ∫ x in (Ioo a b)ᶜ, ‖x ^ k * Real.exp (-q * x ^ 2 / ε)‖ :=
      norm_integral_le_integral_norm _
    _ = ∫ x in (Ioo a b)ᶜ, |x| ^ k * Real.exp (-q * x ^ 2 / ε) := by
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]

private theorem exponential_small_power {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ∃ B > 0, ∀ ε : ℝ, 0 < ε → Real.exp (-c / ε) ≤ B * ε ^ m := by
  refine ⟨(m.factorial : ℝ) / c ^ m, by positivity, fun ε hε => ?_⟩
  have h := TauCeti.exp_neg_le_factorial_div_pow (div_pos hc hε) m
  rw [← neg_div, div_pow] at h
  convert h using 1
  field_simp

private theorem gaussian_interval_power_error {a b q : ℝ} (ha : a < 0) (hb : 0 < b)
    (hq : 0 < q) (k m : ℕ) :
    ∃ C > 0, ∀ ε : Ioc (0 : ℝ) 1,
      |((∫ x in Ioo a b, x ^ k * Real.exp (-q * x ^ 2 / ε)) -
          ∫ x : ℝ, x ^ k * Real.exp (-q * x ^ 2 / ε)) /
        Real.sqrt (Real.pi * ε)| ≤ C * (ε : ℝ) ^ m := by
  obtain ⟨C, c, hC, hc, h⟩ := gaussian_interval_tail ha hb hq k
  obtain ⟨B, hB, hpow⟩ := exponential_small_power hc m
  refine ⟨C * B, mul_pos hC hB, fun ε => ?_⟩
  exact (h ε).trans (by simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (hpow ε ε.property.1) hC.le)

private theorem gaussian_odd_power {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (k : ℕ) (hk : Odd k) :
    (∫ x : ℝ, x ^ k * Real.exp (-a * x ^ 2 / ε)) = 0 := by
  have heq (x : ℝ) : -a * x ^ 2 / ε = -(1 / 2 : ℝ) * x ^ 2 / (ε / (2 * a)) := by
    field_simp
  simp_rw [heq]
  rw [gaussian_power_scale (div_pos hε (by positivity))]
  have hz := standard_gaussian_odd_power k hk
  have hex (x : ℝ) : -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 := by ring
  simp_rw [hex]
  rw [hz, mul_zero]

private theorem gaussian_polynomial_interval_error {a b q : ℝ}
    (ha : a < 0) (hb : 0 < b) (hq : 0 < q)
    (s : Finset ℕ) (c : ℕ → ℝ) (k j : ℕ → ℕ) (m : ℕ) :
    ∃ C > 0, ∀ ε : Ioc (0 : ℝ) 1,
      |(∑ n ∈ s, c n / (ε : ℝ) ^ j n *
          ((∫ x in Ioo a b, x ^ k n * Real.exp (-q * x ^ 2 / ε)) -
            ∫ x : ℝ, x ^ k n * Real.exp (-q * x ^ 2 / ε))) /
        Real.sqrt (Real.pi * ε)| ≤ C * (ε : ℝ) ^ m := by
  classical
  have hex (n : ℕ) := gaussian_interval_power_error ha hb hq (k n) (m + j n)
  choose B hB hbound using hex
  have hsnon : 0 ≤ ∑ n ∈ s, |c n| * B n :=
    Finset.sum_nonneg (fun n _ => mul_nonneg (abs_nonneg _) (hB n).le)
  refine ⟨(∑ n ∈ s, |c n| * B n) + 1,
    add_pos_of_nonneg_of_pos hsnon zero_lt_one, fun ε => ?_⟩
  have hε := ε.property.1
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ n ∈ s, |c n / (ε : ℝ) ^ j n *
        ((∫ x in Ioo a b, x ^ k n * Real.exp (-q * x ^ 2 / ε)) -
          ∫ x : ℝ, x ^ k n * Real.exp (-q * x ^ 2 / ε)) /
            Real.sqrt (Real.pi * ε)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ s, (|c n| * B n) * (ε : ℝ) ^ m := by
      apply Finset.sum_le_sum
      intro n _
      calc
        _ = |c n| / (ε : ℝ) ^ j n *
            |((∫ x in Ioo a b, x ^ k n * Real.exp (-q * x ^ 2 / ε)) -
              ∫ x : ℝ, x ^ k n * Real.exp (-q * x ^ 2 / ε)) /
                Real.sqrt (Real.pi * ε)| := by
          rw [abs_div, abs_mul, abs_div, abs_div, abs_pow, abs_of_pos hε]
          ring
        _ ≤ |c n| / (ε : ℝ) ^ j n * (B n * (ε : ℝ) ^ (m + j n)) :=
          mul_le_mul_of_nonneg_left (hbound n ε) (by positivity)
        _ = _ := by rw [pow_add]; field_simp
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

private theorem saddle_coefficient_integral (n : ℕ) :
    saddleCoefficient n =
      ((∫ x : ℝ, x ^ (4 * n) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) /
        Real.sqrt (2 * Real.pi)) / (4 ^ n * (n.factorial : ℝ)) := by
  simp only [saddleCoefficient, saddleWeightCoefficient,
    ite_eq_left (even_two_mul n), show 2 * n / 2 = n by omega,
    show 2 * (2 * n) = 4 * n by omega, integral_div]
  rw [gaussian_base_moment 1 (by norm_num)]
  norm_num only [NNReal.coe_one, mul_one]
  congr 2
  apply integral_congr_ae
  filter_upwards with x
  congr 2
  ring

private theorem minimum_coefficient_integral (n : ℕ) :
    minimumCoefficient n = jacobianCoefficient (2 * n) *
      ((∫ x : ℝ, x ^ (2 * n) * Real.exp (-x ^ 2)) / Real.sqrt Real.pi) := by
  rw [minimumCoefficient, gaussian_base_moment (1 / 2) (by norm_num)]
  simp only [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 from rfl,
    show 2 * Real.pi * (1 / 2) = Real.pi by ring,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one]

private theorem minimum_endpoints (ℓ : Ioo (0 : ℝ) (1 / 2)) :
    minimumChange (-(ℓ : ℝ)) < 0 ∧ 0 < minimumChange ℓ := by
  have hℓ := ℓ.property.1
  have hℓ' := ℓ.property.2
  constructor
  · unfold minimumChange
    nlinarith only [hℓ, sq_nonneg (ℓ : ℝ)]
  · unfold minimumChange
    have h : 0 < (ℓ : ℝ) * (1 - (ℓ : ℝ) / 2) :=
      mul_pos hℓ (by linarith only [hℓ'])
    nlinarith only [h]

/-- Moving both endpoints of a polynomial Gaussian moment to infinity has an
exponentially small error, including for the asymmetric minimum interval. -/
private theorem minimum_moment_endpoints (ℓ : Ioo (0 : ℝ) (1 / 2)) (k : ℕ) :
    ∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |((∫ u in Ioo (minimumChange (-(ℓ : ℝ))) (minimumChange ℓ),
            u ^ k * Real.exp (-u ^ 2 / ε)) -
            ∫ u : ℝ, u ^ k * Real.exp (-u ^ 2 / ε)) /
          Real.sqrt (Real.pi * ε)| ≤ C * Real.exp (-c / ε) := by
  obtain ⟨ha, hb⟩ := minimum_endpoints ℓ
  obtain ⟨C, c, hC, hc, h⟩ := gaussian_interval_tail ha hb (by norm_num : (0 : ℝ) < 1) k
  refine ⟨C, c, 1, hC, hc, zero_lt_one, fun ε _ => ?_⟩
  simpa only [neg_mul, one_mul] using h ε

private theorem jacobian_smooth (n : ℕ) :
    ContDiffOn ℝ n (fun u : ℝ => (Real.sqrt (1 - 2 * u))⁻¹) (Iio (1 / 2)) := by
  have hpos : ∀ u ∈ Iio (1 / 2 : ℝ), 0 < 1 - 2 * u := by
    intro u hu
    change u < 1 / 2 at hu
    linarith only [hu]
  apply ContDiffOn.inv
  · apply ContDiffOn.sqrt
    · fun_prop
    · intro u hu
      exact (hpos u hu).ne'
  · intro u hu
    exact (Real.sqrt_pos.mpr (hpos u hu)).ne'

private theorem jacobian_taylor_bound (ℓ : Ioo (0 : ℝ) (1 / 2)) (N : ℕ) :
    ∃ C > 0, ∀ u ∈ Ioo (minimumChange (-(ℓ : ℝ))) (minimumChange ℓ),
      |(Real.sqrt (1 - 2 * u))⁻¹ -
        ∑ k ∈ Finset.range (2 * N + 2), jacobianCoefficient k * u ^ k| ≤
          C * |u| ^ (2 * N + 2) := by
  let a := minimumChange (-(ℓ : ℝ))
  let b := minimumChange ℓ
  have hbranch : b < 1 / 2 :=
    ((minimum_change_of_variables ℓ).1 ℓ ⟨by linarith [ℓ.property.1], le_rfl⟩).2.1
  have hzero : (0 : ℝ) ∈ Iio (1 / 2 : ℝ) := by norm_num
  obtain ⟨C, hC, h⟩ := finite_scalar_taylor_and_exp_remainder.1
    (fun u : ℝ => (Real.sqrt (1 - 2 * u))⁻¹) (2 * N + 1)
    (Iio (1 / 2)) isOpen_Iio (jacobian_smooth (2 * N + 1 + 1)) 0
    (Icc a b) hzero isCompact_Icc
    (by intro u hu; exact hu.2.trans_lt hbranch)
  have hder (k : ℕ) :
      iteratedDeriv k (fun u : ℝ => (Real.sqrt (1 - 2 * u))⁻¹) 0 /
        (k.factorial : ℝ) = jacobianCoefficient k := by
    rw [jacobianCoefficient, iteratedDerivWithin_eq_iteratedDeriv
      isOpen_Iio.uniqueDiffOn ((jacobian_smooth k).contDiffAt (isOpen_Iio.mem_nhds hzero))
      hzero]
  have hpoly (u : ℝ) :
      taylorValue (fun u : ℝ => (Real.sqrt (1 - 2 * u))⁻¹) 0 (2 * N + 1) u =
        ∑ k ∈ Finset.range (2 * N + 2), jacobianCoefficient k * u ^ k := by
    unfold taylorValue
    apply Finset.sum_congr rfl
    intro k _
    rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [mul_comm (u ^ k), mul_div_right_comm, hder]
  refine ⟨C, hC, fun u hu => ?_⟩
  have h' := (h u (Ioo_subset_Icc_self hu)).1
  simpa only [sub_zero, hpoly] using h'

private theorem minimum_local_taylor_error (ℓ : Ioo (0 : ℝ) (1 / 2)) (N : ℕ) :
    ∃ C > 0, ∀ ε : Ioc (0 : ℝ) 1,
      |(minimumIntegral ℓ ε -
          ∑ k ∈ Finset.range (2 * N + 2), jacobianCoefficient k *
            ∫ u in Ioo (minimumChange (-(ℓ : ℝ))) (minimumChange ℓ),
              u ^ k * Real.exp (-u ^ 2 / ε)) / Real.sqrt (Real.pi * ε)| ≤
        C * (ε : ℝ) ^ (N + 1) := by
  classical
  obtain ⟨A, hA, htaylor⟩ := jacobian_taylor_bound ℓ N
  obtain ⟨B, hB, hmoment⟩ := gaussian_even_abs_bound (a := 1) (N + 1)
  refine ⟨A * B, mul_pos hA hB, fun ε => ?_⟩
  let D := Ioo (minimumChange (-(ℓ : ℝ))) (minimumChange ℓ)
  let p := fun u : ℝ =>
    ∑ k ∈ Finset.range (2 * N + 2), jacobianCoefficient k * u ^ k
  let g := fun u : ℝ => Real.exp (-u ^ 2 / ε)
  have hε := ε.property.1
  have hpoly : IntegrableOn (fun u => p u * g u) D := by
    simpa only [p, g, id_eq, neg_mul, one_mul] using
      (integrable_gaussian_polynomial (a := 1) (by norm_num) hε
        (Finset.range (2 * N + 2)) jacobianCoefficient id).integrableOn (s := D)
  have hgi : Integrable (fun u : ℝ => A * (|u| ^ (2 * (N + 1)) * g u)) := by
    have h := (integrable_gaussian_abs_power (by norm_num : (0 : ℝ) < 1) hε
      (2 * (N + 1))).const_mul A
    simpa only [neg_mul, one_mul] using h
  have hpoint (u : ℝ) (hu : u ∈ D) :
      ‖((Real.sqrt (1 - 2 * u))⁻¹ - p u) * g u‖ ≤
        A * (|u| ^ (2 * (N + 1)) * g u) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h := mul_le_mul_of_nonneg_right (htaylor u hu) (Real.exp_pos (-u ^ 2 / ε)).le
    convert h using 1
    ring
  have hres : IntegrableOn
      (fun u => ((Real.sqrt (1 - 2 * u))⁻¹ - p u) * g u) D := by
    apply hgi.integrableOn.mono'
    · dsimp [p, g]
      fun_prop
    · exact (ae_restrict_mem measurableSet_Ioo).mono (fun u hu => hpoint u hu)
  have hf : IntegrableOn (fun u => g u * (Real.sqrt (1 - 2 * u))⁻¹) D := by
    convert hres.add hpoly using 1
    ext u
    simp only [Pi.add_apply]
    ring
  have hpolyint : (∫ u in D, p u * g u) =
      ∑ k ∈ Finset.range (2 * N + 2), jacobianCoefficient k *
        ∫ u in D, u ^ k * g u := by
    simpa only [p, g, id_eq, neg_mul, one_mul] using
      integral_gaussian_polynomial (a := 1) (by norm_num) hε
        (Finset.range (2 * N + 2)) jacobianCoefficient id D
  have heq : minimumIntegral ℓ ε -
      ∑ k ∈ Finset.range (2 * N + 2), jacobianCoefficient k *
        ∫ u in D, u ^ k * g u =
      ∫ u in D, ((Real.sqrt (1 - 2 * u))⁻¹ - p u) * g u := by
    rw [(minimum_change_of_variables ℓ).2.2 ε, ← hpolyint, ← integral_sub hf hpoly]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro u _
    dsimp [g]
    ring
  rw [heq, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  calc
    _ ≤ (∫ u in D, A * (|u| ^ (2 * (N + 1)) * g u)) /
        Real.sqrt (Real.pi * ε) := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact norm_integral_le_of_norm_le hgi.integrableOn
        ((ae_restrict_mem measurableSet_Ioo).mono (fun u hu => hpoint u hu))
    _ ≤ (∫ u : ℝ, A * (|u| ^ (2 * (N + 1)) * g u)) /
        Real.sqrt (Real.pi * ε) := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact setIntegral_le_integral hgi (ae_of_all _ (fun u => by dsimp [g]; positivity))
    _ ≤ _ := by
      rw [integral_const_mul, mul_div_assoc]
      have hm := mul_le_mul_of_nonneg_left (hmoment ε hε) hA.le
      simpa only [neg_mul, one_mul, mul_assoc] using hm

private theorem minimum_full_moments (ε : Ioc (0 : ℝ) 1) (N : ℕ) :
    (∑ k ∈ Finset.range (2 * N + 2), jacobianCoefficient k *
        ∫ u : ℝ, u ^ k * Real.exp (-u ^ 2 / ε)) / Real.sqrt (Real.pi * ε) =
      ∑ n ∈ Finset.range (N + 1), minimumCoefficient n * (ε : ℝ) ^ n := by
  have heven (n : ℕ) :
      (jacobianCoefficient (2 * n) *
          ∫ u : ℝ, u ^ (2 * n) * Real.exp (-u ^ 2 / ε)) /
        Real.sqrt (Real.pi * ε) = minimumCoefficient n * (ε : ℝ) ^ n := by
    rw [mul_div_assoc, minimum_coefficient_integral]
    have hm := gaussian_even_power_scale (a := 1) Real.pi_pos.le ε.property.1 n
    simp only [neg_mul, one_mul] at hm
    rw [hm]
    ring
  have hodd (n : ℕ) :
      (jacobianCoefficient (2 * n + 1) *
          ∫ u : ℝ, u ^ (2 * n + 1) * Real.exp (-u ^ 2 / ε)) /
        Real.sqrt (Real.pi * ε) = 0 := by
    have hz := gaussian_odd_power (by norm_num : (0 : ℝ) < 1) ε.property.1 (2 * n + 1)
      (odd_two_mul_add_one n)
    simp only [neg_mul, one_mul] at hz
    rw [hz, mul_zero, zero_div]
  have hsum (M : ℕ) :
      (∑ k ∈ Finset.range (2 * M), (jacobianCoefficient k *
        ∫ u : ℝ, u ^ k * Real.exp (-u ^ 2 / ε)) / Real.sqrt (Real.pi * ε)) =
        ∑ n ∈ Finset.range M, minimumCoefficient n * (ε : ℝ) ^ n := by
    induction M with
    | zero => simp only [mul_zero, Finset.range_zero, Finset.sum_empty]
    | succ M ih =>
      rw [show 2 * (M + 1) = (2 * M + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, hodd, add_zero,
        heven, Finset.sum_range_succ]
  rw [Finset.sum_div]
  exact hsum (N + 1)

private theorem minimum_remainder (ℓ : Ioo (0 : ℝ) (1 / 2)) (N : ℕ) :
    ∃ C > 0, ∀ ε : Ioc (0 : ℝ) 1,
      |minimumIntegral ℓ ε / Real.sqrt (Real.pi * ε) -
          ∑ n ∈ Finset.range (N + 1), minimumCoefficient n * (ε : ℝ) ^ n| ≤
        C * (ε : ℝ) ^ (N + 1) := by
  obtain ⟨A, hA, hlocal⟩ := minimum_local_taylor_error ℓ N
  obtain ⟨ha, hb⟩ := minimum_endpoints ℓ
  obtain ⟨B, hB, htail⟩ := gaussian_polynomial_interval_error ha hb
    (by norm_num : (0 : ℝ) < 1) (Finset.range (2 * N + 2))
    jacobianCoefficient id (fun _ => 0) (N + 1)
  refine ⟨A + B, add_pos hA hB, fun ε => ?_⟩
  let D := Ioo (minimumChange (-(ℓ : ℝ))) (minimumChange ℓ)
  let P := ∑ k ∈ Finset.range (2 * N + 2), jacobianCoefficient k *
    ∫ u in D, u ^ k * Real.exp (-u ^ 2 / ε)
  let Q := ∑ k ∈ Finset.range (2 * N + 2), jacobianCoefficient k *
    ∫ u : ℝ, u ^ k * Real.exp (-u ^ 2 / ε)
  have hl : |(minimumIntegral ℓ ε - P) / Real.sqrt (Real.pi * ε)| ≤
      A * (ε : ℝ) ^ (N + 1) := hlocal ε
  have ht : |(P - Q) / Real.sqrt (Real.pi * ε)| ≤ B * (ε : ℝ) ^ (N + 1) := by
    have h := htail ε
    simp only [pow_zero, div_one, id_eq, neg_mul, one_mul] at h
    dsimp [P, Q]
    rw [← Finset.sum_sub_distrib]
    simpa only [mul_sub] using h
  rw [← minimum_full_moments ε N]
  change |minimumIntegral ℓ ε / Real.sqrt (Real.pi * ε) -
      Q / Real.sqrt (Real.pi * ε)| ≤ _
  calc
    _ = |(minimumIntegral ℓ ε - P) / Real.sqrt (Real.pi * ε) +
        (P - Q) / Real.sqrt (Real.pi * ε)| := by congr 1; ring
    _ ≤ |(minimumIntegral ℓ ε - P) / Real.sqrt (Real.pi * ε)| +
        |(P - Q) / Real.sqrt (Real.pi * ε)| := abs_add_le _ _
    _ ≤ A * (ε : ℝ) ^ (N + 1) + B * (ε : ℝ) ^ (N + 1) := add_le_add hl ht
    _ = _ := by ring

private theorem exponential_taylor_bound (t : ℝ) (N : ℕ) :
    |Real.exp t - ∑ n ∈ Finset.range (N + 1), t ^ n / (n.factorial : ℝ)| ≤
      |t| ^ (N + 1) * Real.exp |t| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (t : ℂ) (N + 1)
  simpa only [← Complex.ofReal_exp, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_div, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs] using h

private theorem saddle_exponential_polynomial (x ε : ℝ) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (x ^ 4 / (4 * ε)) ^ n / (n.factorial : ℝ)) =
      ∑ n ∈ Finset.range (N + 1), (1 / (4 ^ n * (n.factorial : ℝ))) /
        ε ^ n * x ^ (4 * n) := by
  apply Finset.sum_congr rfl
  intro n _
  rw [div_pow, ← pow_mul, mul_pow]
  ring

private theorem saddle_pointwise_error (ℓ : Ioo (0 : ℝ) (1 / 2))
    (ε : Ioc (0 : ℝ) 1) (N : ℕ) (x : ℝ) (hx : x ∈ Ioo (-(ℓ : ℝ)) ℓ) :
    |Real.exp ((well x - 1 / 4) / ε) -
        (∑ n ∈ Finset.range (N + 1), (1 / (4 ^ n * (n.factorial : ℝ))) /
          (ε : ℝ) ^ n * x ^ (4 * n)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2 / ε)| ≤
      ((ε : ℝ) ^ (N + 1))⁻¹ *
        (|x| ^ (4 * (N + 1)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2 / ε)) := by
  have hε := ε.property.1
  let t := x ^ 4 / (4 * (ε : ℝ))
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hphase : (well x - 1 / 4) / (ε : ℝ) = -(1 / 2 : ℝ) * x ^ 2 / ε + t := by
    dsimp [well, t]
    ring
  have habs : |x| ≤ 1 := abs_le.mpr
    ⟨by linarith only [hx.1, ℓ.property.2], by linarith only [hx.2, ℓ.property.2]⟩
  have hs2 : x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one x).mpr habs
  have hs4 : x ^ 4 ≤ x ^ 2 := by
    nlinarith only [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hs2)]
  have he : -(1 / 2 : ℝ) * x ^ 2 / (ε : ℝ) + t ≤
      -(1 / 4 : ℝ) * x ^ 2 / ε := by
    dsimp [t]
    rw [show -(1 / 2 : ℝ) * x ^ 2 / (ε : ℝ) + x ^ 4 / (4 * ε) =
      (-(1 / 2 : ℝ) * x ^ 2 + x ^ 4 / 4) / ε by ring,
      div_le_div_iff_of_pos_right hε]
    nlinarith only [hs4]
  have hp : t ^ (N + 1) ≤ |x| ^ (4 * (N + 1)) / (ε : ℝ) ^ (N + 1) := by
    rw [pow_mul, ← div_pow]
    apply pow_le_pow_left₀ ht
    dsimp [t]
    rw [show |x| ^ 4 = x ^ 4 by exact (by decide : Even 4).pow_abs x]
    apply (div_le_div_iff₀ (by positivity) hε).mpr
    nlinarith only [mul_nonneg (by positivity : 0 ≤ x ^ 4) hε.le]
  rw [hphase, Real.exp_add, ← saddle_exponential_polynomial x ε N,
    show Real.exp (-(1 / 2 : ℝ) * x ^ 2 / (ε : ℝ)) * Real.exp t -
      (∑ n ∈ Finset.range (N + 1), t ^ n / (n.factorial : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * x ^ 2 / ε) =
      (Real.exp t - ∑ n ∈ Finset.range (N + 1), t ^ n / (n.factorial : ℝ)) *
        Real.exp (-(1 / 2 : ℝ) * x ^ 2 / ε) by ring,
    abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (t ^ (N + 1) * Real.exp t) * Real.exp (-(1 / 2 : ℝ) * x ^ 2 / ε) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      simpa only [abs_of_nonneg ht] using exponential_taylor_bound t N
    _ = t ^ (N + 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2 / ε + t) := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ (|x| ^ (4 * (N + 1)) / (ε : ℝ) ^ (N + 1)) *
        Real.exp (-(1 / 4 : ℝ) * x ^ 2 / ε) :=
      mul_le_mul hp (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

private theorem saddle_local_taylor_error (ℓ : Ioo (0 : ℝ) (1 / 2)) (N : ℕ) :
    ∃ C > 0, ∀ ε : Ioc (0 : ℝ) 1,
      |(saddleIntegral ℓ ε -
          ∑ n ∈ Finset.range (N + 1), (1 / (4 ^ n * (n.factorial : ℝ))) /
            (ε : ℝ) ^ n * ∫ x in Ioo (-(ℓ : ℝ)) ℓ,
              x ^ (4 * n) * Real.exp (-(1 / 2 : ℝ) * x ^ 2 / ε)) /
        Real.sqrt (Real.pi * ε)| ≤ C * (ε : ℝ) ^ (N + 1) := by
  classical
  obtain ⟨B, hB, hmoment⟩ :=
    gaussian_even_abs_bound (a := 1 / 4) (2 * (N + 1))
  refine ⟨B, hB, fun ε => ?_⟩
  let D := Ioo (-(ℓ : ℝ)) (ℓ : ℝ)
  let c := fun n : ℕ => (1 / (4 ^ n * (n.factorial : ℝ))) / (ε : ℝ) ^ n
  let p := fun x : ℝ => ∑ n ∈ Finset.range (N + 1), c n * x ^ (4 * n)
  let g := fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x ^ 2 / ε)
  let f := fun x : ℝ => Real.exp ((well x - 1 / 4) / ε)
  let G := fun x : ℝ => ((ε : ℝ) ^ (N + 1))⁻¹ *
    (|x| ^ (4 * (N + 1)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2 / ε))
  have hε := ε.property.1
  have hpoly : IntegrableOn (fun x => p x * g x) D := by
    simpa only [p, g] using
      (integrable_gaussian_polynomial (a := 1 / 2) (by norm_num) hε
        (Finset.range (N + 1)) c (fun n => 4 * n)).integrableOn (s := D)
  have hGi : Integrable G :=
    (integrable_gaussian_abs_power (by norm_num : (0 : ℝ) < 1 / 4) hε
      (4 * (N + 1))).const_mul _
  have hpoint (x : ℝ) (hx : x ∈ D) : ‖f x - p x * g x‖ ≤ G x :=
    saddle_pointwise_error ℓ ε N x hx
  have hres : IntegrableOn (fun x => f x - p x * g x) D := by
    apply hGi.integrableOn.mono'
    · dsimp [f, p, g, well]
      fun_prop
    · exact (ae_restrict_mem measurableSet_Ioo).mono (fun x hx => hpoint x hx)
  have hf : IntegrableOn f D := by
    convert hres.add hpoly using 1
    ext x
    simp only [Pi.add_apply]
    ring
  have hpolyint : (∫ x in D, p x * g x) =
      ∑ n ∈ Finset.range (N + 1), c n * ∫ x in D, x ^ (4 * n) * g x := by
    simpa only [p, g] using
      integral_gaussian_polynomial (a := 1 / 2) (by norm_num) hε
        (Finset.range (N + 1)) c (fun n => 4 * n) D
  have heq : saddleIntegral ℓ ε -
      ∑ n ∈ Finset.range (N + 1), c n * ∫ x in D, x ^ (4 * n) * g x =
        ∫ x in D, f x - p x * g x := by
    rw [← hpolyint, integral_sub hf hpoly]
    rfl
  rw [heq, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
  calc
    _ ≤ (∫ x in D, G x) / Real.sqrt (Real.pi * ε) := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact norm_integral_le_of_norm_le hGi.integrableOn
        ((ae_restrict_mem measurableSet_Ioo).mono (fun x hx => hpoint x hx))
    _ ≤ (∫ x : ℝ, G x) / Real.sqrt (Real.pi * ε) := by
      apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
      exact setIntegral_le_integral hGi (ae_of_all _ (fun x => by dsimp [G]; positivity))
    _ ≤ ((ε : ℝ) ^ (N + 1))⁻¹ * (B * (ε : ℝ) ^ (2 * (N + 1))) := by
      dsimp [G]
      rw [integral_const_mul, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hm := hmoment ε hε
      rw [show 2 * (2 * (N + 1)) = 4 * (N + 1) by omega] at hm
      exact hm
    _ = _ := by
      rw [show 2 * (N + 1) = (N + 1) + (N + 1) by omega, pow_add]
      field_simp
      ring

private theorem saddle_full_moments (ε : Ioc (0 : ℝ) 1) (N : ℕ) :
    (∑ n ∈ Finset.range (N + 1), (1 / (4 ^ n * (n.factorial : ℝ))) /
        (ε : ℝ) ^ n * ∫ x : ℝ, x ^ (4 * n) *
          Real.exp (-(1 / 2 : ℝ) * x ^ 2 / ε)) /
        Real.sqrt (2 * Real.pi * ε) =
      ∑ n ∈ Finset.range (N + 1), saddleCoefficient n * (ε : ℝ) ^ n := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_div_assoc]
  have hm := gaussian_even_power_scale (a := 1 / 2)
    (d := 2 * Real.pi) (by positivity) ε.property.1 (2 * n)
  rw [show 2 * (2 * n) = 4 * n by omega] at hm
  rw [hm, saddle_coefficient_integral,
    show 2 * n = n + n by omega, pow_add]
  field_simp

private theorem saddle_remainder (ℓ : Ioo (0 : ℝ) (1 / 2)) (N : ℕ) :
    ∃ C > 0, ∀ ε : Ioc (0 : ℝ) 1,
      |saddleIntegral ℓ ε / Real.sqrt (2 * Real.pi * ε) -
          ∑ n ∈ Finset.range (N + 1), saddleCoefficient n * (ε : ℝ) ^ n| ≤
        C * (ε : ℝ) ^ (N + 1) := by
  obtain ⟨A, hA, hlocal⟩ := saddle_local_taylor_error ℓ N
  obtain ⟨B, hB, htail⟩ := gaussian_polynomial_interval_error
    (neg_neg_of_pos ℓ.property.1) ℓ.property.1 (by norm_num : (0 : ℝ) < 1 / 2)
    (Finset.range (N + 1)) (fun n => 1 / (4 ^ n * (n.factorial : ℝ)))
    (fun n => 4 * n) id (N + 1)
  refine ⟨A + B, add_pos hA hB, fun ε => ?_⟩
  let D := Ioo (-(ℓ : ℝ)) (ℓ : ℝ)
  let c := fun n : ℕ => (1 / (4 ^ n * (n.factorial : ℝ))) / (ε : ℝ) ^ n
  let P := ∑ n ∈ Finset.range (N + 1), c n *
    ∫ x in D, x ^ (4 * n) * Real.exp (-(1 / 2 : ℝ) * x ^ 2 / ε)
  let Q := ∑ n ∈ Finset.range (N + 1), c n *
    ∫ x : ℝ, x ^ (4 * n) * Real.exp (-(1 / 2 : ℝ) * x ^ 2 / ε)
  have hl : |(saddleIntegral ℓ ε - P) / Real.sqrt (Real.pi * ε)| ≤
      A * (ε : ℝ) ^ (N + 1) := hlocal ε
  have ht : |(P - Q) / Real.sqrt (Real.pi * ε)| ≤ B * (ε : ℝ) ^ (N + 1) := by
    have h := htail ε
    dsimp [P, Q, c, D]
    rw [← Finset.sum_sub_distrib]
    simpa only [id_eq, mul_sub] using h
  have hraw : |(saddleIntegral ℓ ε - Q) / Real.sqrt (Real.pi * ε)| ≤
      (A + B) * (ε : ℝ) ^ (N + 1) := calc
    _ = |(saddleIntegral ℓ ε - P) / Real.sqrt (Real.pi * ε) +
        (P - Q) / Real.sqrt (Real.pi * ε)| := by congr 1; ring
    _ ≤ |(saddleIntegral ℓ ε - P) / Real.sqrt (Real.pi * ε)| +
        |(P - Q) / Real.sqrt (Real.pi * ε)| := abs_add_le _ _
    _ ≤ A * (ε : ℝ) ^ (N + 1) + B * (ε : ℝ) ^ (N + 1) := add_le_add hl ht
    _ = _ := by ring
  have hε := ε.property.1
  have hd₁ : 0 < Real.sqrt (Real.pi * ε) := Real.sqrt_pos.mpr (by positivity)
  have hd₂ : 0 < Real.sqrt (2 * Real.pi * ε) := Real.sqrt_pos.mpr (by positivity)
  have hd : Real.sqrt (Real.pi * ε) ≤ Real.sqrt (2 * Real.pi * ε) := by
    apply Real.sqrt_le_sqrt
    nlinarith only [mul_pos Real.pi_pos hε]
  rw [← saddle_full_moments ε N]
  change |saddleIntegral ℓ ε / Real.sqrt (2 * Real.pi * ε) -
      Q / Real.sqrt (2 * Real.pi * ε)| ≤ _
  calc
    _ = |(saddleIntegral ℓ ε - Q) / Real.sqrt (2 * Real.pi * ε)| := by congr 1; ring
    _ ≤ |(saddleIntegral ℓ ε - Q) / Real.sqrt (Real.pi * ε)| := by
      rw [abs_div, abs_div, abs_of_pos hd₁, abs_of_pos hd₂]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hd₁ hd
    _ ≤ _ := hraw

/-- Every fixed-order normalized integral expansion has an `O(ε^(N + 1))`
remainder after order `N` at small noise. The transformed minimum endpoints affect each
normalized moment by an exponentially small error. -/
theorem all_order_integral_remainders (ℓ : Ioo (0 : ℝ) (1 / 2)) :
    (∀ N : ℕ, ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |saddleIntegral ℓ ε / Real.sqrt (2 * Real.pi * ε) -
          ∑ n ∈ Finset.range (N + 1), saddleCoefficient n * (ε : ℝ) ^ n| ≤
            C * (ε : ℝ) ^ (N + 1) ∧
        |minimumIntegral ℓ ε / Real.sqrt (Real.pi * ε) -
          ∑ n ∈ Finset.range (N + 1), minimumCoefficient n * (ε : ℝ) ^ n| ≤
            C * (ε : ℝ) ^ (N + 1)) ∧
      ∀ k : ℕ, ∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |((∫ u in Ioo (minimumChange (-(ℓ : ℝ))) (minimumChange ℓ),
              u ^ k * Real.exp (-u ^ 2 / ε)) -
              ∫ u : ℝ, u ^ k * Real.exp (-u ^ 2 / ε)) /
            Real.sqrt (Real.pi * ε)| ≤ C * Real.exp (-c / ε) := by
  constructor
  · intro N
    obtain ⟨A, hA, hsaddle⟩ := saddle_remainder ℓ N
    obtain ⟨B, hB, hminimum⟩ := minimum_remainder ℓ N
    refine ⟨A + B, 1, add_pos hA hB, zero_lt_one, fun ε _ => ?_⟩
    have hε := ε.property.1
    constructor
    · exact (hsaddle ε).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hB.le) (by positivity))
    · exact (hminimum ε).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hA.le) (by positivity))
  · exact minimum_moment_endpoints ℓ

end EyringKramer.Quartic

end
