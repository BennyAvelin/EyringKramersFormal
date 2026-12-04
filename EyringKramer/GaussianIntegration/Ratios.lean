/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.GaussianIntegration.Defs

import EyringKramer.GaussianIntegration.ExpBounds
import EyringKramer.GaussianIntegration.Moments
import EyringKramer.GaussianIntegration.OddCancellation
import EyringKramer.GaussianIntegration.Pointwise
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Normalized Gaussian remainders

Bound the normalized Gaussian mean of a signed perturbation and its symmetric remainder.
The quartic refinement uses the same symmetric estimate with a higher Gaussian moment.
-/

public section

open MeasureTheory

namespace EyringKramer

/-- The normalized Gaussian mean of either signed exponential perturbation differs from
one by order `ε` on a sufficiently small Gaussian domain. -/
theorem gaussian_mean_ratio
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : QuadraticForm ℝ E) (hF : F.PosDef) (P : E [×3]→L[ℝ] ℝ) (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : Set E, IsGaussianDomain D → D ⊆ Metric.ball 0 δ →
      ∃ K : ℝ, ∀ R : E → ℝ, AEStronglyMeasurable R (μ.restrict D) →
        (∀ x ∈ D, |R x - P (fun _ ↦ x)| ≤ C * ‖x‖ ^ 4) →
        (∀ x ∈ D, |R x| ≤ F x / 4) → ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          |(∫ x in D, Real.exp (-F x / ε) * Real.exp (σ * R x / ε) ∂μ) /
            (∫ x in D, Real.exp (-F x / ε) ∂μ) - 1| ≤ K * ε := by
  obtain ⟨δ, hδ, hpointwise⟩ := exp_cubic_remainder_pointwise P C
  refine ⟨δ F, hδ F hF, fun D hD hball ↦ ?_⟩
  obtain ⟨A, hA⟩ := hpointwise D hD
  obtain ⟨⟨c₀, hc₀, hlower⟩, hmoments⟩ := gaussian_domain_moments μ F hF D hD
  obtain ⟨M₄, hM₄⟩ := hmoments (4 : ℕ) (by norm_num)
  obtain ⟨M₆, hM₆⟩ := hmoments (6 : ℕ) (by norm_num)
  refine ⟨|A| * (M₄ + M₆), fun R hR happrox hsmall σ hσ ε hε hεone ↦ ?_⟩
  let w (x : E) : ℝ := Real.exp (-F x / ε)
  let v (x : E) : ℝ := Real.exp (-(3 * F x) / (4 * ε))
  let g (k : ℕ) (x : E) : ℝ := ‖x‖ ^ k * v x
  let p (x : E) : ℝ := σ / ε * (P (fun _ ↦ x) * w x)
  let n (x : E) : ℝ := w x * Real.exp (σ * R x / ε)
  let f (x : E) : ℝ := w x * (Real.exp (σ * R x / ε) - 1 - σ * P (fun _ ↦ x) / ε)
  let mass : ℝ := ∫ x in D, w x ∂μ
  have hmass : 0 < mass :=
    (mul_pos hc₀ (Real.rpow_pos_of_pos hε _)).trans_le (hlower ε hε hεone)
  have hF_cont : Continuous F := by
    have hdiag := (QuadraticMap.associated F).toContinuousBilinearMap.continuous.clm_apply
      (continuous_id : Continuous (id : E → E))
    simpa only [id_eq, LinearMap.toContinuousBilinearMap_apply,
      QuadraticMap.associated_eq_self_apply] using hdiag
  have hw_cont : Continuous w := (hF_cont.neg.div_const ε).rexp
  have hv_cont : Continuous v := by
    dsimp only [v]
    fun_prop
  have hP_cont : Continuous (fun x : E ↦ P (fun _ ↦ x)) :=
    P.cont.comp (continuous_pi fun _ ↦ continuous_id)
  have hcompact := hD.isBounded.isCompact_closure
  have hint {u : E → ℝ} (hu : Continuous u) : IntegrableOn u D μ :=
    (hu.continuousOn.integrableOn_compact hcompact).mono_set subset_closure
  have hw : IntegrableOn w D μ := hint hw_cont
  have hp : IntegrableOn p D μ := hint ((hP_cont.mul hw_cont).const_mul _)
  have hg (k : ℕ) : IntegrableOn (g k) D μ :=
    hint ((continuous_norm.pow k).mul hv_cont)
  have hpzero : ∫ x in D, p x ∂μ = 0 := by
    simp only [p, integral_const_mul, w,
      (integral_cubic_mul_gaussian_eq_zero μ F hF P D hD ε hε hεone).1, mul_zero]
  have hshift (x : E) : w x * Real.exp (F x / (4 * ε)) = v x := by
    dsimp only [w, v]
    rw [← Real.exp_add]
    congr 1
    field_simp [hε.ne']
    ring
  have hbound : ∀ᵐ x ∂μ.restrict D, ‖f x‖ ≤ |A| / ε * g 4 x + |A| / ε ^ 2 * g 6 x := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hwpos : 0 < w x := Real.exp_pos _
    have hwle : w x ≤ v x := by
      rw [← hshift x]
      exact le_mul_of_one_le_right hwpos.le
        (Real.one_le_exp (div_nonneg (hF.nonneg x) (by positivity)))
    have hAabs : A ≤ |A| := le_abs_self A
    calc
      ‖f x‖ = w x * |Real.exp (σ * R x / ε) - 1 - σ * P (fun _ ↦ x) / ε| := by
        dsimp only [f]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hwpos]
      _ ≤ w x * (|A| * ‖x‖ ^ 4 / ε +
          |A| * ‖x‖ ^ 6 / ε ^ 2 * Real.exp (F x / (4 * ε))) := by
        apply mul_le_mul_of_nonneg_left _ hwpos.le
        exact (hA F hF hball R happrox hsmall x hx σ hσ ε hε hεone).trans (by gcongr)
      _ = |A| / ε * ‖x‖ ^ 4 * w x + |A| / ε ^ 2 * ‖x‖ ^ 6 * v x := by
        rw [← hshift x]
        ring
      _ ≤ _ := by
        simp only [g, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left hwle (by positivity)) le_rfl
  have hmajorant : IntegrableOn (fun x ↦ |A| / ε * g 4 x + |A| / ε ^ 2 * g 6 x) D μ :=
    ((hg 4).const_mul _).add ((hg 6).const_mul _)
  have ht := (aemeasurable_const.mul hR.aemeasurable : AEMeasurable (fun x ↦ σ * R x)
    (μ.restrict D)).div_const ε
  have hf_meas : AEStronglyMeasurable f (μ.restrict D) :=
    hw_cont.aestronglyMeasurable.mul
      ((ht.exp.sub aemeasurable_const).sub
        ((hP_cont.const_mul σ).div_const ε).aemeasurable).aestronglyMeasurable
  have hf := hmajorant.mono' hf_meas hbound
  have hsplit : n = f + (w + p) := by
    funext x
    simp only [n, f, w, p, Pi.add_apply]
    ring
  have herror : |∫ x in D, f x ∂μ| ≤
      |A| / ε * (∫ x in D, g 4 x ∂μ) + |A| / ε ^ 2 * (∫ x in D, g 6 x ∂μ) := by
    simpa only [Real.norm_eq_abs, integral_add ((hg 4).const_mul _) ((hg 6).const_mul _),
      integral_const_mul] using norm_integral_le_of_norm_le hmajorant hbound
  have hfour : (∫ x in D, g 4 x ∂μ) / mass ≤ M₄ * ε ^ 2 := by
    simpa only [mass, w, g, v, Real.rpow_natCast,
      show ((4 : ℕ) : ℝ) / 2 = (2 : ℕ) by norm_num] using hM₄ ε hε hεone
  have hsix : (∫ x in D, g 6 x ∂μ) / mass ≤ M₆ * ε ^ 3 := by
    simpa only [mass, w, g, v, Real.rpow_natCast,
      show ((6 : ℕ) : ℝ) / 2 = (3 : ℕ) by norm_num] using hM₆ ε hε hεone
  change |(∫ x in D, n x ∂μ) / mass - 1| ≤ _
  rw [hsplit, integral_add' hf (hw.add hp), integral_add' hw hp, hpzero, add_zero]
  change |((∫ x in D, f x ∂μ) + mass) / mass - 1| ≤ _
  rw [add_div, div_self hmass.ne', add_sub_cancel_right, abs_div, abs_of_pos hmass]
  calc
    _ ≤ (|A| / ε * (∫ x in D, g 4 x ∂μ) + |A| / ε ^ 2 * (∫ x in D, g 6 x ∂μ)) / mass :=
      div_le_div_of_nonneg_right herror hmass.le
    _ = |A| / ε * ((∫ x in D, g 4 x ∂μ) / mass) +
        |A| / ε ^ 2 * ((∫ x in D, g 6 x ∂μ) / mass) := by
      rw [add_div, mul_div_assoc, mul_div_assoc]
    _ ≤ |A| / ε * (M₄ * ε ^ 2) + |A| / ε ^ 2 * (M₆ * ε ^ 3) :=
      add_le_add (mul_le_mul_of_nonneg_left hfour (by positivity))
        (mul_le_mul_of_nonneg_left hsix (by positivity))
    _ = |A| * (M₄ + M₆) * ε := by field_simp [hε.ne']

/-- The normalized symmetric exponential remainder is nonnegative, and if `|R x| ≤ B ‖x‖ ^ m`
on `D` it is at most `B ^ 2 / ε ^ 2` times the normalized Gaussian moment of order `2 * m`. -/
private theorem symmetric_remainder_ratio_le_moment
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : QuadraticForm ℝ E) (hF : F.PosDef) (D : Set E) (hD : IsGaussianDomain D)
    (R : E → ℝ) (hR : AEStronglyMeasurable R (μ.restrict D))
    (hsmall : ∀ x ∈ D, |R x| ≤ F x / 4) (m : ℕ) (B : ℝ)
    (hB : ∀ x ∈ D, |R x| ≤ B * ‖x‖ ^ m) (ε : ℝ) (hε : 0 < ε) :
    0 ≤ (∫ x in D, Real.exp (-F x / ε) *
        (Real.exp (R x / ε) + Real.exp (-R x / ε) - 2) ∂μ) /
        (∫ x in D, Real.exp (-F x / ε) ∂μ) ∧
      (∫ x in D, Real.exp (-F x / ε) *
        (Real.exp (R x / ε) + Real.exp (-R x / ε) - 2) ∂μ) /
        (∫ x in D, Real.exp (-F x / ε) ∂μ) ≤
      B ^ 2 / ε ^ 2 * ((∫ x in D, ‖x‖ ^ (2 * m) * Real.exp (-(3 * F x) / (4 * ε)) ∂μ) /
        (∫ x in D, Real.exp (-F x / ε) ∂μ)) := by
  have hden : 0 ≤ ∫ x in D, Real.exp (-F x / ε) ∂μ :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let f : E → ℝ := fun x ↦ Real.exp (-F x / ε) *
    (Real.exp (R x / ε) + Real.exp (-(R x / ε)) - 2)
  let g : E → ℝ := fun x ↦ ‖x‖ ^ (2 * m) * Real.exp (-(3 * F x) / (4 * ε))
  have hf_nonneg (x : E) : 0 ≤ f x :=
    mul_nonneg (Real.exp_pos _).le (exp_remainder_bounds (R x / ε)).2.1
  have hneg (x : E) : -R x / ε = -(R x / ε) := neg_div _ _
  simp only [hneg]
  change 0 ≤ (∫ x in D, f x ∂μ) / _ ∧ (∫ x in D, f x ∂μ) / _ ≤ _ * ((∫ x in D, g x ∂μ) / _)
  refine ⟨div_nonneg (integral_nonneg hf_nonneg) hden, ?_⟩
  have hpointwise : ∀ᵐ x ∂μ.restrict D, f x ≤ B ^ 2 / ε ^ 2 * g x := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hsq : (R x / ε) ^ 2 ≤ B ^ 2 / ε ^ 2 * ‖x‖ ^ (2 * m) := by
      have h := sq_le_sq' (neg_le_of_abs_le (hB x hx)) (le_of_abs_le (hB x hx))
      rw [mul_pow, ← pow_mul, mul_comm m 2] at h
      rw [div_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h (by positivity)
    have hweight : -F x / ε + |R x / ε| ≤ -(3 * F x) / (4 * ε) := by
      rw [abs_div, abs_of_pos hε]
      calc
        -F x / ε + |R x| / ε ≤ -F x / ε + (F x / 4) / ε :=
          add_le_add_right (div_le_div_of_nonneg_right (hsmall x hx) hε.le) _
        _ = _ := by ring
    calc
      f x ≤ Real.exp (-F x / ε) * ((R x / ε) ^ 2 * Real.exp |R x / ε|) :=
        mul_le_mul_of_nonneg_left (exp_remainder_bounds (R x / ε)).2.2 (by positivity)
      _ = (R x / ε) ^ 2 * Real.exp (-F x / ε + |R x / ε|) := by
        rw [Real.exp_add]
        ring
      _ ≤ (B ^ 2 / ε ^ 2 * ‖x‖ ^ (2 * m)) * Real.exp (-(3 * F x) / (4 * ε)) :=
        mul_le_mul hsq (Real.exp_le_exp.mpr hweight) (by positivity) (by positivity)
      _ = B ^ 2 / ε ^ 2 * g x := by simp only [g, mul_assoc]
  let Q : QuadraticForm ℝ E := (3 / (4 * ε)) • F
  have hQ : Q.PosDef := hF.smul (by positivity)
  have hg : Integrable g (μ.restrict D) := by
    have h := (gaussian_integrable_moments_and_tail μ Q hQ).1 ((2 * m : ℕ) : ℝ)
      (Nat.cast_nonneg _)
    have hQ_exp (x : E) : -Q x = -(3 * F x) / (4 * ε) := by
      simp only [Q, smul_apply, smul_eq_mul]
      ring
    simp_rw [hQ_exp, Real.rpow_natCast] at h
    exact h.restrict
  have hdiag := ((QuadraticMap.associated F).toContinuousBilinearMap.continuous).clm_apply
    (continuous_id : Continuous (id : E → E))
  have hF_cont : Continuous F := by
    simpa only [id_eq, LinearMap.toContinuousBilinearMap_apply,
      QuadraticMap.associated_eq_self_apply] using hdiag
  have hw : AEStronglyMeasurable (fun x ↦ Real.exp (-F x / ε)) (μ.restrict D) :=
    (hF_cont.neg.div_const ε).rexp.aestronglyMeasurable
  have ht : AEMeasurable (fun x ↦ R x / ε) (μ.restrict D) := hR.aemeasurable.div_const ε
  have hrem : AEStronglyMeasurable
      (fun x ↦ Real.exp (R x / ε) + Real.exp (-(R x / ε)) - 2) (μ.restrict D) :=
    ((ht.exp.add (ht.neg.exp)).sub aemeasurable_const).aestronglyMeasurable
  have hmajorant := hg.const_mul (B ^ 2 / ε ^ 2)
  have hf : Integrable f (μ.restrict D) := hmajorant.mono' (hw.mul hrem) <| by
    filter_upwards [hpointwise] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hf_nonneg x)] using hx
  calc
    (∫ x in D, f x ∂μ) / (∫ x in D, Real.exp (-F x / ε) ∂μ) ≤
        (∫ x in D, B ^ 2 / ε ^ 2 * g x ∂μ) / (∫ x in D, Real.exp (-F x / ε) ∂μ) :=
      div_le_div_of_nonneg_right (integral_mono_ae hf hmajorant hpointwise) hden
    _ = _ := by rw [integral_const_mul, mul_div_assoc]

/-- The normalized symmetric exponential remainder is nonnegative and of order `ε`
on a sufficiently small Gaussian domain. -/
theorem gaussian_square_ratio
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : QuadraticForm ℝ E) (hF : F.PosDef) (P : E [×3]→L[ℝ] ℝ) (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : Set E, IsGaussianDomain D → D ⊆ Metric.ball 0 δ →
      ∃ K : ℝ, ∀ R : E → ℝ, AEStronglyMeasurable R (μ.restrict D) →
        (∀ x ∈ D, |R x - P (fun _ ↦ x)| ≤ C * ‖x‖ ^ 4) →
        (∀ x ∈ D, |R x| ≤ F x / 4) → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          0 ≤ (∫ x in D, Real.exp (-F x / ε) *
            (Real.exp (R x / ε) + Real.exp (-R x / ε) - 2) ∂μ) /
            (∫ x in D, Real.exp (-F x / ε) ∂μ) ∧
          (∫ x in D, Real.exp (-F x / ε) *
            (Real.exp (R x / ε) + Real.exp (-R x / ε) - 2) ∂μ) /
            (∫ x in D, Real.exp (-F x / ε) ∂μ) ≤ K * ε := by
  refine ⟨1, one_pos, fun D hD hball ↦ ?_⟩
  obtain ⟨-, hmoments⟩ := gaussian_domain_moments μ F hF D hD
  obtain ⟨M, hM⟩ := hmoments (6 : ℕ) (by norm_num)
  let B : ℝ := ‖P‖ + |C|
  refine ⟨B ^ 2 * M, fun R hR happrox hsmall ε hε hεone ↦ ?_⟩
  have hR_bound (x : E) (hx : x ∈ D) : |R x| ≤ B * ‖x‖ ^ 3 := by
    have hnorm : ‖x‖ ≤ 1 :=
      (by simpa only [Metric.mem_ball, dist_zero_right] using hball hx : ‖x‖ < 1).le
    have hP : |P (fun _ ↦ x)| ≤ ‖P‖ * ‖x‖ ^ 3 := by
      simpa only [Real.norm_eq_abs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        using P.le_opNorm (fun _ ↦ x)
    calc
      |R x| ≤ |R x - P (fun _ ↦ x)| + |P (fun _ ↦ x)| := by
        simpa only [sub_add_cancel] using abs_add_le (R x - P (fun _ ↦ x)) (P (fun _ ↦ x))
      _ ≤ C * ‖x‖ ^ 4 + ‖P‖ * ‖x‖ ^ 3 := add_le_add (happrox x hx) hP
      _ ≤ |C| * ‖x‖ ^ 3 + ‖P‖ * ‖x‖ ^ 3 := by
        apply add_le_add_left
        calc
          C * ‖x‖ ^ 4 ≤ |C| * ‖x‖ ^ 4 :=
            mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
          _ = (|C| * ‖x‖ ^ 3) * ‖x‖ := by rw [pow_succ, mul_assoc]
          _ ≤ |C| * ‖x‖ ^ 3 := mul_le_of_le_one_right (by positivity) hnorm
      _ = B * ‖x‖ ^ 3 := by simp only [B, add_comm ‖P‖ |C|, add_mul]
  obtain ⟨hnonneg, hle⟩ := symmetric_remainder_ratio_le_moment μ F hF D hD R hR hsmall 3 B
    hR_bound ε hε
  refine ⟨hnonneg, hle.trans ?_⟩
  have hmoment := hM ε hε hεone
  simp only [show ((6 : ℕ) : ℝ) / 2 = (3 : ℕ) by norm_num, Real.rpow_natCast] at hmoment
  calc
    _ ≤ B ^ 2 / ε ^ 2 * (M * ε ^ 3) := mul_le_mul_of_nonneg_left hmoment (by positivity)
    _ = B ^ 2 * M * ε := by field_simp [hε.ne']

/-- For a remainder of quartic order, the normalized symmetric exponential remainder is of
order `ε ^ 2`; the constant depends only on the form, the domain and the quartic bound. -/
theorem gaussian_square_ratio_quartic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : QuadraticForm ℝ E) (hF : F.PosDef) :
    ∃ δ : (E [×3]→L[ℝ] ℝ) → ℝ → ℝ, (∀ P : E [×3]→L[ℝ] ℝ, ∀ C : ℝ, 0 < δ P C) ∧
      ∀ D : Set E, IsGaussianDomain D → ∀ C₄ : ℝ, ∃ K : ℝ,
        ∀ P : E [×3]→L[ℝ] ℝ, ∀ C : ℝ, D ⊆ Metric.ball 0 (δ P C) →
        ∀ R : E → ℝ, AEStronglyMeasurable R (μ.restrict D) →
        (∀ x ∈ D, |R x - P (fun _ ↦ x)| ≤ C * ‖x‖ ^ 4) →
        (∀ x ∈ D, |R x| ≤ F x / 4) → (∀ x ∈ D, |R x| ≤ C₄ * ‖x‖ ^ 4) →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          (∫ x in D, Real.exp (-F x / ε) *
            (Real.exp (R x / ε) + Real.exp (-R x / ε) - 2) ∂μ) /
            (∫ x in D, Real.exp (-F x / ε) ∂μ) ≤ K * ε ^ 2 := by
  refine ⟨fun _ _ ↦ 1, fun _ _ ↦ one_pos, fun D hD C₄ ↦ ?_⟩
  obtain ⟨-, hmoments⟩ := gaussian_domain_moments μ F hF D hD
  obtain ⟨M, hM⟩ := hmoments (8 : ℕ) (by norm_num)
  refine ⟨C₄ ^ 2 * M, fun P C _ R hR _ hsmall hquartic ε hε hεone ↦ ?_⟩
  refine (symmetric_remainder_ratio_le_moment μ F hF D hD R hR hsmall 4 C₄ hquartic ε
    hε).2.trans ?_
  have hmoment := hM ε hε hεone
  simp only [show ((8 : ℕ) : ℝ) / 2 = (4 : ℕ) by norm_num, Real.rpow_natCast] at hmoment
  calc
    _ ≤ C₄ ^ 2 / ε ^ 2 * (M * ε ^ 4) := mul_le_mul_of_nonneg_left hmoment (by positivity)
    _ = C₄ ^ 2 * M * ε ^ 2 := by field_simp [hε.ne']

end EyringKramer
