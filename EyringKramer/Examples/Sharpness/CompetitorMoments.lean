/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.Construction
public import EyringKramer.Capacity.Cutoff
import EyringKramer.Capacity.TransverseCutoff
import EyringKramer.Examples.Sharpness.Moments
import EyringKramer.Examples.Sharpness.SaddleJets
import TauCeti.Probability.Distributions.Gaussian.Density

/-! # The quartic moment estimate in physical Lebesgue coordinates

Replacing the product Gaussian by its Lebesgue density gives the expansions of the
two signed quartic integrals for smooth even weights, including squared transverse
cutoffs. The positive quartic exponential is integrated only on the fixed exact rectangle.
-/

public noncomputable section

open Set MeasureTheory Matrix ProbabilityTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer.Sharpness

/-- Squaring a lifted transverse cutoff gives exactly an even weight of the kind
used by the quartic moment estimate. -/
theorem isEvenWeight_liftedCutoff_sq (M : Model)
    (r : {r : ℝ // IsNeckScale M.V r}) (χ : (ℝ ∙ saddleAxis M.V)ᗮ → ℝ)
    (hχ : IsTransverseCutoff M.V r χ) :
    IsEvenWeight (fun x => liftedCutoff M.V χ x ^ 2) := by
  let π := (ℝ ∙ saddleAxis M.V)ᗮ.orthogonalProjectionOnto
  have hcut : ContDiff ℝ (⊤ : ℕ∞) (liftedCutoff M.V χ) :=
    hχ.1.comp (π.contDiff.comp (contDiff_id.sub contDiff_const))
  have heven := (exists_transverse_cutoff M.V r).2 χ hχ |>.1
  refine ⟨hcut.pow 2, fun x => ⟨sq_nonneg _,
    pow_le_one₀ (hχ.2.2.2.1 _).1 (hχ.2.2.2.1 _).2⟩, ?_, ?_⟩
  · intro x
    simp only [liftedCutoff, model_z_eq_zero, sub_zero, map_neg, heven]
  · have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) =>
        saddleTransQuad M.V (π x)) :=
      (continuous_saddleTransQuad M.V).comp (continuous_subtypeVal.comp π.continuous)
    have hzero : saddleTransQuad M.V ((π 0) : EuclideanSpace ℝ (Fin 2)) = 0 := by
      simp only [map_zero, Submodule.coe_zero, saddleTransQuad, WithLp.ofLp_zero,
        Matrix.mulVec_zero, dotProduct_zero, mul_zero]
    have hnear : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
        saddleTransQuad M.V (π x) < (r : ℝ) / 4 :=
      (isOpen_lt hcont continuous_const).mem_nhds
        (by
          change saddleTransQuad M.V (π 0) < (r : ℝ) / 4
          rw [hzero]
          exact div_pos r.property.pos (by norm_num))
    filter_upwards [hnear] with x hx
    simp only [liftedCutoff, model_z_eq_zero, sub_zero]
    change χ (π x) ^ 2 = 1
    rw [hχ.2.2.2.2.1 (π x) hx.le, one_pow]

/-- The weighted signed quartic integral, with its Lebesgue Gaussian normalization,
has the same coefficient and quadratic remainder as the probability moment. -/
theorem quartic_lebesgue_moments (M : Model) (l t : ℝ) (hD : IsExactRectangle M l t)
    (χ : EuclideanSpace ℝ (Fin 2) → ℝ) (hχ : IsEvenWeight χ) :
    ∃ C > 0, ∃ ε₀ > 0, ∀ sign : ℝ, (sign = 1 ∨ sign = -1) →
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |(∫ x in rectangle l t, χ x * Real.exp
            ((-(M.profile.a * (x 0) ^ 2 / 2 + M.b * (x 1) ^ 2 / 2) +
              sign * M.c * (x 0) ^ 2 * (x 1) ^ 2) / ε)) /
            (2 * Real.pi * (ε : ℝ) / Real.sqrt (M.profile.a * M.b)) -
          (1 + sign * M.c / (M.profile.a * M.b) * ε)| ≤ C * (ε : ℝ) ^ 2 := by
  obtain ⟨C, hC, ε₀, hε₀, hmoment⟩ :=
    (quartic_exponential_moments M l t hD).2 χ hχ
  refine ⟨C, hC, ε₀, hε₀, fun sign hsign ε hεsmall => ?_⟩
  let S : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(ε : ℝ) / M.profile.a, (ε : ℝ) / M.b]
  let N := 2 * Real.pi * (ε : ℝ) / Real.sqrt (M.profile.a * M.b)
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun x =>
    χ x * Real.exp (sign * M.c * (x 0) ^ 2 * (x 1) ^ 2 / ε)
  have hS : S.PosDef := by
    apply posDef_diagonal_iff.mpr
    intro i
    fin_cases i
    · exact div_pos ε.property.1 M.profile.a_pos
    · exact div_pos ε.property.1 M.b_pos
  have hSinv : S⁻¹ = diagonal ![M.profile.a / (ε : ℝ), M.b / (ε : ℝ)] := by
    apply Matrix.inv_eq_right_inv
    dsimp only [S]
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    fin_cases i
    · change (ε : ℝ) / M.profile.a * (M.profile.a / ε) = 1
      field_simp [ε.property.1.ne', M.profile.a_pos.ne']
    · change (ε : ℝ) / M.b * (M.b / ε) = 1
      field_simp [ε.property.1.ne', M.b_pos.ne']
  have hdet : S.det = (ε : ℝ) ^ 2 / (M.profile.a * M.b) := by
    simp only [S, det_diagonal, Fin.prod_univ_two, cons_val_zero, cons_val_one]
    ring
  have hpdf (x : EuclideanSpace ℝ (Fin 2)) :
      TauCeti.Probability.multivariateGaussianPDFReal 0 S x =
        Real.exp (-(M.profile.a * (x 0) ^ 2 / 2 + M.b * (x 1) ^ 2 / 2) / ε) / N := by
    have hquad : ⟪x, S⁻¹.toEuclideanLin x⟫ =
        (M.profile.a * (x 0) ^ 2 + M.b * (x 1) ^ 2) / (ε : ℝ) := by
      rw [hSinv]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        Matrix.toLpLin_apply, mulVec_diagonal, dotProduct,
        Fin.sum_univ_two, cons_val_zero, cons_val_one]
      ring
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [sub_zero, Fintype.card_fin, Nat.cast_ofNat, hquad, hdet]
    have hsqrt : Real.sqrt ((ε : ℝ) ^ 2 / (M.profile.a * M.b)) =
        (ε : ℝ) / Real.sqrt (M.profile.a * M.b) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq ε.property.1.le]
    have hpow : ((ε : ℝ) ^ 2 / (M.profile.a * M.b)) ^ (-(1 : ℝ) / 2) =
        ((ε : ℝ) / Real.sqrt (M.profile.a * M.b))⁻¹ := by
      rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg (div_nonneg (sq_nonneg _) (mul_pos M.profile.a_pos M.b_pos).le),
        ← Real.sqrt_eq_rpow, hsqrt]
    have htwo : (2 * Real.pi) ^ (-(2 : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
      rw [show -(2 : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    rw [htwo, hpow]
    have hphase : -((M.profile.a * (x 0) ^ 2 + M.b * (x 1) ^ 2) /
        (ε : ℝ)) / 2 =
        -(M.profile.a * (x 0) ^ 2 / 2 + M.b * (x 1) ^ 2 / 2) / ε := by ring
    rw [hphase]
    dsimp only [N]
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  have hDm : MeasurableSet (rectangle l t) :=
    ((isOpen_lt (by fun_prop : Continuous
      (fun x : EuclideanSpace ℝ (Fin 2) => |x 0|)) continuous_const).inter
      (isOpen_lt (by fun_prop : Continuous
        (fun x : EuclideanSpace ℝ (Fin 2) => |x 1|)) continuous_const)).measurableSet
  have hμ : productGaussian M ε =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 S) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0
  have hintegral : (∫ x in rectangle l t, F x ∂productGaussian M ε) =
      (∫ x in rectangle l t, χ x * Real.exp
        ((-(M.profile.a * (x 0) ^ 2 / 2 + M.b * (x 1) ^ 2 / 2) +
          sign * M.c * (x 0) ^ 2 * (x 1) ^ 2) / ε)) / N := by
    rw [hμ, setIntegral_withDensity_eq_setIntegral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S)
      (Filter.Eventually.of_forall fun _ =>
        TauCeti.Probability.multivariateGaussianPDF_lt_top _ _ _) F hDm, ← integral_div]
    apply setIntegral_congr_fun hDm
    intro x _
    dsimp only
    rw [TauCeti.Probability.toReal_multivariateGaussianPDF, hpdf]
    dsimp only [F, smul_eq_mul]
    rw [add_div, Real.exp_add]
    ring
  have herr := (hmoment sign hsign ε hεsmall).2
  change |(∫ x in rectangle l t, F x ∂productGaussian M ε) - _| ≤ _ at herr
  rwa [hintegral] at herr

end EyringKramer.Sharpness

end
