/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Capacity.Cutoff
import EyringKramer.Capacity.TransverseCutoff
import EyringKramer.GaussianIntegration.ExpBounds
import EyringKramer.Setting.ModelIntegrals
import EyringKramer.Setting.SaddleTaylor
import EyringKramer.Lib.Gaussian.Quadratic
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family

/-! # Gaussian L² control of the transverse access flux

Continuity and Gaussian L² bounds for the normalized transverse flux `transverseFluxDensity`.
-/

public noncomputable section

open MeasureTheory Set Matrix
open scoped RealInnerProductSpace

namespace EyringKramer

/-- The normalized cutoff flux is continuous on the transverse space. -/
theorem continuous_transverseFluxDensity {d : ℕ} {V : EKPotential d}
    (r : {r : ℝ // IsNeckScale V r}) {χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ}
    (hχ : IsTransverseCutoff V r χ) (ε : Ioc (0 : ℝ) 1) :
    Continuous (transverseFluxDensity V r χ ε) := by
  have hquad : Continuous (fun y : (ℝ ∙ saddleAxis V)ᗮ => saddleTransQuad V y) :=
    (continuous_saddleTransQuad V).comp continuous_subtypeVal
  exact (hχ.1.continuous.mul ((hquad.neg.div_const _).rexp)).div_const _

/--
For an admissible cutoff and sufficiently small positive noise, the square of
`transverseFluxDensity` is integrable, and its integral over `neckY V r` is bounded by
`B * ε ^ (-(d - 1) / 2)` with the dimension subtraction taken in `ℕ`.
-/
theorem transverseFluxDensity_l2_bound {d : ℕ} {V : EKPotential d}
    (r : {r : ℝ // IsNeckScale V r})
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsTransverseCutoff V r χ) :
    ∃ B ε₀ : ℝ, 0 < B ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      Integrable (fun y => (transverseFluxDensity V r χ ε y) ^ 2) ∧
      (∫ y in neckY V r, (transverseFluxDensity V r χ ε y) ^ 2) ≤
        B * (ε : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2) := by
  obtain ⟨⟨_, _, _⟩, O, hO, hQ, _⟩ := saddle_precision_posDef V
  obtain ⟨_, hrange, _, hquad, _⟩ := saddle_model_integrals V O 1 hO
  let Q := frameTransverseHessian V O
  have hkernel (y : EuclideanSpace ℝ (Fin (d - 1))) :
      saddleTransQuad V (frameTransverse O y) = quadraticPhase Q y := by
    rw [saddleTransQuad, ← hquad y, quadraticPhase_eq_dotProduct, one_div_mul_eq_div]
  have hZ (ε : Ioc (0 : ℝ) 1) : saddleZ V ε = quadraticNormalization Q ε :=
    saddleZ_eq_quadraticNormalization V O 1 hO ε
  let Y := (ℝ ∙ saddleAxis V)ᗮ
  have hidx : Function.Injective (transverseIdx (d := d)) := by
    intro i j hij
    apply Fin.ext
    exact Nat.add_right_cancel (congrArg Fin.val hij)
  have he₀ := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).comp _ hidx
  let ι := O.toLinearIsometry.comp he₀.synthesisMapIsometry
  have hι (y : EuclideanSpace ℝ (Fin (d - 1))) : ι y = frameTransverse O y := by
    change O (he₀.synthesisMapIsometry y) = O (transverseInsert y)
    rw [Orthonormal.synthesisMapIsometry_apply]
    rfl
  let L := ι.toLinearMap.codRestrict Y (fun y => by
    change ι y ∈ Y
    rw [hι]
    change frameTransverse O y ∈ ((ℝ ∙ saddleAxis V)ᗮ : Set _)
    rw [← hrange]
    exact mem_range_self y)
  have hLIso : Isometry L := by
    intro x y
    exact ι.isometry x y
  have hsurj : Function.Surjective L := by
    intro y
    have hy : (y : EuclideanSpace ℝ (Fin d)) ∈ range (frameTransverse O) := by
      rw [hrange]
      exact y.property
    obtain ⟨z, hz⟩ := hy
    exact ⟨z, Subtype.ext ((hι z).trans hz)⟩
  let e := LinearIsometryEquiv.ofSurjective (L.toLinearIsometry hLIso) hsurj
  obtain ⟨Cfull, hCfull, hfull⟩ := (quadratic_gaussian_integral_and_l2_bound Q hQ).2
  obtain ⟨_, C, c, hc, hcut⟩ := (exists_transverse_cutoff V r).2 χ hχ
  let ε₀ := c / (2 * (|C| + 1))
  have hε₀ : 0 < ε₀ := div_pos hc (by positivity)
  refine ⟨4 * Cfull, ε₀, by positivity, hε₀, fun ε hεsmall => ?_⟩
  have hε := ε.property.1
  have hexp := exp_neg_div_le_div hc hε
  have herr : |cutoffNormalization V r χ ε / saddleZ V ε - 1| ≤ 1 / 2 := by
    have h := ((hcut ε).1 1 (by norm_num))
    simp only [pow_one] at h
    change |cutoffNormalization V r χ ε / saddleZ V ε - 1| ≤ _ at h
    calc
      _ ≤ C * Real.exp (-c / (ε : ℝ)) := h
      _ ≤ |C| * ((ε : ℝ) / c) := mul_le_mul (le_abs_self C) hexp
        (Real.exp_pos _).le (abs_nonneg _)
      _ ≤ |C| * (ε₀ / c) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right hεsmall hc.le) (abs_nonneg _)
      _ ≤ 1 / 2 := by
        dsimp only [ε₀]
        have heq : c / (2 * (|C| + 1)) / c = 1 / (2 * (|C| + 1)) := by
          field_simp
        rw [heq, mul_one_div]
        apply (div_le_iff₀ (by positivity : 0 < 2 * (|C| + 1))).2
        linarith only [abs_nonneg C]
  have hZpos : 0 < saddleZ V ε := hZ ε ▸
    ((quadratic_gaussian_integral_and_l2_bound Q hQ).1 ε hε).2.1
  have hden : saddleZ V ε / 2 ≤ cutoffNormalization V r χ ε := by
    have hl := (abs_le.mp herr).1
    have : 1 / 2 ≤ cutoffNormalization V r χ ε / saddleZ V ε := by
      linarith only [hl]
    have := (le_div_iff₀ hZpos).1 this
    linarith only [this]
  have hpos : 0 < cutoffNormalization V r χ ε := (half_pos hZpos).trans_le hden
  let g : Y → ℝ := fun y => Real.exp (-saddleTransQuad V y / ε) / saddleZ V ε
  have hge (z : EuclideanSpace ℝ (Fin (d - 1))) :
      g (e z) = quadraticDensity Q ε z / quadraticNormalization Q ε := by
    change Real.exp (-saddleTransQuad V (ι z) / ε) / saddleZ V ε = _
    rw [hι, hkernel, hZ]
    rfl
  obtain ⟨hfulli, hfullbound⟩ := hfull ε hε
  have hgi : Integrable (fun y => g y ^ 2) := by
    apply (e.measurePreserving.integrable_comp_emb e.toHomeomorph.measurableEmbedding).1
    simpa only [Function.comp_def, hge] using hfulli
  have hgintegral : (∫ y, g y ^ 2) =
      ∫ z, (quadraticDensity Q ε z / quadraticNormalization Q ε) ^ 2 := by
    have h := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding
      (fun y => g y ^ 2)
    simpa only [hge] using h.symm
  have hinv : (cutoffNormalization V r χ ε)⁻¹ ≤ 2 / saddleZ V ε := by
    rw [inv_eq_one_div, div_le_div_iff₀ hpos hZpos]
    linarith only [hden]
  have hpoint (y : Y) : (transverseFluxDensity V r χ ε y) ^ 2 ≤ 4 * g y ^ 2 := by
    have hw0 : 0 ≤ transverseFluxDensity V r χ ε y :=
      div_nonneg (mul_nonneg (hχ.2.2.2.1 y).1 (Real.exp_pos _).le) hpos.le
    have hlinear : transverseFluxDensity V r χ ε y ≤ 2 * g y := by
      change χ y * Real.exp (-saddleTransQuad V y / ε) / cutoffNormalization V r χ ε ≤ _
      rw [div_eq_mul_inv]
      calc
        _ ≤ Real.exp (-saddleTransQuad V y / ε) * (2 / saddleZ V ε) :=
          mul_le_mul (mul_le_of_le_one_left (Real.exp_pos _).le (hχ.2.2.2.1 y).2)
            hinv (inv_nonneg.mpr hpos.le) (Real.exp_pos _).le
        _ = _ := by dsimp only [g]; ring
    calc
      _ ≤ (2 * g y) ^ 2 := pow_le_pow_left₀ hw0 hlinear 2
      _ = _ := by ring
  have hi : Integrable (fun y => (transverseFluxDensity V r χ ε y) ^ 2) := by
    have hm : AEStronglyMeasurable (fun y => (transverseFluxDensity V r χ ε y) ^ 2) :=
      ((continuous_transverseFluxDensity r hχ ε).pow 2).aestronglyMeasurable
    exact (hgi.const_mul 4).mono' hm (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpoint y)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ y in neckY V r, 4 * g y ^ 2 :=
      setIntegral_mono hi.integrableOn (hgi.const_mul 4).integrableOn hpoint
    _ ≤ ∫ y, 4 * g y ^ 2 := setIntegral_le_integral (hgi.const_mul 4)
      (ae_of_all _ fun y => mul_nonneg (by norm_num) (sq_nonneg (g y)))
    _ = 4 * ∫ y, g y ^ 2 := integral_const_mul _ _
    _ ≤ 4 * (Cfull * (ε : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2)) := by
      rw [hgintegral]
      exact mul_le_mul_of_nonneg_left hfullbound (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

end EyringKramer

end
