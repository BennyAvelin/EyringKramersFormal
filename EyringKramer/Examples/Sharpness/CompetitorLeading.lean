/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.CompetitorLocal
public import EyringKramer.Capacity.Flow
import EyringKramer.Examples.Sharpness.CompetitorErrors
import EyringKramer.Capacity.LongitudinalEnergy
import EyringKramer.Capacity.NeckResistance
import EyringKramer.Capacity.TransverseCutoff
import EyringKramer.Capacity.TruncatedProfile
import EyringKramer.Capacity.TubeCurrent

/-! # The two signed first-order coefficients of the local competitors

The mixed quartic gives coefficient `-c / (a * b)` for the longitudinal energy
divided by `saddleK`, and `c / (a * b)` for the neck resistance multiplied by `saddleK`.
Both expansions have quadratic remainders for small noise.
-/

public noncomputable section

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer.Sharpness.Competitor

/-- For a sufficiently small neck whose closed box lies in an exact rectangle, the
longitudinal trial field for the given orientation and transverse cutoff has finite
energy at sufficiently small noise. Its energy divided by `saddleK` is
`1 - c ε / (a * b)` up to a quadratic error. -/
theorem longitudinal_first_order (M : Model) (Tm : Terminals M.V) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale M.V r}, (r : ℝ) ≤ r₀ →
      ∀ l t : ℝ, IsExactRectangle M l t →
        closure (neckBox M.V r) ⊆ rectangle l t →
      ∀ ς : ℝ, IsWellAOrientation M.V ς →
      ∀ p : ℝ → ℝ, IsNeckProfile (neckj M.V r) p →
      ∀ _Z : Separator M.V Tm r ς p, ∀ χ : (ℝ ∙ saddleAxis M.V)ᗮ → ℝ,
        IsTransverseCutoff M.V r χ →
        ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          energy M.V ε (longitudinalField M.V r ς χ ε) ≠ ⊤ ∧
          |(energy M.V ε (longitudinalField M.V r ς χ ε)).toReal / saddleK M.V ε -
            (1 - M.c / (M.profile.a * M.b) * ε)| ≤ C * (ε : ℝ) ^ 2 := by
  obtain ⟨r₀, hr₀, hlong⟩ := longitudinal_energy_asymptotic Tm
  refine ⟨r₀, hr₀, fun r hr l t hD hbox ς hς p hp Z χ hχ => ?_⟩
  have ha := M.profile.a_pos
  have hrp := r.property.pos
  obtain ⟨heq, _⟩ := hlong r hr ς hς p hp Z χ hχ
  have hj : 0 < neckj M.V r := Real.sqrt_pos.mpr
    (div_pos r.property.pos (mul_pos (by norm_num) (saddle_witness M).1))
  have hj2 : M.profile.a / 2 * neckj M.V r ^ 2 ≤ 4 * (r : ℝ) := by
    rw [neckj, (saddle_data M).1, Real.sq_sqrt (by positivity)]
    have he : M.profile.a / 2 * ((r : ℝ) / (8 * M.profile.a)) = (r : ℝ) / 16 := by
      field_simp [M.profile.a_pos.ne']
      ring
    rw [he]
    linarith only [r.property.pos]
  obtain ⟨CM, hCM, εM, hεM, hM⟩ :=
    local_integral_moments M hD r hbox (neckj M.V r) hj hj2 ς hς.1 χ hχ
  let F : Ioc (0 : ℝ) 1 → ℝ := fun ε =>
    ∫ s in neckJ M.V r, ∫ y in neckY M.V r,
      χ y ^ 2 * Real.exp (-(saddleLongQuad M.V s + saddleTransQuad M.V y) / ε) *
        Real.exp (-saddleRemainder M.V (saddleChart M.V ς (s, y)) / ε)
  let a := fun ε => F ε / (saddleI M.V ε * saddleZ M.V ε)
  let tN := fun ε => truncatedNormalization M.V r ε / saddleI M.V ε
  let k := M.c / (M.profile.a * M.b)
  have hA : ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ εM →
      |a ε - (1 + (-k) * ε)| ≤ CM * (ε : ℝ) ^ 2 := by
    intro ε hεsmall
    have hh := hM (-1) (Or.inr rfl) ε hεsmall
    rw [← neckJ_eq_Ioo M.V (saddle_witness M).1] at hh
    simpa only [a, F, k, neg_one_mul, neg_div, neg_mul, one_mul] using hh
  obtain ⟨_, AC, c, hc, hcut⟩ := (exists_transverse_cutoff M.V r).2 χ hχ
  obtain ⟨C, hC, ε₀, hε₀, hfinal⟩ := normalize_first_order (-k) CM AC c εM hCM hc hεM
    a tN hA (fun ε => (hcut ε).2.2)
  refine ⟨C, hC, ε₀, hε₀, fun ε hεsmall => ?_⟩
  obtain ⟨hI, hZ⟩ := factors_pos M ε
  have hF : 0 ≤ F ε := integral_nonneg fun s => integral_nonneg fun y => by
    positivity
  have hJ : truncatedNormalization M.V r ε ≠ 0 :=
    (truncated_profile_spec M.V r ε).1.ne'
  let X := (ε : ℝ) * Real.exp (-M.V.U M.V.z / ε) /
    truncatedNormalization M.V r ε ^ 2 * F ε
  have hX : 0 ≤ X := by have hε := ε.property.1; dsimp only [X]; positivity
  have hE : energy M.V ε (longitudinalField M.V r ς χ ε) = ENNReal.ofReal X := heq ε
  have hratio : X / saddleK M.V ε = a ε / tN ε ^ 2 := by
    dsimp only [X, a, tN]
    rw [saddleK]
    field_simp [hI.ne', hZ.ne', hJ, ε.property.1.ne', Real.exp_ne_zero]
  refine ⟨by rw [hE]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [hE, ENNReal.toReal_ofReal hX, hratio]
  simpa only [k, neg_mul, sub_eq_add_neg] using hfinal ε hεsmall

/-- For a sufficiently small neck whose closed box lies in an exact rectangle, the
current from an oriented access tube and transverse cutoff has finite resistance
inside the neck at sufficiently small noise. That resistance times `saddleK` is
`1 + c ε / (a * b)` up to a quadratic error. -/
theorem neck_first_order (M : Model) (Tm : Terminals M.V) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale M.V r}, (r : ℝ) ≤ r₀ →
      ∀ l t : ℝ, IsExactRectangle M l t →
        closure (neckBox M.V r) ⊆ rectangle l t →
      ∀ ς : ℝ, IsWellAOrientation M.V ς → ∀ T : AccessTube M.V Tm r ς,
      ∀ χ : (ℝ ∙ saddleAxis M.V)ᗮ → ℝ, IsTransverseCutoff M.V r χ →
        ∃ C > 0, ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          flowResistance M.V ε (tubeCurrent r T χ ε) (neck M.V r) ≠ ⊤ ∧
          |(flowResistance M.V ε (tubeCurrent r T χ ε) (neck M.V r)).toReal *
              saddleK M.V ε - (1 + M.c / (M.profile.a * M.b) * ε)| ≤
            C * (ε : ℝ) ^ 2 := by
  obtain ⟨r₀, hr₀, hneck⟩ := neck_resistance_asymptotic Tm
  refine ⟨r₀, hr₀, fun r hr l t hD hbox ς hς T χ hχ => ?_⟩
  have ha := M.profile.a_pos
  have hrp := r.property.pos
  obtain ⟨heq, _⟩ := hneck r hr ς hς T χ hχ
  have hj : 0 < neckL M.V r := Real.sqrt_pos.mpr
    (div_pos (mul_pos (by norm_num) r.property.pos) (saddle_witness M).1)
  have hj2 : M.profile.a / 2 * neckL M.V r ^ 2 ≤ 4 * (r : ℝ) := by
    rw [neckL, (saddle_data M).1, Real.sq_sqrt (by positivity)]
    apply le_of_eq
    field_simp [M.profile.a_pos.ne']
    ring
  obtain ⟨CM, hCM, εM, hεM, hM⟩ :=
    local_integral_moments M hD r hbox (neckL M.V r) hj hj2 ς hς.1 χ hχ
  let F : Ioc (0 : ℝ) 1 → ℝ := fun ε =>
    ∫ s in neckI M.V r, ∫ y in neckY M.V r,
      χ y ^ 2 * Real.exp (-(saddleLongQuad M.V s + saddleTransQuad M.V y) / ε) *
        Real.exp (saddleRemainder M.V (saddleChart M.V ς (s, y)) / ε)
  let a := fun ε => F ε / (saddleI M.V ε * saddleZ M.V ε)
  let tN := fun ε => cutoffNormalization M.V r χ ε / saddleZ M.V ε
  let k := M.c / (M.profile.a * M.b)
  have hA : ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ εM →
      |a ε - (1 + k * ε)| ≤ CM * (ε : ℝ) ^ 2 := by
    intro ε hεsmall
    have hh := hM 1 (Or.inl rfl) ε hεsmall
    rw [← neckI_eq_Ioo M.V (saddle_witness M).1] at hh
    simpa only [a, F, k, one_mul] using hh
  obtain ⟨_, AC, c, hc, hcut⟩ := (exists_transverse_cutoff M.V r).2 χ hχ
  have ht : ∀ ε : Ioc (0 : ℝ) 1, |tN ε - 1| ≤ AC * Real.exp (-c / ε) := by
    intro ε
    simpa only [tN, cutoffNormalization, pow_one] using (hcut ε).1 1 (by norm_num)
  obtain ⟨C, hC, ε₀, hε₀, hfinal⟩ := normalize_first_order k CM AC c εM hCM hc hεM
    a tN hA ht
  refine ⟨C, hC, ε₀, hε₀, fun ε hεsmall => ?_⟩
  obtain ⟨hI, hZ⟩ := factors_pos M ε
  have hF : 0 ≤ F ε := integral_nonneg fun s => integral_nonneg fun y => by
    positivity
  have hN : cutoffNormalization M.V r χ ε ≠ 0 :=
    (tube_current_spec Tm r ς hς T χ hχ ε).1.ne'
  let X := Real.exp (M.V.U M.V.z / ε) /
    ((ε : ℝ) * cutoffNormalization M.V r χ ε ^ 2) * F ε
  have hX : 0 ≤ X := by have hε := ε.property.1; dsimp only [X]; positivity
  have hE : flowResistance M.V ε (tubeCurrent r T χ ε) (neck M.V r) =
      ENNReal.ofReal X := heq ε
  have hexp : Real.exp (M.V.U M.V.z / (ε : ℝ)) =
      (Real.exp (-M.V.U M.V.z / ε))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  have hratio : X * saddleK M.V ε = a ε / tN ε ^ 2 := by
    dsimp only [X, a, tN]
    rw [saddleK, hexp]
    field_simp [hI.ne', hZ.ne', hN, ε.property.1.ne', Real.exp_ne_zero]
  refine ⟨by rw [hE]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [hE, ENNReal.toReal_ofReal hX, hratio]
  exact hfinal ε hεsmall

end EyringKramer.Sharpness.Competitor

end
