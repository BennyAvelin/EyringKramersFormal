/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.ExactResistance
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import TauCeti.Analysis.InnerProductSpace.LinearIsometry

/-!
# Total resistance of the exact-profile quartic competitors

The exact neck resistance and the access gap bound the unit current's total
resistance: its product with `capacityLeading` has exponentially small error from one.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer.Quartic

/-- For sufficiently small neck scales and noise, the total resistance of
`tubeCurrent` is finite and its product with `capacityLeading` has exponential error from one. -/
theorem exact_total_resistance_relative (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) (Tm : Terminals V) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∀ ς : ℝ, IsWellAOrientation V ς → ∀ T : AccessTube V Tm r ς,
      ∀ χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ, IsTransverseCutoff V r χ →
      ∀ ℓ : Ioo (0 : ℝ) (1 / 2), (ℓ : ℝ) = neckj V r →
      ∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          flowResistance V ε (tubeCurrent r T χ ε) univ ≠ ⊤ ∧
          |(flowResistance V ε (tubeCurrent r T χ ε) univ).toReal *
            capacityLeading ℓ ε - 1| ≤ C * Real.exp (-c / ε) := by
  obtain ⟨rN, hrN, hneck⟩ := exact_neck_resistance_relative V hU hA Tm
  obtain ⟨rA, hrA, haccess⟩ := exact_access_resistance_relative V hU hA Tm
  refine ⟨min rN rA, lt_min hrN hrA, fun r hr ς hς T χ hχ ℓ hℓ => ?_⟩
  obtain ⟨CN, cN, εN, hCN, hcN, hεN, hN⟩ :=
    hneck r (hr.trans (min_le_left _ _)) ς hς T χ hχ ℓ hℓ
  obtain ⟨CA, cA, εA, hCA, hcA, hεA, hAerr⟩ :=
    haccess r (hr.trans (min_le_right _ _)) ς hς T χ hχ ℓ
  let c := min cN cA
  have hc : 0 < c := lt_min hcN hcA
  refine ⟨CN + CA, c, min εN εA, add_pos hCN hCA, hc, lt_min hεN hεA,
    fun ε hεsmall => ?_⟩
  let RN := flowResistance V ε (tubeCurrent r T χ ε) (neck V r)
  let RA := flowResistance V ε (tubeCurrent r T χ ε) (T.Ψ '' accessParameterSet T)
  let R := flowResistance V ε (tubeCurrent r T χ ε) univ
  let K := capacityLeading ℓ ε
  let q := Real.exp (-c / ε)
  have hK : 0 < K := capacityLeading_pos ℓ ε
  have hq : 0 < q := Real.exp_pos _
  obtain ⟨hRN, hNerr⟩ := hN ε (hεsmall.trans (min_le_left _ _))
  have hAraw := hAerr ε (hεsmall.trans (min_le_right _ _))
  have hRA : RA ≠ ⊤ := by
    have hh : RA * ENNReal.ofReal K ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hAraw
    intro htop
    apply hh
    rw [htop, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hK).ne']
  have hsplit : R ≤ RN + RA := by
    let j := tubeCurrent r T χ ε
    let f := fun x => ENNReal.ofReal (Real.exp (V.U x / ε)) * ‖j x‖ₑ ^ 2
    have hcurrent := (tube_current_spec Tm r ς hς T χ hχ ε).2.2
    have hsupp : f.support ⊆ neck V r ∪ T.Ψ '' accessParameterSet T := by
      refine Function.support_subset_iff'.2 fun x hx => ?_
      suffices hzero : j x = 0 by simp only [f, hzero, eNorm_zero, zero_pow (by decide : 2 ≠ 0),
        mul_zero]
      by_cases hTube : x ∈ tubeImage T
      · obtain ⟨q, rfl⟩ := hTube
        have hs : q.val.1 ∈ neckI V r := by
          by_contra hs
          exact hx (Or.inr ⟨q, ⟨q.property, hs⟩, rfl⟩)
        have hy : q.val.2 ∉ neckY V r := by
          intro hy
          apply hx
          left
          change T.Ψ q.val ∈ neck V r
          rw [T.eq_saddleChart q ⟨subset_closure hs, subset_closure hy⟩]
          obtain ⟨_, _, hlong, htrans, _⟩ := saddleChart_coordinates V ς hς.1 q.val
          change saddleLongQuad V (saddleS V (saddleChart V ς q)) < 4 * (r : ℝ) ∧
            saddleTransQuad V (saddleY V (saddleChart V ς q)) < (r : ℝ)
          rw [hlong, htrans]
          exact ⟨hs, hy⟩
        have hχzero : χ q.val.2 = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hy (hχ.2.2.1 h))
        change tubeCurrent r T χ ε (T.Ψ q) = 0
        simp only [hcurrent.1 q, transverseFluxDensity, hχzero, zero_mul, zero_div, zero_smul]
      · exact hcurrent.2.1 x hTube
    change (ENNReal.ofReal (ε : ℝ))⁻¹ * (∫⁻ x in univ, f x) ≤
      (ENNReal.ofReal (ε : ℝ))⁻¹ * (∫⁻ x in neck V r, f x) +
        (ENNReal.ofReal (ε : ℝ))⁻¹ * (∫⁻ x in T.Ψ '' accessParameterSet T, f x)
    rw [Measure.restrict_univ, ← setLIntegral_eq_of_support_subset hsupp, ← mul_add]
    exact mul_le_mul_right (lintegral_union_le f _ _) _
  have hRT : R ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hRN, hRA⟩) hsplit
  have hmono : RN ≤ R := by
    dsimp only [RN, R, flowResistance]
    exact mul_le_mul_right (lintegral_mono_set (subset_univ _)) _
  have hlower : RN.toReal ≤ R.toReal := ENNReal.toReal_mono hRT hmono
  have hupper : R.toReal ≤ RN.toReal + RA.toReal := by
    have hh := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hRN, hRA⟩) hsplit
    rwa [ENNReal.toReal_add hRN hRA] at hh
  have hNexp : Real.exp (-cN / (ε : ℝ)) ≤ q := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg (min_le_left _ _)) ε.property.1.le)
  have hAexp : Real.exp (-cA / (ε : ℝ)) ≤ q := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg (min_le_right _ _)) ε.property.1.le)
  have hNb : |RN.toReal * K - 1| ≤ CN * q :=
    hNerr.trans (mul_le_mul_of_nonneg_left hNexp hCN.le)
  have hAb : RA.toReal * K ≤ CA * q := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hAraw
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK.le,
      ENNReal.toReal_ofReal (mul_nonneg hCA.le (Real.exp_pos _).le)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hAexp hCA.le)
  refine ⟨hRT, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hh := (abs_le.mp hNb).1
    have hh' := mul_le_mul_of_nonneg_right hlower hK.le
    have hpos : 0 ≤ CA * q := mul_nonneg hCA.le hq.le
    linarith only [hh, hh', hpos]
  · have hh := (abs_le.mp hNb).2
    have hh' := mul_le_mul_of_nonneg_right hupper hK.le
    nlinarith only [hh, hh', hAb]

end EyringKramer.Quartic

end
