/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.ExactCoordinates
public import EyringKramer.Examples.Quartic.ExactProfile
import EyringKramer.Capacity.TransverseCutoff
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import TauCeti.Analysis.InnerProductSpace.LinearIsometry

/-!
# Exact longitudinal energy for the quartic competitor

The exact-profile energy factors into a longitudinal integral and a transverse
Gaussian integral, with exponentially small truncation error.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer.Quartic

/-- The specified exact longitudinal field is measurable. -/
theorem measurable_exact_longitudinalField {d : ℕ} {V : EKPotential d}
    (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsTransverseCutoff V r χ)
    (ℓ : Ioo (0 : ℝ) (1 / 2)) (ε : Ioc (0 : ℝ) 1) :
    Measurable (longitudinalField r ς χ ℓ ε) := by
  have hS := continuous_saddleS V
  have hneck : MeasurableSet (neck V r) := (isOpen_neck V r).measurableSet
  have hf₁ : Continuous (fun s : ℝ => Real.exp ((well s - 1 / 4) / ε)) := by
    unfold well
    fun_prop
  have hslope : Measurable (slope ℓ ε) :=
    (hf₁.neg.div_const _).measurable.indicator measurableSet_Ioo
  have hcut : Continuous (liftedCutoff V χ) :=
    hχ.1.continuous.comp (((ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto).continuous.comp
      (continuous_id.sub continuous_const))
  exact
    ((hcut.measurable.mul (hslope.comp ((continuous_const.mul hS).measurable))).smul
      measurable_const).indicator hneck

/-- The longitudinal energy factors into the exact longitudinal integral and a Gaussian
transverse integral. No Taylor remainder occurs. -/
theorem exact_longitudinal_energy_eq (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) (r : {r : ℝ // IsNeckScale V r})
    (ς : ℝ) (hς : ς = 1 ∨ ς = -1)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsTransverseCutoff V r χ)
    (ℓ : Ioo (0 : ℝ) (1 / 2)) (hℓ : (ℓ : ℝ) = neckj V r)
    (ε : Ioc (0 : ℝ) 1) :
    energy V ε (longitudinalField r ς χ ℓ ε) =
      ENNReal.ofReal (capacityLeading ℓ ε *
        ((∫ y in neckY V r, χ y ^ 2 * Real.exp (-saddleTransQuad V y / ε)) /
          Real.sqrt (2 * Real.pi * ε))) := by
  let Y := (ℝ ∙ saddleAxis V)ᗮ
  have he := (saddleAxis_spec V).2.1
  let A := (LinearIsometryEquiv.withLpProdCongr 2
    (if ς = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ)
    (LinearIsometryEquiv.refl ℝ Y)).trans
      (TauCeti.lineOrthogonalIsometry (saddleAxis V) he)
  have hchart (q : ℝ × Y) :
      saddleChart V ς q = V.z + A (WithLp.toLp 2 q) := by
    rcases q with ⟨s, y⟩
    rcases hς with rfl | rfl
    · simp [A, Y, saddleChart, add_assoc]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [A, Y, saddleChart, hne, add_assoc]
  have hpres : MeasurePreserving (saddleChart V ς) volume volume := by
    have heq : saddleChart V ς = (fun x => V.z + x) ∘ A ∘ WithLp.toLp 2 := funext hchart
    rw [heq]
    exact (measurePreserving_add_left (volume : Measure (EuclideanSpace ℝ (Fin 2))) V.z).comp
      (A.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ Y))
  let D := Ioo (-(ℓ : ℝ)) ℓ ×ˢ neckY V r
  let f₁ : ℝ → ℝ := fun s => Real.exp ((well s - 1 / 4) / ε)
  let f₂ : Y → ℝ := fun y => χ y ^ 2 * Real.exp (-saddleTransQuad V y / ε)
  let f : ℝ × Y → ℝ := fun q => f₁ q.1 * f₂ q.2
  let k := Real.exp (-1 / (4 * (ε : ℝ))) / saddleIntegral ℓ ε ^ 2
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hroot : 0 < Real.sqrt (2 * Real.pi * (ε : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) ε.property.1)
  have hJ := (exact_profile_spec ℓ ε).1
  have hf₁ : Continuous f₁ := by unfold f₁ well; fun_prop
  have hG : Continuous (fun y : Y => saddleTransQuad V y) :=
    (continuous_saddleTransQuad V).comp continuous_subtypeVal
  have hf₂ : Continuous f₂ := (hχ.1.continuous.pow 2).mul (hG.neg.div_const _).rexp
  have hf₂c : HasCompactSupport f₂ := by
    have hh : HasCompactSupport (fun y : Y => χ y * (χ y *
        Real.exp (-saddleTransQuad V y / ε))) := hχ.2.1.mul_right
    simpa only [f₂, pow_two, mul_assoc] using hh
  have hfi : IntegrableOn f D := by
    have h₁ : IntegrableOn f₁ (Ioo (-(ℓ : ℝ)) ℓ) :=
      (hf₁.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have h₂ : IntegrableOn f₂ (neckY V r) :=
      (hf₂.integrable_of_hasCompactSupport hf₂c).integrableOn
    simpa only [IntegrableOn, D, f, Measure.volume_eq_prod, Measure.prod_restrict] using
      h₁.mul_prod h₂
  have hfn (q : ℝ × Y) : 0 ≤ f q := by dsimp only [f, f₁, f₂]; positivity
  have hg (q : ℝ × Y) :
      ENNReal.ofReal (gibbsDensity V ε (saddleChart V ς q)) *
          ‖longitudinalField r ς χ ℓ ε (saddleChart V ς q)‖ₑ ^ 2 =
        D.indicator (fun t => ENNReal.ofReal (k * f t)) q := by
    obtain ⟨_, hs, hlong, hy, hproj⟩ := saddleChart_coordinates V ς hς q
    have habs : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
    have haxis : ‖ς • saddleAxis V‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, habs, he, mul_one]
    by_cases hq : q ∈ D
    · have hj : q.1 ∈ Ioo (-(ℓ : ℝ)) ℓ := hq.1
      have hyq : q.2 ∈ neckY V r := hq.2
      have hquad : saddleLongQuad V q.1 < (r : ℝ) / 16 := by
        change q.1 ∈ neckJ V r
        rw [neckJ_eq_Ioo V (saddleAxis_spec V).1, ← hℓ]
        exact hj
      have hneck : saddleChart V ς q ∈ neck V r := by
        change saddleLongQuad V (saddleS V (saddleChart V ς q)) < 4 * (r : ℝ) ∧
          saddleTransQuad V (saddleY V (saddleChart V ς q)) < r
        rw [hlong, hy]
        exact ⟨by linarith only [hquad, r.property.pos], hyq⟩
      simp only [Set.indicator_of_mem hq, longitudinalField, Set.indicator_of_mem hneck,
        liftedCutoff, hproj, hs, slope, Set.indicator_of_mem hj]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) _,
        ← ENNReal.ofReal_mul (gibbsDensity_pos V ε _).le, norm_smul, haxis, mul_one,
        Real.norm_eq_abs, sq_abs]
      congr 1
      dsimp only [gibbsDensity, k, f, f₁, f₂]
      rw [exact_chart_potential V hU hA ς hς]
      rw [mul_pow, div_pow, neg_sq, ← Real.exp_natCast_mul]
      push_cast
      have hphase : -(well q.1 + saddleTransQuad V q.2) / (ε : ℝ) +
          2 * ((well q.1 - 1 / 4) / ε) =
          -1 / (4 * ε) + (well q.1 - 1 / 4) / ε + -saddleTransQuad V q.2 / ε := by ring
      calc
        _ = χ q.2 ^ 2 * Real.exp (-(well q.1 + saddleTransQuad V q.2) / (ε : ℝ) +
            2 * ((well q.1 - 1 / 4) / ε)) / saddleIntegral ℓ ε ^ 2 := by
          rw [Real.exp_add]
          ring
        _ = _ := by rw [hphase, Real.exp_add, Real.exp_add]; ring
    · rw [Set.indicator_of_notMem hq]
      by_cases hneck : saddleChart V ς q ∈ neck V r
      · have hy' : q.2 ∈ neckY V r := by
          change saddleTransQuad V (q.2 : EuclideanSpace ℝ (Fin 2)) < r
          rw [← hy]
          exact hneck.2
        have hj : q.1 ∉ Ioo (-(ℓ : ℝ)) ℓ := fun hs' => hq ⟨hs', hy'⟩
        simp only [longitudinalField, Set.indicator_of_mem hneck, hs, slope,
          Set.indicator_of_notMem hj, mul_zero, zero_smul, eNorm_zero,
          zero_pow (by decide : 2 ≠ 0), mul_zero]
      · simp only [longitudinalField, Set.indicator_of_notMem hneck, eNorm_zero,
          zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hDc : MeasurableSet D := measurableSet_Ioo.prod
    (isOpen_lt hG continuous_const).measurableSet
  have hfield := measurable_exact_longitudinalField r ς χ hχ ℓ ε
  have hnorm : Measurable (fun x => ‖longitudinalField r ς χ ℓ ε x‖ₑ ^ 2) :=
    hfield.eNorm.pow_const _
  have hρ : Measurable (fun x => ENNReal.ofReal (gibbsDensity V ε x)) :=
    ENNReal.measurable_ofReal.comp (continuous_gibbsDensity V ε).measurable
  have hmeas := hρ.fun_mul hnorm
  rw [energy, gibbs_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ hρ hnorm]
  simp only [Pi.mul_apply]
  rw [← hpres.lintegral_comp hmeas]
  simp_rw [hg]
  rw [lintegral_indicator hDc, ← ofReal_integral_eq_lintegral_ofReal (hfi.const_mul k)
    (ae_of_all _ fun q => mul_nonneg hk (hfn q)), ← ENNReal.ofReal_mul ε.property.1.le,
    integral_const_mul]
  have hint : (∫ q in D, f q) = saddleIntegral ℓ ε * ∫ y in neckY V r, f₂ y := by
    exact setIntegral_prod_mul f₁ f₂ (Ioo (-(ℓ : ℝ)) ℓ) (neckY V r)
  rw [hint]
  congr 1
  dsimp only [capacityLeading, k, f₂]
  have hroot' : Real.sqrt ((ε : ℝ) * 2 * Real.pi) ≠ 0 := by
    apply (Real.sqrt_pos.mpr (mul_pos (mul_pos ε.property.1 two_pos) Real.pi_pos)).ne'
  field_simp [hJ.ne', hroot.ne', hroot']

/-- The longitudinal energy has only the exponentially small transverse truncation error. -/
theorem exact_longitudinal_energy_relative (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) (Tm : Terminals V) (r : {r : ℝ // IsNeckScale V r})
    (ς : ℝ) (hς : ς = 1 ∨ ς = -1)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsTransverseCutoff V r χ)
    (ℓ : Ioo (0 : ℝ) (1 / 2)) (hℓ : (ℓ : ℝ) = neckj V r) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ ε : Ioc (0 : ℝ) 1,
      energy V ε (longitudinalField r ς χ ℓ ε) ≠ ⊤ ∧
        |(energy V ε (longitudinalField r ς χ ℓ ε)).toReal /
          capacityLeading ℓ ε - 1| ≤ C * Real.exp (-c / ε) := by
  obtain ⟨_, C, c, hc, hcut⟩ := (exists_transverse_cutoff V r).2 χ hχ
  refine ⟨|C| + 1, c, by positivity, hc, fun ε => ?_⟩
  have heq := exact_longitudinal_energy_eq V hU hA r ς hς χ hχ ℓ hℓ ε
  refine ⟨heq ▸ ENNReal.ofReal_ne_top, ?_⟩
  have hroot : 0 < Real.sqrt (2 * Real.pi * (ε : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) ε.property.1)
  have hL := capacityLeading_pos ℓ ε
  have hn : 0 ≤ capacityLeading ℓ ε *
      ((∫ y in neckY V r, χ y ^ 2 * Real.exp (-saddleTransQuad V y / ε)) /
        Real.sqrt (2 * Real.pi * ε)) := by
    exact mul_nonneg hL.le (div_nonneg (integral_nonneg fun _ => by positivity) hroot.le)
  rw [heq, ENNReal.toReal_ofReal hn, mul_div_cancel_left₀ _ hL.ne']
  have h := (hcut ε).1 2 le_rfl
  rw [(exact_saddle_normalizations V hU hA Tm ε).2.1] at h
  exact h.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) (Real.exp_pos _).le)

/-- The exact longitudinal field has finite weighted square norm. -/
theorem exact_longitudinal_memLp (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) (r : {r : ℝ // IsNeckScale V r})
    (ς : ℝ) (hς : ς = 1 ∨ ς = -1)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsTransverseCutoff V r χ)
    (ℓ : Ioo (0 : ℝ) (1 / 2)) (hℓ : (ℓ : ℝ) = neckj V r)
    (ε : Ioc (0 : ℝ) 1) : MemLp (longitudinalField r ς χ ℓ ε) 2 (gibbs V ε) := by
  have hm := (measurable_exact_longitudinalField r ς χ hχ ℓ ε).aestronglyMeasurable
    (μ := gibbs V ε)
  have h : energy V ε (longitudinalField r ς χ ℓ ε) < ∞ := by
    rw [exact_longitudinal_energy_eq V hU hA r ς hς χ hχ ℓ hℓ ε]
    exact ENNReal.ofReal_lt_top
  exact memLp_two_of_energy_lt_top hm h

end EyringKramer.Quartic

end
