/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.ExactScale
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# The exponentially small difference between the two neck intervals

Changing the fixed neck interval affects the exact longitudinal integral only
by an exponentially small relative error as the noise tends to zero.
-/

public noncomputable section

open MeasureTheory Set

namespace EyringKramer.Quartic

/-- Enlarging the exact longitudinal integral from the inner interval to the full neck
changes it by an exponentially small relative error. -/
theorem exact_neck_integral_relative (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) (r : {r : ℝ // IsNeckScale V r})
    (hr : (r : ℝ) ≤ 1 / 64) (ℓ : Ioo (0 : ℝ) (1 / 2))
    (hℓ : (ℓ : ℝ) = neckj V r) :
    ∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |(∫ s in neckI V r, Real.exp ((well s - 1 / 4) / ε)) /
          saddleIntegral ℓ ε - 1| ≤ C * Real.exp (-c / ε) := by
  have hL := (exact_saddle_data V hU hA).1
  have hrpos := r.property.pos
  have hjsq : (ℓ : ℝ) ^ 2 = (r : ℝ) / 8 := by
    rw [hℓ, neckj, hL, mul_one, Real.sq_sqrt (by positivity)]
  have hLs : neckL V r ^ 2 = 8 * (r : ℝ) := by
    rw [neckL, hL, div_one, Real.sq_sqrt (by positivity)]
  have hLpos : 0 < neckL V r := by rw [neckL, hL]; positivity
  have hI : neckI V r = Ioo (-neckL V r) (neckL V r) :=
    neckI_eq_Ioo V (saddleAxis_spec V).1 r
  let J := Ioo (-(ℓ : ℝ)) ℓ
  have hsub : J ⊆ neckI V r := by
    intro s hs
    change saddleLongQuad V s < 4 * (r : ℝ)
    have hs2 : s ^ 2 ≤ (ℓ : ℝ) ^ 2 := sq_le_sq' hs.1.le hs.2.le
    rw [saddleLongQuad, hL]
    nlinarith only [hs2, hjsq, hrpos]
  obtain ⟨η, hη, hmass⟩ := sqrt_div_saddleIntegral_le ℓ
  let c := (r : ℝ) / 64
  have hc : 0 < c := by dsimp only [c]; positivity
  obtain ⟨M, hM, hpoly⟩ := TauCeti.exists_rpow_mul_exp_neg_mul_le
    (show (0 : ℝ) ≤ 1 by norm_num) hc
  refine ⟨2 * M + 1, c, η, by positivity, hc, hη, fun ε hεsmall => ?_⟩
  let f : ℝ → ℝ := fun s => Real.exp ((well s - 1 / 4) / ε)
  let w := Real.exp (-((r : ℝ) / 32) / ε)
  have hf : Continuous f := by unfold f well; fun_prop
  have hfi : IntegrableOn f (neckI V r) := by
    rw [hI]
    exact (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have htail : (∫ s in neckI V r \ J, f s) ≤ w := by
    have hbound (s : ℝ) (hs : s ∈ neckI V r \ J) : f s ≤ w := by
      have hsI := hs.1
      rw [hI] at hsI
      have hs2 : s ^ 2 ≤ neckL V r ^ 2 := sq_le_sq' hsI.1.le hsI.2.le
      have hsone : s ^ 2 ≤ 1 := by linarith only [hs2, hLs, hr]
      have hout : (ℓ : ℝ) ≤ |s| := by
        apply not_lt.mp
        simpa only [J, abs_lt, mem_Ioo] using hs.2
      have hsq : (ℓ : ℝ) ^ 2 ≤ s ^ 2 := by
        simpa only [sq_abs] using
          (sq_le_sq₀ ℓ.property.1.le (abs_nonneg s)).2 hout
      have hprod := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hsone)
      have hphase : well s - 1 / 4 ≤ -((r : ℝ) / 32) := by
        unfold well
        nlinarith only [hprod, hsq, hjsq]
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hphase ε.property.1.le)
    have hconst : IntegrableOn (fun _ : ℝ => w) (neckI V r) := by
      rw [hI]
      exact (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ioo_subset_Icc_self
    calc
      _ ≤ ∫ s in neckI V r \ J, w :=
        setIntegral_mono_on (hfi.mono_set sdiff_subset) (hconst.mono_set sdiff_subset)
          ((hI ▸ measurableSet_Ioo).diff measurableSet_Ioo) hbound
      _ ≤ ∫ s in neckI V r, w := setIntegral_mono_set hconst
        (ae_of_all _ fun _ => (Real.exp_pos _).le) (ae_of_all _ sdiff_subset)
      _ = (2 * neckL V r) * w := by
        rw [hI, ← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (neg_le_self hLpos.le)]
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        ring
      _ ≤ w := by
        have hlength : 2 * neckL V r ≤ 1 := by nlinarith only [hLs, hr]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hlength (Real.exp_pos _).le
  have hε := ε.property.1
  have hJ := (exact_profile_spec ℓ ε).1
  have hroot : 0 < Real.sqrt (2 * Real.pi * (ε : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hε)
  have hrootge := noise_le_sqrt_two_pi_mul ε
  have hinv : 1 / saddleIntegral ℓ ε ≤ 2 / (ε : ℝ) := by
    have hh := (div_le_iff₀ hJ).mp (hmass ε hεsmall)
    have hεJ : (ε : ℝ) ≤ 2 * saddleIntegral ℓ ε := hrootge.trans hh
    exact (div_le_div_iff₀ hJ hε).2 (by simpa only [one_mul] using hεJ)
  have hhalf : (1 / (ε : ℝ)) * Real.exp (-c / ε) ≤ M := by
    simpa only [Real.rpow_one, neg_mul, ← div_eq_mul_inv, one_div, neg_div] using
      hpoly ((ε : ℝ)⁻¹) (inv_nonneg.mpr hε.le)
  have hsplit : (∫ s in neckI V r, f s) - saddleIntegral ℓ ε =
      ∫ s in neckI V r \ J, f s := (setIntegral_sdiff measurableSet_Ioo hfi hsub).symm
  have hnonneg : 0 ≤ ∫ s in neckI V r \ J, f s :=
    integral_nonneg fun _ => (Real.exp_pos _).le
  have hw : w = Real.exp (-c / (ε : ℝ)) * Real.exp (-c / (ε : ℝ)) := by
    dsimp only [w]
    rw [← Real.exp_add]
    congr 1
    dsimp only [c]
    ring
  rw [show (∫ s in neckI V r, Real.exp ((well s - 1 / 4) / ε)) /
      saddleIntegral ℓ ε - 1 = ((∫ s in neckI V r, f s) - saddleIntegral ℓ ε) /
        saddleIntegral ℓ ε by rw [sub_div, div_self hJ.ne'],
    hsplit, abs_of_nonneg (div_nonneg hnonneg hJ.le)]
  calc
    _ ≤ w / saddleIntegral ℓ ε := div_le_div_of_nonneg_right htail hJ.le
    _ = (1 / saddleIntegral ℓ ε) * w := by ring
    _ ≤ (2 / (ε : ℝ)) * w := mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
    _ = 2 * ((1 / (ε : ℝ)) * Real.exp (-c / ε)) * Real.exp (-c / ε) := by
      rw [hw]
      ring
    _ ≤ 2 * M * Real.exp (-c / ε) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le

end EyringKramer.Quartic

end
