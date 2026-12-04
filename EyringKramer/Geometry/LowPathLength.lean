/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Geometry.Integrals
public import EyringKramer.Passage.NeckScale
import EyringKramer.Frozen.Thm.SaddleAxisSpec
import EyringKramer.GaussianIntegration.Integration
import EyringKramer.GaussianIntegration.Envelopes
import EyringKramer.GaussianIntegration.Moments
import EyringKramer.Geometry.AxisGaussian
import EyringKramer.Geometry.CommonNeck
import EyringKramer.Geometry.LowPaths
import EyringKramer.Geometry.TubeAxisCalculus
import EyringKramer.Lib.Calculus.SmoothTaylor
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The envelope lower bound for low paths

Bounds the weighted length of a low path by its longitudinal envelope integral
and compares that integral with the saddle Gaussian mass.
-/

public section

open MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

private theorem longitudinalEnvelope_gaussian_lower (V : EKPotential d) (C : ℝ) :
    ∃ r₁ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₁ →
      ∃ K : ℝ, ∀ ε : Ioc (0 : ℝ) 1,
        saddleI V ε * (1 - K * ε) ≤
          ∫ s in neckJ V r, Real.exp (longitudinalEnvelope V C s / ε) := by
  classical
  have hlam := (saddleAxis_spec V).1
  let F : QuadraticForm ℝ ℝ := (saddleLam V / 2) • QuadraticMap.sq
  have hF (s : ℝ) : F s = saddleLongQuad V s := by
    simp only [F, smul_apply, QuadraticMap.sq_apply, smul_eq_mul, saddleLongQuad, pow_two]
  have hFpos : F.PosDef := by
    intro s hs
    rw [hF, saddleLongQuad]
    exact mul_pos (half_pos hlam) (sq_pos_of_ne_zero hs)
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (saddleAxis V)
  let P : ℝ [×3]→L[ℝ] ℝ :=
    ((6 : ℝ)⁻¹ • iteratedFDeriv ℝ 3 V.U V.z).compContinuousLinearMap (fun _ => L)
  have hP (s : ℝ) : P (fun _ => s) = saddleLongCubic V s := by
    rw [saddleLongCubic, eval_jet]
    norm_num [P, L, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      Nat.factorial, div_eq_inv_mul]
  obtain ⟨D, hD, _, henvelopes⟩ :=
    gaussian_integration_envelopes volume F hFpos P C
  obtain ⟨η, hη, hηD⟩ := Metric.mem_nhds_iff.mp hD.mem_nhds
  -- Use the general Gaussian theorem on the actual neck to control its fixed tail.
  obtain ⟨ρ, hρ, hgauss⟩ := gaussian_integration volume F hFpos
  let β := min η (ρ 0 0)
  have hβ : 0 < β := lt_min hη (hρ 0 0)
  have hscale : 0 < 8 * saddleLam V := mul_pos (by norm_num) hlam
  refine ⟨β ^ 2 * (8 * saddleLam V), by positivity, fun r hr => ?_⟩
  have hj : 0 < neckj V r := Real.sqrt_pos.mpr (div_pos r.property.pos hscale)
  have hJball : neckJ V r = Metric.ball 0 (neckj V r) := by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact neckJ_eq_Ioo V hlam r
  have hJ : IsGaussianDomain (neckJ V r) := hJball ▸ isGaussianDomain_ball hj
  have hjβ : neckj V r ≤ β :=
    Real.sqrt_le_iff.mpr ⟨hβ.le, (div_le_iff₀ hscale).mpr hr⟩
  have hJD : neckJ V r ⊆ D :=
    (hJball ▸ Metric.ball_subset_ball (hjβ.trans (min_le_left _ _))).trans hηD
  have hJρ : neckJ V r ⊆ Metric.ball 0 (ρ 0 0) :=
    hJball ▸ Metric.ball_subset_ball (hjβ.trans (min_le_right _ _))
  obtain ⟨Kt, c, hc, htail⟩ := (hgauss (neckJ V r) hJ).1
  let χ : ℝ → ℝ := (neckJ V r).indicator (fun _ => 1)
  have hχ : IsGaussianCutoff χ := hJ.isGaussianCutoff_indicator
  obtain ⟨Km, hratio⟩ := (henvelopes χ hχ).1
  have hg (ε : ℝ) (hε : 0 < ε) :
      Integrable (fun s : ℝ => Real.exp (-F s / ε)) := by
    convert integrable_exp_neg_mul_sq (div_pos (half_pos hlam) hε) using 1
    ext s
    rw [hF, saddleLongQuad]
    congr 1
    ring
  obtain ⟨⟨m, hm, hmass⟩, -⟩ := gaussian_domain_moments volume F hFpos D hD
  refine ⟨|Km| + |Kt| / c, fun ε => ?_⟩
  have hε := ε.property.1
  have hε1 := ε.property.2
  let G := ∫ s in D, Real.exp (-F s / ε)
  let E := ∫ s in neckJ V r, Real.exp (longitudinalEnvelope V C s / ε)
  have hfull : (∫ s, Real.exp (-F s / ε)) = saddleI V ε := by
    rw [saddleI_eq]
    simp only [hF]
  have hGpos : 0 < G :=
    (mul_pos hm (Real.rpow_pos_of_pos hε _)).trans_le (hmass ε hε hε1)
  have hGle : G ≤ saddleI V ε := by
    rw [← hfull]
    exact setIntegral_le_integral (hg ε hε) (ae_of_all _ fun _ => Real.exp_nonneg _)
  have hE : |E / G - 1| ≤ Km * ε := by
    have h := (hratio (-1) (Or.inr rfl)).1 1 (Or.inl rfl) ε hε hε1
    have hw (s : ℝ) : Real.exp (-F s / ε) *
        Real.exp ((P (fun _ => s) + (-1) * C * ‖s‖ ^ 4) / ε) =
          Real.exp (longitudinalEnvelope V C s / ε) := by
      rw [← Real.exp_add, ← add_div, hF, hP, Real.norm_eq_abs,
        ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ s ^ 4)]
      congr 2
      unfold longitudinalEnvelope
      ring
    have hrestrict : (∫ s in D, χ s * Real.exp (-F s / ε) *
        Real.exp ((P (fun _ => s) + (-1) * C * ‖s‖ ^ 4) / ε)) = E := by
      calc
        _ = ∫ s in D, (neckJ V r).indicator
            (fun s => Real.exp (longitudinalEnvelope V C s / ε)) s := by
          apply setIntegral_congr_fun hD.measurableSet
          intro s _
          by_cases hs : s ∈ neckJ V r <;>
            simp only [χ, indicator, hs, ite_true, ite_false, one_mul, zero_mul, hw]
        _ = _ := by
          rw [setIntegral_indicator hJ.measurableSet, inter_eq_right.mpr hJD]
    simp only [one_mul] at h
    rw [hrestrict] at h
    exact h
  have hmean : G - E ≤ |Km| * ε * G := by
    have h := (neg_le_abs (E / G - 1)).trans
      (hE.trans (mul_le_mul_of_nonneg_right (le_abs_self Km) hε.le))
    have h' : -E / G ≤ |Km| * (ε : ℝ) - 1 := by
      rw [neg_div]
      linarith only [h]
    have hm' := (div_le_iff₀ hGpos).mp h'
    linarith only [hm']
  -- The fixed tail loses at most another term of order ε.
  have hexp : Real.exp (-c / ε) ≤ ε / c := exp_neg_div_le_div hc hε
  have hcut : saddleI V ε - G ≤ |Kt| / c * ε * saddleI V ε := by
    have h := htail 0 0 hJρ ε hε hε1
    rw [hfull, ← abs_sub_comm] at h
    have hJG : (∫ s in neckJ V r, Real.exp (-F s / ε)) ≤ G :=
      setIntegral_mono_set (hg ε hε).integrableOn
        (ae_of_all _ fun _ => Real.exp_nonneg _) hJD.eventuallySubset
    calc
      _ ≤ saddleI V ε - ∫ s in neckJ V r, Real.exp (-F s / ε) := sub_le_sub_left hJG _
      _ ≤ |saddleI V ε - ∫ s in neckJ V r, Real.exp (-F s / ε)| := le_abs_self _
      _ ≤ Kt * Real.exp (-c / ε) * saddleI V ε := h
      _ ≤ |Kt| * (ε / c) * saddleI V ε := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (le_abs_self _) hexp (Real.exp_nonneg _) (abs_nonneg _))
          (hGpos.le.trans hGle)
      _ = _ := by ring
  change saddleI V ε * (1 - (|Km| + |Kt| / c) * ε) ≤ E
  have hmean' := hmean.trans (mul_le_mul_of_nonneg_left hGle (by positivity))
  linarith only [hcut, hmean']

private theorem longitudinalEnvelope_le_crossing_length {V : EKPotential d}
    {C r ς a b : ℝ} (hC : Continuous (longitudinalEnvelope V C)) (hr : 0 < r)
    (hς : ς = 1 ∨ ς = -1) (ε : Ioc (0 : ℝ) 1) {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hab : a ≤ b) (hγ : AbsolutelyContinuousOnInterval γ a b)
    (ha : ς * saddleS V (γ a) = -neckj V r) (hb : ς * saddleS V (γ b) = neckj V r)
    (hU : ∀ t ∈ Icc a b, V.U V.z + longitudinalEnvelope V C (saddleS V (γ t)) ≤ V.U (γ t)) :
    ENNReal.ofReal (Real.exp (V.U V.z / ε) *
      (∫ s in neckJ V r, Real.exp (longitudinalEnvelope V C s / ε))) ≤
        pathWeightedLength V ε γ a b := by
  obtain ⟨hlam, he, -⟩ := saddleAxis_spec V
  have hj : 0 < neckj V r := Real.sqrt_pos.mpr (div_pos hr (by positivity))
  have hjle : -neckj V r ≤ neckj V r := (neg_lt_self hj).le
  let w : ℝ → ℝ := fun s => Real.exp ((V.U V.z + longitudinalEnvelope V C s) / ε)
  have hw : Continuous w := ((continuous_const.add hC).div_const _).rexp
  -- The primitive records the net crossing even when the path backtracks.
  let A : ℝ → ℝ := fun s => ∫ u in (-neckj V r)..s, w u
  have hA (s : ℝ) : HasDerivAt A (w s) s :=
    (hw.integral_hasStrictDerivAt (-neckj V r) s).hasDerivAt
  have hAderiv : deriv A = w := funext fun s => (hA s).deriv
  have hAC1 : ContDiff ℝ 1 A :=
    contDiff_one_iff_deriv.mpr ⟨fun s => (hA s).differentiableAt, hAderiv.symm ▸ hw⟩
  let L := innerSL ℝ (saddleAxis V)
  have hS (x : EuclideanSpace ℝ (Fin d)) : HasFDerivAt (saddleS V) L x :=
    L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const V.z)
  let φ := A ∘ saddleS V
  have hφ : ContDiff ℝ 1 φ := hAC1.comp (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have hderiv (x v : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ φ x v = w (saddleS V x) * ⟪saddleAxis V, v⟫ := by
    rw [((hA (saddleS V x)).hasFDerivAt.comp x (hS x)).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, L, innerSL_apply_apply, mul_comm]
  have hV : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt γ (deriv γ t) t := by
    filter_upwards [hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht ht'
    exact (ht (uIoc_subset_uIcc ht')).hasDerivAt
  have hFTC := hγ.integral_fderiv_apply_eq_sub hV hφ
  have hiφ : IntervalIntegrable (fun t => fderiv ℝ φ (γ t) (deriv γ t)) volume a b := by
    have hcomp := hγ.comp_of_contDiffAt (φ := φ) fun _ _ => hφ.contDiffAt
    apply hcomp.intervalIntegrable_of_ae_hasDerivAt
    filter_upwards [hV] with t ht ht'
    exact (hφ.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t (ht ht')
  have hcross : |φ (γ b) - φ (γ a)| = ∫ s in (-neckj V r)..neckj V r, w s := by
    have hnonneg : 0 ≤ ∫ s in (-neckj V r)..neckj V r, w s :=
      intervalIntegral.integral_nonneg hjle fun _ _ => Real.exp_nonneg _
    change |A (saddleS V (γ b)) - A (saddleS V (γ a))| = _
    rcases hς with rfl | rfl
    · simp only [one_mul] at ha hb
      rw [ha, hb]
      simp only [A, intervalIntegral.integral_same, sub_zero, abs_of_nonneg hnonneg]
    · simp only [neg_one_mul, neg_eq_iff_eq_neg, neg_neg] at ha hb
      rw [ha, hb]
      simp only [A, intervalIntegral.integral_same, zero_sub, abs_neg, abs_of_nonneg hnonneg]
  have hJ : (∫ s in (-neckj V r)..neckj V r, w s) =
      Real.exp (V.U V.z / ε) *
        (∫ s in neckJ V r, Real.exp (longitudinalEnvelope V C s / ε)) := by
    rw [neckJ_eq_Ioo V hlam, intervalIntegral.integral_of_le hjle, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    simp only [w, add_div, Real.exp_add]
  let W : ℝ → ℝ := fun t => Real.exp (V.U (γ t) / ε)
  let g : ℝ → ℝ := fun t => W t * ‖deriv γ t‖
  have hW : ContinuousOn W (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact ((V.isEKPotential.smooth.continuous.comp_continuousOn hγ.continuousOn).div_const _).rexp
  have hg : IntegrableOn g (Icc a b) := by
    have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
      hγ.intervalIntegrable_deriv_of_finiteDimensional.norm
    simpa only [g, mul_comm] using hi.mul_continuousOn hW isCompact_Icc
  have hgi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg
  rw [pathWeightedLength_eq_ofReal_intervalIntegral V ε γ hab hgi, ← hJ, ← hcross, ← hFTC]
  apply ENNReal.ofReal_le_ofReal
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  apply intervalIntegral.integral_mono_on hab
    (by simpa only [Real.norm_eq_abs] using hiφ.norm) hgi
  intro t ht
  rw [hderiv, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
  have hproj := abs_real_inner_le_norm (saddleAxis V) (deriv γ t)
  rw [he, one_mul] at hproj
  exact mul_le_mul (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (hU _ ht)
    ε.property.1.le)) hproj (abs_nonneg _) (Real.exp_nonneg _)

/-- A low joining path pays the longitudinal envelope on its central crossing. The envelope
integral has a uniform relative Gaussian lower bound at each fixed neck. -/
theorem low_path_envelope_integral_lower {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∀ ς : ℝ, IsWellAOrientation V ς →
      ∀ p : ℝ → ℝ, IsNeckProfile (neckj V r) p →
      ∀ Z : Separator V Tm r ς p, ∀ δ : ℝ, 0 < δ →
      δ < min Z.δs (103 * (r : ℝ) / 128) →
      ∃ K ε₀ : ℝ, 0 < ε₀ ∧
        (∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          ENNReal.ofReal ((Real.exp (V.U V.z / ε) * saddleI V ε) * (1 - K * ε)) ≤
            ENNReal.ofReal (Real.exp (V.U V.z / ε) *
              (∫ s in neckJ V r, Real.exp (longitudinalEnvelope V C s / ε)))) ∧
        ∀ γ : ℝ → EuclideanSpace ℝ (Fin d),
          IsPiecewiseC1 γ → γ 0 ∈ Tm.A → γ 1 ∈ Tm.B →
          (∀ t ∈ Icc (0 : ℝ) 1, V.U (γ t) < V.U V.z + δ) →
          ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
            ς * saddleS V (γ a) = -neckj V r ∧ ς * saddleS V (γ b) = neckj V r ∧
            (∀ t ∈ Icc a b, |saddleS V (γ t)| ≤ neckj V r ∧
              saddleTransQuad V (saddleY V (γ t)) < (r : ℝ)) ∧
            ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
              ENNReal.ofReal (Real.exp (V.U V.z / ε) *
                (∫ s in neckJ V r, Real.exp (longitudinalEnvelope V C s / ε))) ≤
                  pathWeightedLength V ε γ a b ∧
              pathWeightedLength V ε γ a b ≤ pathWeightedLength V ε γ 0 1 := by
  obtain ⟨C, hC, rₙ, hrₙ, hneck⟩ := exists_common_geometry_neck Tm
  obtain ⟨r₁, hr₁, hgauss⟩ := longitudinalEnvelope_gaussian_lower V C
  refine ⟨C, hC, min rₙ r₁, lt_min hrₙ hr₁, ?_⟩
  intro r hr ς hς p hp Z δ hδ hδsmall
  obtain ⟨_, _, hU, _, _, _⟩ :=
    hneck r ⟨r.property.pos, hr.trans (min_le_left _ _)⟩
  obtain ⟨K, hK⟩ := hgauss r (hr.trans (min_le_right _ _))
  refine ⟨K, 1, one_pos, fun ε _ => ?_, fun γ hγ hA hB hlow => ?_⟩
  · rw [mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hK ε) (Real.exp_nonneg _))
  obtain ⟨a, b, ha, hab, hb, hsa, hsb, hcentral, -, -, -⟩ :=
    low_path_has_central_crossing Tm r ς hς p hp Z δ hδ hδsmall γ hγ hA hB hlow
  have hγAC := hγ.absolutelyContinuousOnInterval
  have hγab : AbsolutelyContinuousOnInterval γ a b := by
    apply hγAC.mono
    rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]
    exact Icc_subset_Icc ha hb
  have hCcont : Continuous (longitudinalEnvelope V C) := by
    unfold longitudinalEnvelope saddleLongQuad saddleLongCubic
    simp_rw [eval_jet]
    have hP : Continuous
        (fun s : ℝ => iteratedFDeriv ℝ 3 V.U V.z (fun _ => s • saddleAxis V)) :=
      (iteratedFDeriv ℝ 3 V.U V.z).cont.comp
        (continuous_pi fun _ => continuous_id.smul continuous_const)
    fun_prop
  refine ⟨a, b, ha, hab, hb, hsa, hsb, hcentral, fun ε _ => ⟨?_, ?_⟩⟩
  · refine longitudinalEnvelope_le_crossing_length hCcont r.property.pos hς.1 ε hab.le
      hγab hsa hsb fun t ht => (hU _ ⟨?_, (hcentral t ht).2⟩).1
    have hlam := (saddleAxis_spec V).1
    have hj2 : (neckj V r) ^ 2 = (r : ℝ) / (8 * saddleLam V) :=
      Real.sq_sqrt (div_nonneg r.property.pos.le (mul_nonneg (by norm_num) hlam.le))
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hcentral t ht).1 2
    rw [sq_abs, hj2] at hsq
    have hle := mul_le_mul_of_nonneg_left hsq (half_pos hlam).le
    change saddleLongQuad V (saddleS V (γ t)) < 4 * (r : ℝ)
    rw [saddleLongQuad]
    have heq : saddleLam V / 2 * ((r : ℝ) / (8 * saddleLam V)) = (r : ℝ) / 16 := by
      field_simp
      ring
    linarith only [hle, heq, r.property.pos]
  · exact lintegral_mono_set (Icc_subset_Icc ha hb)

end EyringKramer
