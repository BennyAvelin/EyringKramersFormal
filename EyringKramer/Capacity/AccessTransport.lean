/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import EyringKramer.Capacity.TubeCurrent
import EyringKramer.Capacity.AccessGaussian
import EyringKramer.Capacity.TubeCurrentMeasurable
import EyringKramer.Setting.SaddleTaylor
import EyringKramer.Lib.Calculus.ChangeOfVariables
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-! # Transport of the resistance through the access chart

The access chart transports the resistance and bounds it using its Jacobian and potential gap.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer

private abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev Transverse {d : ℕ} (V : EKPotential d) := (ℝ ∙ saddleAxis V)ᗮ
private abbrev Parameters {d : ℕ} (V : EKPotential d) := ℝ × Transverse V

/-- The coordinate map used in the definition of the tube determinant preserves volume. -/
private theorem exists_tubeCoordinateEquiv {d : ℕ} (V : EKPotential d) {ς : ℝ}
    (hς : ς = 1 ∨ ς = -1) :
    ∃ e : Ambient d ≃L[ℝ] Parameters V,
      (e : Ambient d →L[ℝ] Parameters V) = tubeCoordinateLinear V ς ∧
      MeasurePreserving e volume volume := by
  have he := (saddle_precision_posDef V).1.2.1
  have hne : ς ≠ 0 := by rcases hς with rfl | rfl <;> norm_num
  let A : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 ς hne)
  let B := TauCeti.orthogonalLineEquiv (saddleAxis V) he
  let e := (B.symm.trans (ContinuousLinearEquiv.prodComm ℝ (Transverse V) ℝ)).trans
    (A.prodCongr (ContinuousLinearEquiv.refl ℝ (Transverse V)))
  have hA : MeasurePreserving A volume volume := by
    rcases hς with h | h
    · convert MeasurePreserving.id (volume : Measure ℝ) using 1
      ext x
      change ς * x = x
      rw [h, one_mul]
    · convert Measure.measurePreserving_neg (volume : Measure ℝ) using 1
      ext x
      change ς * x = -x
      rw [h, neg_one_mul]
  have hB := (TauCeti.measurePreserving_orthogonalLineEquiv (saddleAxis V) he).symm
    B.toHomeomorph.toMeasurableEquiv
  refine ⟨e, ?_, ?_⟩
  · apply ContinuousLinearMap.ext
    intro x
    apply Prod.ext
    · change ς * (B.symm x).2 = ς * ⟪saddleAxis V, x⟫
      rw [TauCeti.orthogonalLineEquiv_symm_snd]
    · apply Subtype.ext
      change ((B.symm x).1 : Ambient d) =
        ((ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto x : Ambient d)
      rw [TauCeti.orthogonalLineEquiv_symm_fst,
        Submodule.coe_orthogonalProjectionOnto_orthogonal_singleton he]
  · exact (hA.prod (MeasurePreserving.id volume)).comp
      (Measure.measurePreserving_swap.comp hB)

private theorem tubeJacobian_pos {d : ℕ} {V : EKPotential d} {Tm : Terminals V}
    {r ς : ℝ} (T : AccessTube V Tm r ς)
    (e : Ambient d ≃L[ℝ] Parameters V)
    (he : (e : Ambient d →L[ℝ] Parameters V) = tubeCoordinateLinear V ς)
    {q : Parameters V}
    (hq : ∃ L : Parameters V ≃L[ℝ] Ambient d, HasFDerivAt T.Ψ
      (L : Parameters V →L[ℝ] Ambient d) q) : 0 < tubeJacobian T q := by
  obtain ⟨L, hL⟩ := hq
  rw [tubeJacobian, ← he, hL.fderiv]
  exact abs_pos.mpr (LinearEquiv.isUnit_det' (e.trans L).toLinearEquiv).ne_zero

private theorem tube_lintegral_image {d : ℕ} {V : EKPotential d} {Tm : Terminals V}
    {r ς : ℝ} (T : AccessTube V Tm r ς) (hς : ς = 1 ∨ ς = -1)
    (S : Set (Parameters V)) (hS : MeasurableSet S) (hSQ : S ⊆ tubeParameterSet T)
    (g : Ambient d → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x in T.Ψ '' S, g x) =
      ∫⁻ q in S, ENNReal.ofReal (tubeJacobian T q) * g (T.Ψ q) := by
  obtain ⟨e, he, hm⟩ := exists_tubeCoordinateEquiv V hς
  obtain ⟨W, hW, hQW, hsmooth, hinj, hder⟩ := T.exists_open_diffeo
  let F : Ambient d → Ambient d := T.Ψ ∘ e
  have himage : F '' (e ⁻¹' S) = T.Ψ '' S := by
    rw [Set.image_comp, Set.image_preimage_eq S e.surjective]
  have hFW : ContDiffOn ℝ 1 F (e ⁻¹' W) :=
    (hsmooth.of_le (by norm_num)).comp e.contDiff.contDiffOn (fun _ hx => hx)
  have hinjF : InjOn F (e ⁻¹' W) := fun _ hx _ hy hxy =>
    e.injective (hinj hx hy hxy)
  have hderF : ∀ x ∈ e ⁻¹' W, ∃ L : Ambient d ≃L[ℝ] Ambient d,
      HasFDerivAt F (L : Ambient d →L[ℝ] Ambient d) x := by
    intro x hx
    obtain ⟨L, hL⟩ := hder (e x) hx
    exact ⟨e.trans L, hL.comp x e.hasFDerivAt⟩
  have hK : MeasurableSet (e ⁻¹' S) := hS.preimage e.continuous.measurable
  have hCV := (diffeomorphism_change_of_variables (e ⁻¹' W) (e ⁻¹' S)
    (hW.preimage e.continuous) hK (fun _ hx => hQW (hSQ hx)) F hFW hinjF hderF).1 g hg
  calc
    _ = ∫⁻ x in e ⁻¹' S, ENNReal.ofReal
        |((fderiv ℝ T.Ψ (e x)).comp (e : Ambient d →L[ℝ] Parameters V)).det| *
          g (T.Ψ (e x)) := by
      rw [← himage, hCV]
      apply setLIntegral_congr_fun hK
      intro x hx
      dsimp only [F]
      obtain ⟨L, hL⟩ := hder (e x) (hQW (hSQ hx))
      rw [(hL.comp x e.hasFDerivAt).fderiv, hL.fderiv]
      rfl
    _ = _ := by
      simp only [he]
      exact hm.setLIntegral_comp_preimage_emb e.toHomeomorph.measurableEmbedding
        (fun q => ENNReal.ofReal (tubeJacobian T q) * g (T.Ψ q)) S

private theorem tube_resistance_coefficient_bound {d : ℕ} {V : EKPotential d}
    {Tm : Terminals V} {r ς : ℝ} (T : AccessTube V Tm r ς) (hς : ς = 1 ∨ ς = -1)
    (χ : Transverse V → ℝ) (hχ : IsTransverseCutoff V r χ) :
    ∃ M > 0, ∀ q ∈ Icc T.tMinus T.tPlus ×ˢ tsupport χ,
      ‖fderiv ℝ T.Ψ q (1, 0)‖ ^ 2 / tubeJacobian T q ≤ M := by
  obtain ⟨e, he, _⟩ := exists_tubeCoordinateEquiv V hς
  obtain ⟨W, hW, hQW, hsmooth, _, hder⟩ := T.exists_open_diffeo
  have hD := hsmooth.continuousOn_fderiv_of_isOpen hW (by norm_num)
  have hJ : ContinuousOn (tubeJacobian T) W :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hD.clm_comp continuousOn_const)).abs
  have hpos : ∀ q ∈ W, tubeJacobian T q ≠ 0 :=
    fun q hq => (tubeJacobian_pos T e he (hder q hq)).ne'
  have hratio : ContinuousOn
      (fun q => ‖fderiv ℝ T.Ψ q (1, 0)‖ ^ 2 / tubeJacobian T q) W :=
    ((hD.clm_apply continuousOn_const).norm.pow 2).div hJ hpos
  have hKW : Icc T.tMinus T.tPlus ×ˢ tsupport χ ⊆ W := by
    intro q hq
    exact hQW ⟨hq.1, subset_closure (hχ.2.2.1 hq.2)⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hχ.2.1).bddAbove_image (hratio.mono hKW)
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun q hq => ?_⟩
  exact (hM (mem_image_of_mem _ hq)).trans (le_max_left _ _)

/--
For an admissible orientation and transverse cutoff with square-integrable flux, bounded tube
Jacobians and the fixed access gap bound the access resistance by
`C / ε * exp ((V.U V.z - T.δa) / ε)` times the integral of the squared transverse flux over
`neckY V r`. The constant is positive and independent of `ε`.
-/
theorem access_resistance_transport_bound {d : ℕ} {V : EKPotential d}
    (Tm : Terminals V) (r : {r : ℝ // IsNeckScale V r})
    (ς : ℝ) (hς : IsWellAOrientation V ς) (T : AccessTube V Tm r ς)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (hχ : IsTransverseCutoff V r χ) :
    ∃ C > 0, ∀ ε : Ioc (0 : ℝ) 1,
      Integrable (fun y => (transverseFluxDensity V r χ ε y) ^ 2) →
      flowResistance V ε (tubeCurrent r T χ ε) (T.Ψ '' accessParameterSet T) ≤
        ENNReal.ofReal (C / (ε : ℝ) * Real.exp ((V.U V.z - T.δa) / ε) *
          (∫ y in neckY V r, (transverseFluxDensity V r χ ε y) ^ 2)) := by
  obtain ⟨M, hM, hbound⟩ := tube_resistance_coefficient_bound T hς.1 χ hχ
  have hL : 0 < neckL V r := Real.sqrt_pos.mpr
    (div_pos (mul_pos (by norm_num) r.property.pos) (saddle_precision_posDef V).1.1)
  have ht : T.tMinus < T.tPlus := T.tMinus_lt.trans ((neg_lt_self hL).trans T.lt_tPlus)
  refine ⟨M * (T.tPlus - T.tMinus), mul_pos hM (sub_pos.mpr ht), fun ε hi => ?_⟩
  let w := transverseFluxDensity V r χ ε
  let g : Ambient d → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (Real.exp (V.U x / ε)) * ‖tubeCurrent r T χ ε x‖ₑ ^ 2
  let B := M * Real.exp ((V.U V.z - T.δa) / ε)
  have hB : 0 ≤ B := mul_nonneg hM.le (Real.exp_pos _).le
  have hw : Continuous w := continuous_transverseFluxDensity r hχ ε
  have hA : MeasurableSet (accessParameterSet T) := by
    have hI : MeasurableSet (neckI V r) := by
      rw [neckI_eq_Ioo V (saddle_precision_posDef V).1.1]
      exact measurableSet_Ioo
    exact (measurableSet_Icc.prod isClosed_closure.measurableSet).inter
      (hI.preimage measurable_fst).compl
  have hcurrent := (tube_current_spec Tm r ς hς T χ hχ ε).2.2.1
  obtain ⟨e, he, _⟩ := exists_tubeCoordinateEquiv V hς.1
  obtain ⟨_, _, hQW, _, _, hder⟩ := T.exists_open_diffeo
  have hg : Measurable g :=
    (((V.isEKPotential.smooth.continuous.div_const _).rexp.measurable).ennreal_ofReal).mul
      ((measurable_tubeCurrent r T χ hχ ε).eNorm.pow_const 2)
  have hpoint : ∀ q ∈ accessParameterSet T,
      ENNReal.ofReal (tubeJacobian T q) * g (T.Ψ q) ≤
        ENNReal.ofReal (B * w q.2 ^ 2) := by
    intro q hq
    have hQ : q ∈ tubeParameterSet T := hq.1
    have hJ : 0 < tubeJacobian T q := tubeJacobian_pos T e he (hder q (hQW hQ))
    have hj := hcurrent ⟨q, hQ⟩
    change tubeCurrent r T χ ε (T.Ψ q) =
      (w q.2 / tubeJacobian T q) • fderiv ℝ T.Ψ q (1, 0) at hj
    have heq : ENNReal.ofReal (tubeJacobian T q) * g (T.Ψ q) =
        ENNReal.ofReal (Real.exp (V.U (T.Ψ q) / ε) * w q.2 ^ 2 *
          (‖fderiv ℝ T.Ψ q (1, 0)‖ ^ 2 / tubeJacobian T q)) := by
      dsimp only [g]
      rw [hj, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hJ.le]
      congr 1
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
      field_simp
    rw [heq]
    by_cases hχq : q.2 ∈ tsupport χ
    · have hcoeff := hbound q ⟨hQ.1, hχq⟩
      have hpot := T.access q.1 hQ.1 (by
        rw [← neckI_eq_Ioo V (saddle_precision_posDef V).1.1]
        exact hq.2) q.2 hQ.2
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ Real.exp (V.U (T.Ψ q) / ε) * w q.2 ^ 2 * M :=
          mul_le_mul_of_nonneg_left hcoeff (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        _ ≤ B * w q.2 ^ 2 := by
          dsimp only [B]
          have hexp := Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right hpot ε.property.1.le)
          nlinarith only [mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp hM.le) (sq_nonneg (w q.2))]
    · have hw0 : w q.2 = 0 := by
        dsimp only [w, transverseFluxDensity]
        rw [image_eq_zero_of_notMem_tsupport hχq, zero_mul, zero_div]
      simp only [hw0, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, le_refl]
  have hmass : (∫⁻ y : Transverse V, ENNReal.ofReal (w y ^ 2)) =
      ENNReal.ofReal (∫ y in neckY V r, w y ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => sq_nonneg (w y))]
    congr 1
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    have hz : χ y = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hy (hχ.2.2.1 h))
    simp only [w, transverseFluxDensity, hz, zero_mul, zero_div,
      zero_pow (by decide : 2 ≠ 0)]
  have heval : (∫⁻ q in Icc T.tMinus T.tPlus ×ˢ (univ : Set (Transverse V)),
      ENNReal.ofReal (B * w q.2 ^ 2)) =
      ENNReal.ofReal (B * (T.tPlus - T.tMinus) * (∫ y in neckY V r, w y ^ 2)) := by
    have hmeas : Measurable (fun q : Parameters V => ENNReal.ofReal (B * w q.2 ^ 2)) :=
      ((hw.comp continuous_snd).pow 2 |>.const_mul B).measurable.ennreal_ofReal
    rw [Measure.volume_eq_prod, setLIntegral_prod (μ := volume) (ν := volume) _
      hmeas.aemeasurable]
    simp only [setLIntegral_univ, ENNReal.ofReal_mul hB]
    simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [hmass, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
    rw [ENNReal.ofReal_mul (mul_nonneg hB (sub_nonneg.mpr ht.le)),
      ENNReal.ofReal_mul hB]
    ring
  have htransport : (∫⁻ x in T.Ψ '' accessParameterSet T, g x) ≤
      ENNReal.ofReal (B * (T.tPlus - T.tMinus) * (∫ y in neckY V r, w y ^ 2)) := by
    rw [tube_lintegral_image T hς.1 _ hA (fun _ h => h.1) g hg]
    exact (setLIntegral_mono' hA hpoint).trans
      ((lintegral_mono_set (show accessParameterSet T ⊆
        Icc T.tMinus T.tPlus ×ˢ (univ : Set (Transverse V)) from
          fun q hq => ⟨hq.1.1, mem_univ _⟩)).trans_eq heval)
  change (ENNReal.ofReal (ε : ℝ))⁻¹ * _ ≤ _
  calc
    _ ≤ (ENNReal.ofReal (ε : ℝ))⁻¹ *
        ENNReal.ofReal (B * (T.tPlus - T.tMinus) * (∫ y in neckY V r, w y ^ 2)) :=
      mul_le_mul_right htransport _
    _ = _ := by
      rw [← ENNReal.ofReal_inv_of_pos ε.property.1,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr ε.property.1.le)]
      congr 1
      dsimp only [B, w]
      ring

end EyringKramer

end
