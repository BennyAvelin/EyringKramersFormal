/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Capacity.TubeCurrent
public import EyringKramer.Frozen.Defs.SaddleK
import EyringKramer.Capacity.SaddleChart
import EyringKramer.Capacity.TransverseCutoff
import EyringKramer.GaussianIntegration.ExpBounds
import EyringKramer.GaussianIntegration.Integration
import EyringKramer.Setting.ModelIntegrals
import EyringKramer.Setting.SaddleTaylor
import EyringKramer.Lib.Calculus.SmoothTaylor
import TauCeti.Analysis.Normed.Module.QuadraticMap

/-! # Resistance in the straight neck

The exact straight-neck resistance integral and its small-noise asymptotic relative to the
inverse saddle capacity.
-/

public section

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal RealInnerProductSpace InnerProductSpace

namespace EyringKramer

private instance instContinuousSMulAmbient (d : ℕ) :
    ContinuousSMul ℝ (EuclideanSpace ℝ (Fin d)) := inferInstance

variable {d : ℕ}

private abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev NeckCoords (V : EKPotential d) := ℝ × (ℝ ∙ saddleAxis V)ᗮ

private noncomputable def resistanceIntegrand (V : EKPotential d) (ς : ℝ)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (ε : ℝ) (q : NeckCoords V) : ℝ :=
  χ q.2 ^ 2 * Real.exp (-(saddleLongQuad V q.1 + saddleTransQuad V q.2) / ε) *
    Real.exp (saddleRemainder V (saddleChart V ς q) / ε)

private noncomputable def resistanceIntegral (V : EKPotential d) (r : ℝ) (ς : ℝ)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (ε : ℝ) : ℝ :=
  ∫ s in neckI V r, ∫ y in neckY V r, resistanceIntegrand V ς χ ε (s, y)

private theorem continuous_resistanceIntegrand (V : EKPotential d)
    (he : ‖saddleAxis V‖ = 1) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    {χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ} (hχ : Continuous χ) (ε : ℝ) :
    Continuous (resistanceIntegrand V ς χ ε) := by
  have hQc := continuous_saddleTransQuad V
  have hU := V.isEKPotential.smooth.continuous
  have hchart : Continuous (saddleChart V ς) := by
    rw [show saddleChart V ς = _ from funext (saddleChart_eq_add_displacement V he hς)]
    exact continuous_const.add (saddleDisplacement V he ς).continuous
  unfold resistanceIntegrand saddleRemainder saddleLongQuad saddleY saddleS
  fun_prop

/--
The straight-neck resistance equals the Gaussian resistance integral times
`exp (V.U V.z / ε) / (ε * cutoffNormalization V r χ ε ^ 2)`. The chart derivative and its
coordinate determinant are constant on the straight neck.
-/
private theorem resistance_eq {V : EKPotential d} (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) {ς : ℝ} (hς : IsWellAOrientation V ς)
    (T : AccessTube V Tm r ς) (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsTransverseCutoff V r χ) (he : ‖saddleAxis V‖ = 1)
    (hbounded : Bornology.IsBounded (neckI V r ×ˢ neckY V r)) (ε : Ioc (0 : ℝ) 1) :
    flowResistance V ε (tubeCurrent r T χ ε) (neck V r) =
      ENNReal.ofReal (Real.exp (V.U V.z / ε) /
        ((ε : ℝ) * cutoffNormalization V r χ ε ^ 2) * resistanceIntegral V r ς χ ε) := by
  let D := neckI V r ×ˢ neckY V r
  let A := saddleDisplacement V he ς
  have hchart (q : NeckCoords V) : saddleChart V ς q = V.z + A q :=
    saddleChart_eq_add_displacement V he hς.1 q
  have hcoords := saddleChart_oriented_coordinates V hς.1 he
  have hIopen : IsOpen (neckI V r) :=
    isOpen_lt (by unfold saddleLongQuad; fun_prop) continuous_const
  have hYopen : IsOpen (neckY V r) :=
    isOpen_lt ((continuous_saddleTransQuad V).comp continuous_subtypeVal) continuous_const
  have hDopen : IsOpen D := hIopen.prod hYopen
  have hcoord (q : NeckCoords V) : tubeCoordinateLinear V ς (A q) = q := by
    apply Prod.ext
    · change ς * ⟪saddleAxis V, A q⟫ = q.1
      have h := (hcoords q).1
      simpa only [saddleS, hchart q, add_sub_cancel_left] using h
    · change (ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto (A q) = q.2
      have h := (hcoords q).2.2.2
      simpa only [hchart q, add_sub_cancel_left] using h
  have hinverse : A.toContinuousLinearMap.comp (tubeCoordinateLinear V ς) =
      ContinuousLinearMap.id ℝ (Ambient d) := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨q, rfl⟩ := A.surjective x
    exact congrArg A (hcoord q)
  have hderiv (q : NeckCoords V) (hq : q ∈ D) : fderiv ℝ T.Ψ q = A := by
    have hdiff : HasFDerivAt (saddleChart V ς) A.toContinuousLinearMap q := by
      simpa only [← hchart] using A.hasFDerivAt.const_add V.z
    apply (hdiff.congr_of_eventuallyEq ?_).fderiv
    filter_upwards [hDopen.mem_nhds hq] with u hu
    exact T.eq_saddleChart u ⟨subset_closure hu.1, subset_closure hu.2⟩
  have hdet (q : NeckCoords V) (hq : q ∈ D) : tubeJacobian T q = 1 := by
    rw [tubeJacobian, hderiv q hq, hinverse]
    simp [ContinuousLinearMap.det]
  have haxis : ‖A (1, 0)‖ = 1 := by
    rw [saddleDisplacement_apply V he hς.1]
    simp only [one_mul, Submodule.coe_zero, add_zero, norm_smul, Real.norm_eq_abs, he, mul_one]
    rcases hς.1 with h | h <;> rw [h] <;> norm_num
  have himage : saddleChart V ς '' D = neck V r := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      change saddleLongQuad V (saddleS V (saddleChart V ς q)) < 4 * (r : ℝ) ∧
        saddleTransQuad V (saddleY V (saddleChart V ς q)) < (r : ℝ)
      rw [(hcoords q).2.1, (hcoords q).2.2.1]
      exact hq
    · intro hx
      obtain ⟨q, hq⟩ := A.surjective (x - V.z)
      have hqx : saddleChart V ς q = x := by rw [hchart q, hq, add_sub_cancel]
      refine ⟨q, ?_, hqx⟩
      change saddleLongQuad V q.1 < 4 * (r : ℝ) ∧ saddleTransQuad V q.2 < (r : ℝ)
      rw [← (hcoords q).2.1, ← (hcoords q).2.2.1, hqx]
      exact hx
  let f := resistanceIntegrand V ς χ ε
  let k := Real.exp (V.U V.z / ε) / cutoffNormalization V r χ ε ^ 2
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hf : Continuous f := continuous_resistanceIntegrand V he hς.1 hχ.1.continuous ε
  have hfi : IntegrableOn f D :=
    (hf.continuousOn.integrableOn_compact hbounded.isCompact_closure).mono_set subset_closure
  have hfn (q : NeckCoords V) : 0 ≤ f q := by dsimp only [f, resistanceIntegrand]; positivity
  have hpoint (q : NeckCoords V) (hq : q ∈ D) :
      ENNReal.ofReal (Real.exp (V.U (saddleChart V ς q) / ε)) *
        ‖tubeCurrent r T χ ε (saddleChart V ς q)‖ₑ ^ 2 = ENNReal.ofReal (k * f q) := by
    have hparam : q ∈ tubeParameterSet T := by
      have hs : q.1 ∈ Ioo (-neckL V r) (neckL V r) := by
        rw [← neckI_eq_Ioo V (saddle_precision_posDef V).1.1]
        exact hq.1
      exact ⟨⟨T.tMinus_lt.le.trans hs.1.le, hs.2.le.trans T.lt_tPlus.le⟩,
        subset_closure hq.2⟩
    have hcurrent := (tube_current_spec Tm r ς hς T χ hχ ε).2.2.1 ⟨q, hparam⟩
    have hΨ := T.eq_saddleChart q ⟨subset_closure hq.1, subset_closure hq.2⟩
    change tubeCurrent r T χ ε (T.Ψ q) =
      (transverseFluxDensity V r χ ε q.2 / tubeJacobian T q) •
        fderiv ℝ T.Ψ q (1, 0) at hcurrent
    rw [hΨ] at hcurrent
    rw [hcurrent, hdet q hq, div_one, hderiv q hq, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _) _,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, norm_smul,
      ContinuousLinearEquiv.coe_coe, haxis, mul_one,
      Real.norm_eq_abs, sq_abs]
    congr 1
    have hphase : V.U (saddleChart V ς q) / (ε : ℝ) +
        2 * (-saddleTransQuad V q.2 / (ε : ℝ)) = V.U V.z / (ε : ℝ) +
          (-(saddleLongQuad V q.1 + saddleTransQuad V q.2) / ε +
            saddleRemainder V (saddleChart V ς q) / ε) := by
      rw [saddleRemainder, (hcoords q).2.1, (hcoords q).2.2.1]
      ring
    dsimp only [transverseFluxDensity, k, f, resistanceIntegrand]
    rw [div_pow, mul_pow, ← Real.exp_natCast_mul]
    push_cast
    calc
      _ = χ q.2 ^ 2 * Real.exp (V.U (saddleChart V ς q) / (ε : ℝ) +
          2 * (-saddleTransQuad V q.2 / (ε : ℝ))) / cutoffNormalization V r χ ε ^ 2 := by
        rw [Real.exp_add]
        ring
      _ = _ := by rw [hphase, Real.exp_add, Real.exp_add]; ring
  let e := A.toHomeomorph.trans (Homeomorph.addLeft V.z)
  have heq : saddleChart V ς = e := funext hchart
  let g : Ambient d → ℝ≥0∞ := fun x => ENNReal.ofReal (k * f (A.symm (x - V.z)))
  have hneck : MeasurableSet (neck V r) := by
    rw [← himage, heq]
    exact (e.isOpenMap D hDopen).measurableSet
  have hactual : (∫⁻ x in neck V r,
      ENNReal.ofReal (Real.exp (V.U x / ε)) * ‖tubeCurrent r T χ ε x‖ₑ ^ 2) =
      ∫⁻ x in neck V r, g x := by
    apply setLIntegral_congr_fun hneck
    intro x hx
    obtain ⟨q, hq, rfl⟩ := himage.symm ▸ hx
    simpa only [g, hchart q, add_sub_cancel_left, A.symm_apply_apply] using hpoint q hq
  have hproduct : (∫⁻ x in neck V r, g x) = ∫⁻ q in D, ENNReal.ofReal (k * f q) := by
    have hemb : MeasurableEmbedding (saddleChart V ς) := heq.symm ▸ e.measurableEmbedding
    rw [← himage, ← (measurePreserving_saddleChart V he hς.1).setLIntegral_comp_emb hemb g D]
    simp only [g, hchart, add_sub_cancel_left, A.symm_apply_apply]
  rw [flowResistance, hactual, hproduct]
  rw [← ofReal_integral_eq_lintegral_ofReal (hfi.const_mul k)
    (ae_of_all _ fun q => mul_nonneg hk (hfn q)), ← ENNReal.ofReal_inv_of_pos ε.property.1,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr ε.property.1.le), integral_const_mul,
    Measure.volume_eq_prod, setIntegral_prod f]
  · congr 1
    change (ε : ℝ)⁻¹ * (k * resistanceIntegral V r ς χ ε) = _
    dsimp only [k]
    ring
  · simpa only [Measure.volume_eq_prod] using hfi

/-- Apply the signed cubic estimate on the product neck, with one scale for both signs. -/
private theorem resistance_gaussian (V : EKPotential d) (he : ‖saddleAxis V‖ = 1) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∀ ς : ℝ, (ς = 1 ∨ ς = -1) →
      ∀ χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ, IsTransverseCutoff V r χ →
      (∀ y, χ (-y) = χ y) →
        Bornology.IsBounded (neckI V r ×ˢ neckY V r) ∧
        ∃ K : ℝ, ∀ ε : Ioc (0 : ℝ) 1,
          |resistanceIntegral V r ς χ ε /
            ((∫ s in neckI V r, Real.exp (-saddleLongQuad V s / ε)) *
              (∫ y in neckY V r, Real.exp (-saddleTransQuad V y / ε))) - 1| ≤ K * ε := by
  obtain ⟨⟨hlam, _, _⟩, O, hO, hQ, _⟩ := saddle_precision_posDef V
  obtain ⟨_, hrange, _, hquad, _⟩ := saddle_model_integrals V O 1 hO
  obtain ⟨_, _, ρ, hρ, C, hC, hTaylor⟩ := saddle_taylor V
  let Y := (ℝ ∙ saddleAxis V)ᗮ
  let g : QuadraticForm ℝ ℝ := (saddleLam V / 2) • QuadraticMap.sq
  let G : QuadraticForm ℝ Y :=
    (1 / 2 : ℝ) • ((hessianMatrix V.U V.isEKPotential.smooth V.z).toQuadraticForm'.comp
      ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).toLinearMap.comp Y.subtype))
  let F : QuadraticForm ℝ (NeckCoords V) :=
    g.comp (LinearMap.fst ℝ ℝ Y) + G.comp (LinearMap.snd ℝ ℝ Y)
  have hg (s : ℝ) : g s = saddleLongQuad V s := by
    rw [saddleLongQuad, smul_apply, QuadraticMap.sq_apply, smul_eq_mul, pow_two]
  have hG (y : Y) : G y = saddleTransQuad V y := by
    simp only [G, smul_apply, smul_eq_mul, QuadraticMap.comp_apply, LinearMap.comp_apply,
      Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply', saddleTransQuad, LinearEquiv.coe_coe,
      WithLp.coe_linearEquiv, Submodule.subtype_apply]
  have hF (q : NeckCoords V) : F q = saddleLongQuad V q.1 + saddleTransQuad V q.2 :=
    congrArg₂ (· + ·) (hg q.1) (hG q.2)
  have hgpos : g.PosDef := by
    intro s hs
    rw [hg, saddleLongQuad]
    exact mul_pos (half_pos hlam) (sq_pos_of_ne_zero hs)
  have hGpos : G.PosDef := by
    intro y hy
    obtain ⟨w, hw⟩ := (show (y : Ambient d) ∈ range (frameTransverse O) from
      hrange.symm ▸ y.property)
    have hw₀ : WithLp.ofLp w ≠ 0 := by
      intro hw₀
      apply hy
      apply Subtype.ext
      rw [← hw, (WithLp.ofLp_eq_zero 2).mp hw₀]
      simp [frameTransverse, transverseInsert]
    rw [hG, saddleTransQuad, ← hw, ← hquad]
    exact mul_pos (by norm_num) (by simpa only [star_trivial] using hQ.dotProduct_mulVec_pos hw₀)
  have hFpos : F.PosDef := hgpos.prod hGpos
  let : IsModuleTopology ℝ (NeckCoords V) := isModuleTopologyOfFiniteDimensional
  obtain ⟨a, ha, hcoerc⟩ := hFpos.anisotropic.exists_pos_mul_norm_sq_le F.continuous
  have hcoerc' (q : NeckCoords V) : a * ‖q‖ ^ 2 ≤ F q := by
    simpa only [Real.norm_of_nonneg (hFpos.nonneg q)] using hcoerc q
  let P (ς : ℝ) : (NeckCoords V) [×3]→L[ℝ] ℝ :=
    (6 : ℝ)⁻¹ • (iteratedFDeriv ℝ 3 V.U V.z).compContinuousLinearMap
      (fun _ => (saddleDisplacement V he ς).toContinuousLinearMap)
  let : (volume : Measure (NeckCoords V)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure Y)
  obtain ⟨δ, hδ, hGaussian⟩ := gaussian_integration (volume : Measure (NeckCoords V)) F hFpos
  let b := min (ρ / 2) (min (δ (P 1) (16 * C)) (δ (P (-1)) (16 * C)))
  have hb : 0 < b := lt_min (half_pos hρ) (lt_min (hδ _ _) (hδ _ _))
  have hbδ (ς : ℝ) (hς : ς = 1 ∨ ς = -1) : b ≤ δ (P ς) (16 * C) := by
    rcases hς with rfl | rfl
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a * b ^ 2 / 5, by positivity, fun r hr ς hς χ hχ heven => ?_⟩
  let D := neckI V r ×ˢ neckY V r
  have hDb : D ⊆ Metric.ball 0 b := by
    intro q hq
    have hJ : saddleLongQuad V q.1 < 4 * (r : ℝ) := hq.1
    have hY : saddleTransQuad V q.2 < (r : ℝ) := hq.2
    have hFr : F q < 5 * (r : ℝ) := by
      rw [hF]
      linarith only [hJ, hY, r.property.pos]
    have hn : a * ‖q‖ ^ 2 < a * b ^ 2 :=
      ((hcoerc' q).trans_lt hFr).trans_le (by linarith only [hr])
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_pow_lt_pow_left₀ 2 hb.le (lt_of_mul_lt_mul_left hn ha.le)
  have hGc : Continuous (fun y : Y => saddleTransQuad V y) :=
    (continuous_saddleTransQuad V).comp continuous_subtypeVal
  have hJopen : IsOpen (neckI V r) :=
    isOpen_lt (by unfold saddleLongQuad; fun_prop) continuous_const
  have hYopen : IsOpen (neckY V r) := isOpen_lt hGc continuous_const
  have hD : IsGaussianDomain D := {
    isBounded := Metric.isBounded_ball.subset hDb
    measurableSet := (hJopen.prod hYopen).measurableSet
    neg_mem := by
      intro q hq
      have hs : saddleLongQuad V q.1 < 4 * (r : ℝ) := hq.1
      have hy : saddleTransQuad V q.2 < (r : ℝ) := hq.2
      change saddleLongQuad V (-q).1 < 4 * (r : ℝ) ∧ saddleTransQuad V (-q).2 < (r : ℝ)
      simp only [← hg, ← hG, Prod.fst_neg, Prod.snd_neg, QuadraticMap.map_neg] at hs hy ⊢
      exact ⟨hs, hy⟩
    mem_nhds := by
      apply (hJopen.prod hYopen).mem_nhds
      have hs : (0 : ℝ) ∈ neckI V r := by
        change saddleLongQuad V 0 < 4 * (r : ℝ)
        rw [← hg, map_zero]
        exact mul_pos (by norm_num) r.property.pos
      have hy : (0 : Y) ∈ neckY V r := by
        change saddleTransQuad V ((0 : Y) : Ambient d) < (r : ℝ)
        rw [← hG, map_zero]
        exact r.property.pos
      exact ⟨hs, hy⟩ }
  let W : NeckCoords V → ℝ := fun q => χ q.2 ^ 2
  have hW : IsGaussianCutoff W := {
    measurable := (hχ.1.continuous.measurable.comp measurable_snd).pow_const _
    bounded := ⟨1, fun q => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hχ.2.2.2.1 q.2).1 (hχ.2.2.2.1 q.2).2⟩
    even := fun q => by simp only [W, Prod.snd_neg, heven]
    eventually_eq_one := by
      let S : Set Y := {y | saddleTransQuad V y < (r : ℝ) / 4}
      have hzero : (0 : Y) ∈ S := by
        change saddleTransQuad V ((0 : Y) : Ambient d) < (r : ℝ) / 4
        rw [← hG, map_zero]
        exact div_pos r.property.pos (by norm_num)
      have hS : IsOpen S := isOpen_lt hGc continuous_const
      have hplateau : ∀ᶠ q : NeckCoords V in 𝓝 0, q.2 ∈ S :=
        continuous_snd.continuousAt.eventually_mem (hS.mem_nhds hzero)
      filter_upwards [hplateau] with q hq
      have hq' : saddleTransQuad V q.2 < (r : ℝ) / 4 := hq
      simp only [W, hχ.2.2.2.2.1 q.2 hq'.le, one_pow] }
  let R : NeckCoords V → ℝ := fun q => saddleRemainder V (saddleChart V ς q)
  have hchart : Continuous (saddleChart V ς) := by
    rw [show saddleChart V ς = _ from funext (saddleChart_eq_add_displacement V he hς)]
    exact continuous_const.add (saddleDisplacement V he ς).continuous
  have hRc : Continuous R := by
    have hcont := continuous_saddleTransQuad V
    have hU := V.isEKPotential.smooth.continuous
    unfold R saddleRemainder saddleLongQuad saddleY saddleS
    fun_prop
  have hRsmall (q : NeckCoords V) (hq : q ∈ D) : |R q| ≤ F q / 4 := by
    obtain ⟨_, hlong, htrans, _⟩ := saddleChart_oriented_coordinates V hς he q
    obtain ⟨r', hr', hrem, _⟩ := r.property.exists_box
    have hJ : saddleLongQuad V q.1 < 4 * (r : ℝ) := hq.1
    have hY : saddleTransQuad V q.2 < (r : ℝ) := hq.2
    have hbox : saddleChart V ς q ∈ neckBox V r' := by
      change saddleLongQuad V (saddleS V (saddleChart V ς q)) < 5 * r' ∧
        saddleTransQuad V (saddleY V (saddleChart V ς q)) < 2 * r'
      rw [hlong, htrans]
      constructor <;> linarith only [hJ, hY, r.property.pos, hr']
    have h := hrem _ hbox
    rw [hlong, htrans, ← hF] at h
    exact h.trans (by linarith only [hFpos.nonneg q])
  have hP (q : NeckCoords V) : P ς (fun _ => q) =
      MvPolynomial.eval (WithLp.ofLp (saddleDisplacement V he ς q))
        (jet V.U V.isEKPotential.smooth V.z 3) := by
    rw [eval_jet]
    norm_num [P, Nat.factorial, div_eq_inv_mul]
  have hRapprox (q : NeckCoords V) (hq : q ∈ D) : |R q - P ς (fun _ => q)| ≤
      (16 * C) * ‖q‖ ^ 4 := by
    obtain ⟨w, hw⟩ := (show (q.2 : Ambient d) ∈ range (frameTransverse O) from
      hrange.symm ▸ q.2.property)
    let ξ := (q.1 * ς) • EuclideanSpace.single (saddleIdx V) 1 + transverseInsert w
    have hOe : O (EuclideanSpace.single (saddleIdx V) 1) = saddleAxis V := by
      simpa only [one_smul] using hO.2
    have hξ : O ξ = saddleDisplacement V he ς q := by
      rw [saddleDisplacement_apply V he hς, show O ξ = _ from map_add O _ _, map_smul, hOe]
      exact congrArg ((q.1 * ς) • saddleAxis V + ·) hw
    have hn : ‖ξ‖ ≤ 2 * ‖q‖ := by
      rw [← O.norm_map ξ, hξ, saddleDisplacement_apply V he hς]
      have hnorm : ‖(q.1 * ς) • saddleAxis V‖ = ‖q.1‖ := by
        rw [norm_smul, norm_mul, he]
        rcases hς with rfl | rfl <;> simp
      calc
        _ ≤ ‖(q.1 * ς) • saddleAxis V‖ + ‖(q.2 : Ambient d)‖ := norm_add_le _ _
        _ ≤ 2 * ‖q‖ := by
          rw [hnorm, two_mul]
          exact add_le_add (norm_fst_le q) (norm_snd_le q)
    have hnρ : ‖ξ‖ ≤ ρ := by
      have hbρ : b ≤ ρ / 2 := min_le_left _ _
      have hqb : ‖q‖ < b := by
        simpa only [Metric.mem_ball, dist_zero_right] using hDb hq
      linarith only [hn, hbρ, hqb]
    have h := ((hTaylor O 1 hO).2 (q.1 * ς) w).2 hnρ
    change |saddleRemainder V (V.z + O ξ) -
      MvPolynomial.eval (WithLp.ofLp (O ξ)) (jet V.U V.isEKPotential.smooth V.z 3)| ≤ _ at h
    rw [hξ, ← saddleChart_eq_add_displacement V he hς, ← hP] at h
    calc
      _ ≤ C * ‖ξ‖ ^ 4 := h
      _ ≤ C * (2 * ‖q‖) ^ 4 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn _) hC.le
      _ = _ := by ring
  obtain ⟨K, hK⟩ := ((hGaussian D hD).2 (P ς) (16 * C)
    (hDb.trans (Metric.ball_subset_ball (hbδ ς hς)))).1 W hW
  refine ⟨hD.isBounded, K, fun ε => ?_⟩
  have h := (hK R hRc.aestronglyMeasurable hRapprox hRsmall).1 1 (Or.inl rfl)
    ε ε.property.1 ε.property.2
  have hnum :
      (∫ q in D, W q * Real.exp (-F q / ε) * Real.exp (1 * R q / ε)) =
        resistanceIntegral V r ς χ ε := by
    simp only [hF, W, R, one_mul]
    change (∫ q in D, resistanceIntegrand V ς χ ε q) = _
    have hc := continuous_resistanceIntegrand V he hς hχ.1.continuous ε
    have hi : IntegrableOn (resistanceIntegrand V ς χ ε) D :=
      (hc.continuousOn.integrableOn_compact hD.isBounded.isCompact_closure).mono_set subset_closure
    exact setIntegral_prod _ (by simpa only [Measure.volume_eq_prod] using hi)
  have hden :
      (∫ q in D, Real.exp (-F q / ε)) =
        (∫ s in neckI V r, Real.exp (-saddleLongQuad V s / ε)) *
          (∫ y in neckY V r, Real.exp (-saddleTransQuad V y / ε)) := by
    simp_rw [hF, neg_add, add_div, Real.exp_add]
    exact setIntegral_prod_mul (fun s => Real.exp (-saddleLongQuad V s / ε))
      (fun y : Y => Real.exp (-saddleTransQuad V y / ε)) (neckI V r) (neckY V r)
  rwa [hnum, hden] at h


/--
For every fixed sufficiently small neck scale, admissible orientation, access tube, and
transverse cutoff, the neck resistance equals the Gaussian integral with the saddle remainder.
Multiplying its real-valued expression by `saddleK V ε` gives a relative error bounded by
`C * ε` for small noise.
-/
theorem neck_resistance_asymptotic {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∀ ς : ℝ, IsWellAOrientation V ς → ∀ T : AccessTube V Tm r ς,
      ∀ χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ, IsTransverseCutoff V r χ →
      (∀ ε : Ioc (0 : ℝ) 1,
        flowResistance V ε (tubeCurrent r T χ ε) (neck V r) =
          ENNReal.ofReal (Real.exp (V.U V.z / ε) /
            ((ε : ℝ) * (cutoffNormalization V r χ ε) ^ 2) *
            (∫ s in neckI V r, ∫ y in neckY V r,
              χ y ^ 2 * Real.exp (-(saddleLongQuad V s + saddleTransQuad V y) / ε) *
                Real.exp (saddleRemainder V (saddleChart V ς (s, y)) / ε)))) ∧
      ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |(Real.exp (V.U V.z / ε) / ((ε : ℝ) * (cutoffNormalization V r χ ε) ^ 2) *
          (∫ s in neckI V r, ∫ y in neckY V r,
            χ y ^ 2 * Real.exp (-(saddleLongQuad V s + saddleTransQuad V y) / ε) *
              Real.exp (saddleRemainder V (saddleChart V ς (s, y)) / ε))) *
          saddleK V ε - 1| ≤ C * ε := by
  have he := (saddle_precision_posDef V).1.2.1
  obtain ⟨r₀, hr₀, hGaussian⟩ := resistance_gaussian V he
  refine ⟨r₀, hr₀, fun r hr ς hς T χ hχ => ?_⟩
  obtain ⟨heven, C, c, hc, hcut⟩ := (exists_transverse_cutoff V r).2 χ hχ
  obtain ⟨hD, K, hK⟩ := hGaussian r hr ς hς.1 χ hχ heven
  refine ⟨fun ε => resistance_eq Tm r hς T χ hχ he hD ε, ?_⟩
  let L := (|C| + 1) / c
  have hL : 0 < L := by dsimp only [L]; positivity
  let ε₀ := 1 / (2 * L)
  let M := 16 * |K| + 24 * L
  refine ⟨M, ε₀, by positivity, fun ε hε₀ => ?_⟩
  let I := saddleI V ε
  let J := ∫ s in neckI V r, Real.exp (-saddleLongQuad V s / ε)
  let Z := saddleZ V ε
  let Y := ∫ y in neckY V r, Real.exp (-saddleTransQuad V y / ε)
  let N := cutoffNormalization V r χ ε
  let A := resistanceIntegral V r ς χ ε
  let a := A / (J * Y)
  let b := Y / Z
  let t := J / I
  let u := N / Z
  have hε := ε.property.1
  have hexp := exp_neg_div_le_div hc hε
  have htail : C * Real.exp (-c / (ε : ℝ)) ≤ L * ε := by
    calc
      _ ≤ |C| * Real.exp (-c / (ε : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
      _ ≤ (|C| + 1) * (ε / c) := by gcongr; exact le_add_of_nonneg_right zero_le_one
      _ = _ := by dsimp only [L]; ring
  have hsmall : L * (ε : ℝ) ≤ 1 / 2 := by
    have h := (le_div_iff₀ (mul_pos two_pos hL)).mp hε₀
    linarith only [h]
  have hb : |b - 1| ≤ L * ε := by
    have h := (hcut ε).1 0 (Nat.zero_le _)
    simp only [pow_zero, one_mul] at h
    exact h.trans htail
  have ht : |t - 1| ≤ L * ε := (hcut ε).2.1.trans htail
  have hu : |u - 1| ≤ L * ε := by
    have h := (hcut ε).1 1 (by norm_num)
    simp only [pow_one] at h
    exact h.trans htail
  have hnear (x : ℝ) (hx : |x - 1| ≤ L * ε) : 1 / 2 ≤ x ∧ |x| ≤ 2 := by
    have h := abs_le.mp (hx.trans hsmall)
    constructor
    · linarith only [h.1]
    · rw [abs_of_nonneg (by linarith only [h.1])]
      linarith only [h.2]
  obtain ⟨hbpos, hbabs⟩ := hnear b hb
  obtain ⟨htpos, htabs⟩ := hnear t ht
  obtain ⟨hupos, huabs⟩ := hnear u hu
  have ha : |a - 1| ≤ |K| * (ε : ℝ) :=
    (hK ε).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hε.le)
  have ht₀ : t ≠ 0 := by linarith only [htpos]
  have hb₀ : b ≠ 0 := by linarith only [hbpos]
  have hu₀ : u ≠ 0 := by linarith only [hupos]
  have hI : I ≠ 0 := fun h => ht₀ (by simp only [t, h, div_zero])
  have hJ : J ≠ 0 := fun h => ht₀ (by simp only [t, h, zero_div])
  have hZ : Z ≠ 0 := fun h => hb₀ (by simp only [b, h, div_zero])
  have hY : Y ≠ 0 := fun h => hb₀ (by simp only [b, h, zero_div])
  have hN : N ≠ 0 := fun h => hu₀ (by simp only [u, h, zero_div])
  have hratio : (Real.exp (V.U V.z / ε) / ((ε : ℝ) * N ^ 2) * A) * saddleK V ε =
      a * b * t / u ^ 2 := by
    change (Real.exp (V.U V.z / ε) / ((ε : ℝ) * N ^ 2) * A) *
      ((ε : ℝ) * Real.exp (-V.U V.z / ε) * Z / I) = a * b * t / u ^ 2
    rw [neg_div, Real.exp_neg]
    dsimp only [a, b, t, u]
    field_simp [hI, hJ, hZ, hY, hN, hε.ne', Real.exp_ne_zero]
  have husq : 1 / 4 ≤ u ^ 2 := by nlinarith only [hupos]
  have husqerr : |u ^ 2 - 1| ≤ 3 * (L * (ε : ℝ)) := by
    rw [show u ^ 2 - 1 = (u - 1) * (u + 1) by ring, abs_mul]
    have hub : |u + 1| ≤ 3 := by
      exact (abs_add_le u 1).trans (by rw [abs_one]; linarith only [huabs])
    exact (mul_le_mul hu hub (abs_nonneg _) (mul_nonneg hL.le hε.le)).trans_eq (by ring)
  change |(Real.exp (V.U V.z / ε) / ((ε : ℝ) * N ^ 2) * A) * saddleK V ε - 1| ≤ M * ε
  rw [hratio, show a * b * t / u ^ 2 - 1 =
    ((a - 1) * b * t + (b - 1) * t + (t - 1) - (u ^ 2 - 1)) / u ^ 2 by
      field_simp [hu₀]; ring,
    abs_div, abs_of_nonneg (sq_nonneg u)]
  apply (div_le_iff₀ (sq_pos_of_ne_zero hu₀)).mpr
  calc
    _ ≤ |(a - 1) * b * t| + |(b - 1) * t| + |t - 1| + |u ^ 2 - 1| :=
      (abs_sub _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
    _ ≤ (|K| * ε) * 2 * 2 + (L * ε) * 2 + L * ε + 3 * (L * ε) := by
      simp only [abs_mul]
      exact add_le_add (add_le_add
        (add_le_add (mul_le_mul (mul_le_mul ha hbabs (abs_nonneg _) (by positivity))
          htabs (abs_nonneg _) (by positivity))
          (mul_le_mul hb htabs (abs_nonneg _) (by positivity))) ht) husqerr
    _ = (M * ε) * (1 / 4) := by dsimp only [M]; ring
    _ ≤ (M * ε) * u ^ 2 := mul_le_mul_of_nonneg_left husq (by dsimp only [M]; positivity)

end EyringKramer

end
