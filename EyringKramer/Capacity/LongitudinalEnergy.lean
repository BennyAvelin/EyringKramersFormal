/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Capacity.Trial
import EyringKramer.Capacity.SaddleChart
import EyringKramer.Capacity.TransverseCutoff
import EyringKramer.Capacity.TruncatedProfile
import EyringKramer.GaussianIntegration.ExpBounds
import EyringKramer.GaussianIntegration.Integration
import EyringKramer.Setting.ModelIntegrals
import EyringKramer.Setting.SaddleTaylor
import EyringKramer.Lib.Calculus.SmoothTaylor
import TauCeti.Analysis.Normed.Module.QuadraticMap

/-! # The energy of the longitudinal trial field

The exact longitudinal energy integral and its small-noise asymptotic relative to `saddleK V ε`.
-/

public section

open MeasureTheory Set Filter Topology Matrix
open scoped RealInnerProductSpace InnerProductSpace

namespace EyringKramer

variable {d : ℕ}

private abbrev Ambient (d : ℕ) := EuclideanSpace ℝ (Fin d)

private abbrev NeckCoords (V : EKPotential d) := ℝ × (ℝ ∙ saddleAxis V)ᗮ

private noncomputable def longitudinalIntegrand (V : EKPotential d) (ς : ℝ)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (ε : ℝ) (q : NeckCoords V) : ℝ :=
  χ q.2 ^ 2 * Real.exp (-(saddleLongQuad V q.1 + saddleTransQuad V q.2) / ε) *
    Real.exp (-saddleRemainder V (saddleChart V ς q) / ε)

private noncomputable def longitudinalIntegral (V : EKPotential d) (r : ℝ) (ς : ℝ)
    (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ) (ε : ℝ) : ℝ :=
  ∫ s in neckJ V r, ∫ y in neckY V r, longitudinalIntegrand V ς χ ε (s, y)

private theorem continuous_longitudinalIntegrand (V : EKPotential d)
    (he : ‖saddleAxis V‖ = 1) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    {χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ} (hχ : Continuous χ) (ε : ℝ) :
    Continuous (longitudinalIntegrand V ς χ ε) := by
  have hQc := continuous_saddleTransQuad V
  have hU := V.isEKPotential.smooth.continuous
  have hchart : Continuous (saddleChart V ς) := by
    rw [show saddleChart V ς = _ from funext (saddleChart_eq_add_displacement V he hς)]
    exact continuous_const.add (saddleDisplacement V he ς).continuous
  unfold longitudinalIntegrand saddleRemainder saddleLongQuad saddleY saddleS
  fun_prop

/-- For a continuous transverse cutoff, the longitudinal trial field is measurable. -/
theorem measurable_longitudinalField {d : ℕ} (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : Continuous χ) (ε : Ioc (0 : ℝ) 1) :
    Measurable (longitudinalField V r ς χ ε) := by
  have hS := continuous_saddleS V
  have hg := continuous_saddleLongQuad V
  have hneck : MeasurableSet (neck V r) := (isOpen_neck V r).measurableSet
  have hJ : MeasurableSet (neckJ V r) := (isOpen_lt hg continuous_const).measurableSet
  have hslope : Measurable (truncatedSlope V r ε) :=
    (hg.neg.div_const _ |>.rexp.neg.div_const _).measurable.indicator hJ
  have hcut : Continuous (liftedCutoff V χ) :=
    hχ.comp (((ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto).continuous.comp
      (continuous_id.sub continuous_const))
  exact ((hcut.measurable.mul (hslope.comp ((continuous_const.mul hS).measurable))).smul
    measurable_const).indicator hneck

private theorem longitudinal_energy_eq {V : EKPotential d}
    (r : {r : ℝ // IsNeckScale V r}) {ς : ℝ} (hς : ς = 1 ∨ ς = -1)
    (he : ‖saddleAxis V‖ = 1) {χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ} (hχ : Continuous χ)
    (hD : Bornology.IsBounded (neckJ V r ×ˢ neckY V r)) (ε : Ioc (0 : ℝ) 1) :
    energy V ε (longitudinalField V r ς χ ε) =
      ENNReal.ofReal ((ε : ℝ) * Real.exp (-V.U V.z / ε) /
        truncatedNormalization V r ε ^ 2 * longitudinalIntegral V r ς χ ε) := by
  let D := neckJ V r ×ˢ neckY V r
  let f := longitudinalIntegrand V ς χ ε
  let k := Real.exp (-V.U V.z / ε) / truncatedNormalization V r ε ^ 2
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  have hf : Continuous f := continuous_longitudinalIntegrand V he hς hχ _
  have hfi : IntegrableOn f D :=
    (hf.continuousOn.integrableOn_compact hD.isCompact_closure).mono_set subset_closure
  have hfn (q : NeckCoords V) : 0 ≤ f q := by dsimp only [f, longitudinalIntegrand]; positivity
  have hg (q : NeckCoords V) :
      ENNReal.ofReal (gibbsDensity V ε (saddleChart V ς q)) *
          ‖longitudinalField V r ς χ ε (saddleChart V ς q)‖ₑ ^ 2 =
        D.indicator (fun t => ENNReal.ofReal (k * f t)) q := by
    obtain ⟨hs, hg, hy, hproj⟩ := saddleChart_oriented_coordinates V hς he q
    have habs : |ς| = 1 := by rcases hς with rfl | rfl <;> simp
    have haxis : ‖ς • saddleAxis V‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, habs, he, mul_one]
    by_cases hq : q ∈ D
    · have hJ : q.1 ∈ neckJ V r := hq.1
      have hY : q.2 ∈ neckY V r := hq.2
      have hneck : saddleChart V ς q ∈ neck V r := by
        change saddleLongQuad V q.1 < (r : ℝ) / 16 at hJ
        change saddleTransQuad V (q.2 : Ambient d) < r at hY
        change saddleLongQuad V (saddleS V (saddleChart V ς q)) < 4 * (r : ℝ) ∧
          saddleTransQuad V (saddleY V (saddleChart V ς q)) < r
        rw [hg, hy]
        exact ⟨by linarith only [hJ, r.property.pos], hY⟩
      simp only [Set.indicator_of_mem hq, longitudinalField, Set.indicator_of_mem hneck,
        liftedCutoff, hproj, hs, truncatedSlope, Set.indicator_of_mem hJ]
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) _,
        ← ENNReal.ofReal_mul (gibbsDensity_pos V ε _).le, norm_smul, haxis, mul_one,
        Real.norm_eq_abs, sq_abs]
      congr 1
      have hphase : -V.U (saddleChart V ς q) / (ε : ℝ) +
          2 * (-saddleLongQuad V q.1 / (ε : ℝ)) =
          -V.U V.z / (ε : ℝ) + (-(saddleLongQuad V q.1 + saddleTransQuad V q.2) / ε +
            -saddleRemainder V (saddleChart V ς q) / ε) := by
        rw [saddleRemainder, hg, hy]
        ring
      dsimp only [gibbsDensity, k, f, longitudinalIntegrand]
      rw [mul_pow, div_pow, neg_sq, ← Real.exp_natCast_mul]
      push_cast
      calc
        _ = χ q.2 ^ 2 * Real.exp (-V.U (saddleChart V ς q) / (ε : ℝ) +
            2 * (-saddleLongQuad V q.1 / (ε : ℝ))) / truncatedNormalization V r ε ^ 2 := by
          rw [Real.exp_add]
          ring
        _ = _ := by rw [hphase, Real.exp_add, Real.exp_add]; ring
    · rw [Set.indicator_of_notMem hq]
      by_cases hneck : saddleChart V ς q ∈ neck V r
      · have hy' : q.2 ∈ neckY V r := by
          change saddleTransQuad V (q.2 : Ambient d) < r
          rw [← hy]
          exact hneck.2
        have hJ : q.1 ∉ neckJ V r := fun hs' => hq ⟨hs', hy'⟩
        simp only [longitudinalField, Set.indicator_of_mem hneck, hs, truncatedSlope,
          Set.indicator_of_notMem hJ, mul_zero, zero_smul, eNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
      · simp only [longitudinalField, Set.indicator_of_notMem hneck, eNorm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
  have hDc : MeasurableSet D := by
    have hJ : IsOpen (neckJ V r) := isOpen_lt (by unfold saddleLongQuad; fun_prop) continuous_const
    have hY : IsOpen (neckY V r) :=
      isOpen_lt ((continuous_saddleTransQuad V).comp continuous_subtypeVal) continuous_const
    exact (hJ.prod hY).measurableSet
  have hfield : Measurable (longitudinalField V r ς χ ε) :=
    measurable_longitudinalField V r ς χ hχ ε
  have hnorm : Measurable (fun x => ‖longitudinalField V r ς χ ε x‖ₑ ^ 2) :=
    hfield.eNorm.pow_const _
  have hρ : Measurable (fun x => ENNReal.ofReal (gibbsDensity V ε x)) :=
    ENNReal.measurable_ofReal.comp (continuous_gibbsDensity V ε).measurable
  have hmeas := hρ.fun_mul hnorm
  rw [energy, gibbs_eq_withDensity, lintegral_withDensity_eq_lintegral_mul _ hρ hnorm]
  simp only [Pi.mul_apply]
  rw [← (measurePreserving_saddleChart V he hς).lintegral_comp hmeas]
  simp_rw [hg]
  rw [lintegral_indicator hDc, ← ofReal_integral_eq_lintegral_ofReal (hfi.const_mul k)
    (ae_of_all _ fun q => mul_nonneg hk (hfn q)), ← ENNReal.ofReal_mul ε.property.1.le,
    integral_const_mul, Measure.volume_eq_prod, setIntegral_prod f]
  · congr 1
    change (ε : ℝ) * (k * longitudinalIntegral V r ς χ ε) = _
    dsimp only [k]
    ring
  · simpa only [Measure.volume_eq_prod] using hfi

/-- Apply the signed cubic estimate on the product neck, with one scale for both signs. -/
private theorem longitudinal_gaussian (V : EKPotential d) (he : ‖saddleAxis V‖ = 1) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∀ ς : ℝ, (ς = 1 ∨ ς = -1) →
      ∀ χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ, IsTransverseCutoff V r χ →
      (∀ y, χ (-y) = χ y) →
        Bornology.IsBounded (neckJ V r ×ˢ neckY V r) ∧
        ∃ K : ℝ, ∀ ε : Ioc (0 : ℝ) 1,
          |longitudinalIntegral V r ς χ ε /
            (truncatedNormalization V r ε *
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
  refine ⟨a * b ^ 2 / 2, by positivity, fun r hr ς hς χ hχ heven => ?_⟩
  let D := neckJ V r ×ˢ neckY V r
  have hDb : D ⊆ Metric.ball 0 b := by
    intro q hq
    have hJ : saddleLongQuad V q.1 < (r : ℝ) / 16 := hq.1
    have hY : saddleTransQuad V q.2 < (r : ℝ) := hq.2
    have hFr : F q < 2 * (r : ℝ) := by
      rw [hF]
      linarith only [hJ, hY, r.property.pos]
    have hn : a * ‖q‖ ^ 2 < a * b ^ 2 :=
      ((hcoerc' q).trans_lt hFr).trans_le (by linarith only [hr])
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_pow_lt_pow_left₀ 2 hb.le (lt_of_mul_lt_mul_left hn ha.le)
  have hGc : Continuous (fun y : Y => saddleTransQuad V y) :=
    (continuous_saddleTransQuad V).comp continuous_subtypeVal
  have hJopen : IsOpen (neckJ V r) :=
    isOpen_lt (by unfold saddleLongQuad; fun_prop) continuous_const
  have hYopen : IsOpen (neckY V r) := isOpen_lt hGc continuous_const
  have hD : IsGaussianDomain D := {
    isBounded := Metric.isBounded_ball.subset hDb
    measurableSet := (hJopen.prod hYopen).measurableSet
    neg_mem := by
      intro q hq
      have hs : saddleLongQuad V q.1 < (r : ℝ) / 16 := hq.1
      have hy : saddleTransQuad V q.2 < (r : ℝ) := hq.2
      change saddleLongQuad V (-q).1 < (r : ℝ) / 16 ∧ saddleTransQuad V (-q).2 < (r : ℝ)
      simp only [← hg, ← hG, Prod.fst_neg, Prod.snd_neg, QuadraticMap.map_neg] at hs hy ⊢
      exact ⟨hs, hy⟩
    mem_nhds := by
      apply (hJopen.prod hYopen).mem_nhds
      have hs : (0 : ℝ) ∈ neckJ V r := by
        change saddleLongQuad V 0 < (r : ℝ) / 16
        rw [← hg, map_zero]
        exact div_pos r.property.pos (by norm_num)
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
    have hJ : saddleLongQuad V q.1 < (r : ℝ) / 16 := hq.1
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
  have h := (hK R hRc.aestronglyMeasurable hRapprox hRsmall).1 (-1) (Or.inr rfl)
    ε ε.property.1 ε.property.2
  have hnum :
      (∫ q in D, W q * Real.exp (-F q / ε) * Real.exp (-1 * R q / ε)) =
        longitudinalIntegral V r ς χ ε := by
    simp only [hF, W, R, neg_one_mul]
    change (∫ q in D, longitudinalIntegrand V ς χ ε q) = _
    have hc := continuous_longitudinalIntegrand V he hς hχ.1.continuous ε
    have hi : IntegrableOn (longitudinalIntegrand V ς χ ε) D :=
      (hc.continuousOn.integrableOn_compact hD.isBounded.isCompact_closure).mono_set subset_closure
    exact setIntegral_prod _ (by simpa only [Measure.volume_eq_prod] using hi)
  have hden :
      (∫ q in D, Real.exp (-F q / ε)) =
        truncatedNormalization V r ε *
          (∫ y in neckY V r, Real.exp (-saddleTransQuad V y / ε)) := by
    simp_rw [hF, neg_add, add_div, Real.exp_add]
    exact setIntegral_prod_mul (fun s => Real.exp (-saddleLongQuad V s / ε))
      (fun y : Y => Real.exp (-saddleTransQuad V y / ε)) (neckJ V r) (neckY V r)
  rwa [hnum, hden] at h

/--
For every fixed sufficiently small neck scale and admissible orientation, profile, separator,
and transverse cutoff, the longitudinal energy equals the Gaussian integral with the saddle
remainder. Its ratio to `saddleK V ε` differs from one by at most `C * ε` for small noise; the
truncated longitudinal normalization has exponentially small relative error.
-/
theorem longitudinal_energy_asymptotic {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∀ ς : ℝ, IsWellAOrientation V ς →
      ∀ p : ℝ → ℝ, IsNeckProfile (neckj V r) p →
      ∀ _Z : Separator V Tm r ς p, ∀ χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ,
        IsTransverseCutoff V r χ →
      (∀ ε : Ioc (0 : ℝ) 1,
        energy V ε (longitudinalField V r ς χ ε) =
          ENNReal.ofReal ((ε : ℝ) * Real.exp (-V.U V.z / ε) /
            (truncatedNormalization V r ε) ^ 2 *
            (∫ s in neckJ V r, ∫ y in neckY V r,
              χ y ^ 2 * Real.exp (-(saddleLongQuad V s + saddleTransQuad V y) / ε) *
                Real.exp (-saddleRemainder V (saddleChart V ς (s, y)) / ε)))) ∧
      ∃ C c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |((ε : ℝ) * Real.exp (-V.U V.z / ε) / (truncatedNormalization V r ε) ^ 2 *
          (∫ s in neckJ V r, ∫ y in neckY V r,
            χ y ^ 2 * Real.exp (-(saddleLongQuad V s + saddleTransQuad V y) / ε) *
              Real.exp (-saddleRemainder V (saddleChart V ς (s, y)) / ε))) /
          saddleK V ε - 1| ≤ C * ε ∧
        |truncatedNormalization V r ε / saddleI V ε - 1| ≤ C * Real.exp (-c / ε) := by
  have he := (saddle_precision_posDef V).1.2.1
  obtain ⟨r₀, hr₀, hGaussian⟩ := longitudinal_gaussian V he
  refine ⟨r₀, hr₀, fun r hr ς hς _p _hp _Z χ hχ => ?_⟩
  obtain ⟨heven, C, c, hc, hcut⟩ := (exists_transverse_cutoff V r).2 χ hχ
  obtain ⟨hD, K, hK⟩ := hGaussian r hr ς hς.1 χ hχ heven
  refine ⟨fun ε => longitudinal_energy_eq r hς.1 he hχ.1.continuous hD ε, ?_⟩
  let L := (|C| + 1) / c
  have hL : 0 < L := by dsimp only [L]; positivity
  let ε₀ := 1 / (2 * L)
  let M := max |C| (4 * |K| + 4 * L)
  refine ⟨M, c, ε₀, hc, by positivity, fun ε hε₀ => ?_⟩
  let I := saddleI V ε
  let J := truncatedNormalization V r ε
  let Z := saddleZ V ε
  let Y := ∫ y in neckY V r, Real.exp (-saddleTransQuad V y / ε)
  let A := longitudinalIntegral V r ς χ ε
  let a := A / (J * Y)
  let b := Y / Z
  let t := J / I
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
  have ht : |t - 1| ≤ L * ε := (hcut ε).2.2.trans htail
  have htpos : 1 / 2 ≤ t := by
    have h := (abs_le.mp (ht.trans hsmall)).1
    linarith only [h]
  have hbpos : 1 / 2 ≤ b := by
    have h := (abs_le.mp (hb.trans hsmall)).1
    linarith only [h]
  have hbabs : |b| ≤ 2 := by
    rw [abs_of_nonneg (by linarith only [hbpos])]
    have h := (abs_le.mp (hb.trans hsmall)).2
    linarith only [h]
  have ha : |a - 1| ≤ |K| * (ε : ℝ) :=
    (hK ε).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hε.le)
  have ht₀ : t ≠ 0 := by linarith only [htpos]
  have hb₀ : b ≠ 0 := by linarith only [hbpos]
  have hI : I ≠ 0 := fun h => ht₀ (by simp only [t, h, div_zero])
  have hJ : J ≠ 0 := (truncated_profile_spec V r ε).1.ne'
  have hZ : Z ≠ 0 := fun h => hb₀ (by simp only [b, h, div_zero])
  have hY : Y ≠ 0 := fun h => hb₀ (by simp only [b, h, zero_div])
  have hratio : ((ε : ℝ) * Real.exp (-V.U V.z / ε) / J ^ 2 * A) / saddleK V ε =
      a * b / t := by
    change ((ε : ℝ) * Real.exp (-V.U V.z / ε) / J ^ 2 * A) /
      ((ε : ℝ) * Real.exp (-V.U V.z / ε) * Z / I) = a * b / t
    dsimp only [a, b, t]
    field_simp [hI, hJ, hZ, hY, hε.ne', Real.exp_ne_zero]
  constructor
  · change |((ε : ℝ) * Real.exp (-V.U V.z / ε) / J ^ 2 * A) / saddleK V ε - 1| ≤ M * ε
    rw [hratio, show a * b / t - 1 = ((a - 1) * b + (b - 1) - (t - 1)) / t by
      field_simp [ht₀]; ring,
      abs_div, abs_of_nonneg (show 0 ≤ t by linarith only [htpos])]
    apply (div_le_iff₀ (by linarith only [htpos] : 0 < t)).mpr
    calc
      _ ≤ |(a - 1) * b| + |b - 1| + |t - 1| := by
        exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (|K| * ε) * 2 + L * ε + L * ε := by
        rw [abs_mul]
        exact add_le_add (add_le_add (mul_le_mul ha hbabs (abs_nonneg _) (by positivity)) hb) ht
      _ = ((4 * |K| + 4 * L) * ε) * (1 / 2) := by ring
      _ ≤ (M * ε) * t := by
        apply mul_le_mul _ htpos (by norm_num) (by dsimp only [M]; positivity)
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le
  · exact (hcut ε).2.2.trans
      (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_max_left _ _)) (Real.exp_pos _).le)

end EyringKramer
