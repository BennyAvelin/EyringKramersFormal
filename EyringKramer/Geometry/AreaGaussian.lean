/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Setting.FrameCoordinates
public import EyringKramer.Geometry.Integrals
public import EyringKramer.Passage.NeckScale
import EyringKramer.GaussianIntegration.ExpBounds
import EyringKramer.GaussianIntegration.Integration
import EyringKramer.GaussianIntegration.Moments
import EyringKramer.GaussianIntegration.Envelopes
import EyringKramer.Lib.Calculus.CubicTaylor
import EyringKramer.Lib.Calculus.SmoothTaylor
import EyringKramer.Lib.Gaussian.Quadratic
import EyringKramer.Setting.ModelIntegrals
import EyringKramer.Setting.SaddleTaylor
import TauCeti.Analysis.Normed.Module.QuadraticMap
import TauCeti.Topology.Algebra.QuadraticForm.Continuity

/-!
# Gaussian upper bound for the actual central saddle slice

Bounds the Gibbs mass of the central transverse slice by its Gaussian model,
with an error linear in the temperature.
-/

public noncomputable section

open MeasureTheory Set Matrix Filter Topology
open scoped RealInnerProductSpace

namespace EyringKramer

private theorem saddle_slice_cubic_bound {d : ℕ} (V : EKPotential d) :
    ∃ A > 0, ∀ y : (ℝ ∙ saddleAxis V)ᗮ, ‖y‖ ≤ 1 →
      |V.U (V.z + y) - V.U V.z - saddleTransQuad V y - saddleTransCubic V y| ≤
        A * ‖y‖ ^ 4 := by
  obtain ⟨B, hB, _, hbound⟩ := cubic_taylor_remainder_bound V.U univ isOpen_univ
    (V.isEKPotential.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
    (Metric.closedBall V.z 1)
    (isCompact_closedBall _ _) (convex_closedBall _ _) (subset_univ _) V.z
    (Metric.mem_closedBall_self zero_le_one)
  refine ⟨B / 24, by positivity, fun y hy => ?_⟩
  have hpoly : taylorValue V.U V.z 3 (y : EuclideanSpace ℝ (Fin d)) =
      V.U V.z + saddleTransQuad V y + saddleTransCubic V y :=
    taylorValue_three_saddle V y
  have hmem : V.z + (y : EuclideanSpace ℝ (Fin d)) ∈ Metric.closedBall V.z 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hy
  have h := hbound _ hmem
  rw [add_sub_cancel_left, hpoly] at h
  have heq : V.U (V.z + y) - (V.U V.z + saddleTransQuad V y + saddleTransCubic V y) =
      V.U (V.z + y) - V.U V.z - saddleTransQuad V y - saddleTransCubic V y := by ring
  rw [heq] at h
  exact h.trans_eq (by change B * ‖y‖ ^ 4 / 24 = _; ring)

/-- The actual central slice is bounded using the common neck, the cubic Taylor
remainder and both Gaussian estimates. The constants are uniform for small temperatures. -/
theorem saddle_slice_gaussian_upper {d : ℕ} (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hO : IsSaddleFrame V O 1)
    (e : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] (ℝ ∙ saddleAxis V)ᗮ)
    (he : ∀ x, (e x : EuclideanSpace ℝ (Fin d)) = frameTransverse O x)
    {Cₙ rₙ : ℝ} (hCₙ : 0 < Cₙ) (hrₙ : 0 < rₙ)
    (hcommon : ∀ ρ ∈ Ioc (0 : ℝ) rₙ, ∀ y ∈ closure (neckY V ρ),
      |saddleTransCubic V (y : EuclideanSpace ℝ (Fin d))| +
        Cₙ * ‖(y : EuclideanSpace ℝ (Fin d))‖ ^ 4 ≤ saddleTransQuad V y / 4) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∃ C c ε₁ : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < ε₁ ∧ ∀ ε : Ioc (0 : ℝ) 1,
        (ε : ℝ) ≤ ε₁ →
        IntegrableOn (fun y : (ℝ ∙ saddleAxis V)ᗮ =>
          Real.exp (-V.U (V.z + y) / ε)) (neckY V r) ∧
        (∫ y in neckY V r, Real.exp (-V.U (V.z + (y : EuclideanSpace ℝ (Fin d))) / ε)) ≤
          (Real.exp (-V.U V.z / ε) * saddleZ V ε) * (1 + C * ε) ∧
        c * (ε : ℝ) ^ (((d - 1 : ℕ) : ℝ) / 2) ≤ saddleZ V ε := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let instSliceModuleTopology : IsModuleTopology ℝ E := isModuleTopologyOfFiniteDimensional
  let Y := (ℝ ∙ saddleAxis V)ᗮ
  let Q := frameTransverseHessian V O
  obtain ⟨_, _, _, _, hframes⟩ := (saddle_taylor V).2.2
  have hQ : Q.PosDef := (hframes O 1 hO).1
  let G : QuadraticForm ℝ E := (1 / 2 : ℝ) •
    (Q.toQuadraticForm'.comp (WithLp.linearEquiv 2 ℝ (Fin (d - 1) → ℝ)).toLinearMap)
  have hGmatrix (x : E) : G x = 1 / 2 * (x.ofLp ⬝ᵥ Q *ᵥ x.ofLp) := by
    simp only [G, smul_apply, smul_eq_mul, QuadraticMap.comp_apply, Matrix.toQuadraticForm',
      LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply',
      LinearEquiv.coe_coe]
    rfl
  have hG : G.PosDef := by
    intro x hx
    rw [hGmatrix]
    exact mul_pos (by norm_num) (by
      simpa only [star_trivial] using hQ.dotProduct_mulVec_pos ((WithLp.ofLp_eq_zero 2).not.mpr hx))
  obtain ⟨_, _, _, hquad, _⟩ := saddle_model_integrals V O 1 hO
  have hG_eq (x : E) : G x = saddleTransQuad V (e x) := by
    rw [hGmatrix, saddleTransQuad, he, ← hquad]
  let i := Y.subtypeL.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  let P : E [×3]→L[ℝ] ℝ :=
    ((6 : ℝ)⁻¹ • iteratedFDeriv ℝ 3 V.U V.z).compContinuousLinearMap (fun _ => i)
  have hP (x : E) : P (fun _ => x) = saddleTransCubic V (e x) := by
    rw [saddleTransCubic, eval_jet]
    norm_num [P, i, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      Nat.factorial, div_eq_inv_mul]
  obtain ⟨A, hA, htaylor⟩ := saddle_slice_cubic_bound V
  let R : E → ℝ := fun x => V.U (V.z + e x) - V.U V.z - G x
  have hTaylor (x : E) (hx : ‖x‖ ≤ 1) :
      |R x - P (fun _ => x)| ≤ A * ‖x‖ ^ 4 := by
    have hb := htaylor (e x) (by rwa [e.norm_map])
    simpa only [R, ← hG_eq, ← hP, e.norm_map] using hb
  obtain ⟨a, ha, hcoerc⟩ := hG.anisotropic.exists_pos_mul_norm_sq_le G.continuous
  have hcoercive (x : E) : a * ‖x‖ ^ 2 ≤ G x := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hG.nonneg x)] using hcoerc x
  have hphase (x : E) : quadraticPhase Q x = G x := by
    rw [hGmatrix, one_div_mul_eq_div, quadraticPhase_eq_dotProduct]
  have hZ (ε : Ioc (0 : ℝ) 1) : saddleZ V ε = quadraticNormalization Q ε :=
    saddleZ_eq_quadraticNormalization V O 1 hO ε
  have hfull (ε : Ioc (0 : ℝ) 1) :
      Integrable (fun x : E => Real.exp (-G x / ε)) ∧
      0 < saddleZ V ε ∧ (∫ x : E, Real.exp (-G x / ε)) = saddleZ V ε := by
    obtain ⟨hi, hp, hv⟩ := (quadratic_gaussian_integral_and_l2_bound Q hQ).1 ε ε.property.1
    have hden : quadraticDensity Q (ε : ℝ) = fun x : E => Real.exp (-G x / ε) := by
      funext x
      rw [quadraticDensity, hphase]
    rw [hden] at hi hv
    rw [hZ]
    exact ⟨hi, hp, hv⟩
  let c := (2 * Real.pi) ^ (((d - 1 : ℕ) : ℝ) / 2) / Real.sqrt Q.det
  have hc : 0 < c := div_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.sqrt_pos.mpr hQ.det_pos)
  have hZscale (ε : Ioc (0 : ℝ) 1) :
      c * (ε : ℝ) ^ (((d - 1 : ℕ) : ℝ) / 2) = saddleZ V ε := by
    rw [hZ, quadraticNormalization, Real.mul_rpow (by positivity) ε.property.1.le]
    dsimp only [c]
    ring
  obtain ⟨D, hD, _, henv⟩ := gaussian_integration_envelopes volume G hG P A
  obtain ⟨K, henv⟩ := (henv (fun _ => 1) isGaussianCutoff_one).1
  have henvRatio := ((henv (-1) (Or.inr rfl)).1 (-1) (Or.inr rfl))
  obtain ⟨η, hη, hballD⟩ := Metric.mem_nhds_iff.mp hD.mem_nhds
  -- A general Gaussian tail bound supplies a quantitative positive denominator
  -- for the envelope ratio, before it is multiplied back into an integral.
  obtain ⟨δ, hδ, hgeneral⟩ := gaussian_integration volume G hG
  let β := min η (δ 0 0)
  have hβ : 0 < β := lt_min hη (hδ 0 0)
  let B := Metric.ball (0 : E) β
  have hB : IsGaussianDomain B := isGaussianDomain_ball hβ
  have hBD : B ⊆ D := (Metric.ball_subset_ball (min_le_left _ _)).trans hballD
  obtain ⟨K₀, c₀, hc₀, htail⟩ := (hgeneral B hB).1
  have hBδ : B ⊆ Metric.ball 0 (δ 0 0) := Metric.ball_subset_ball (min_le_right _ _)
  let ε₁ := min 1 (c₀ / (2 * (|K₀| + 1)))
  have hε₁ : 0 < ε₁ := lt_min one_pos (by positivity)
  let b := min 1 (min η (Real.sqrt (a / (8 * A))))
  have hb : 0 < b := lt_min one_pos (lt_min hη (Real.sqrt_pos.mpr (by positivity)))
  refine ⟨min (rₙ / 4) (a * b ^ 2 / 2), by positivity, fun r hr => ?_⟩
  let N := e ⁻¹' neckY V r
  have hN (x : E) : x ∈ N ↔ G x < (r : ℝ) := by
    change saddleTransQuad V (e x) < (r : ℝ) ↔ _
    rw [hG_eq]
  have hNmeas : MeasurableSet N := by
    have heq : N = {x | G x < (r : ℝ)} := by ext x; exact hN x
    rw [heq]
    exact (isOpen_lt G.continuous continuous_const).measurableSet
  have hsmall (x : E) (hx : x ∈ N) : ‖x‖ < b := by
    have hg := (hN x).mp hx
    have hrb := hr.trans (min_le_right _ _)
    have hs : ‖x‖ ^ 2 < b ^ 2 := by
      nlinarith only [hcoercive x, hg, hrb, ha, sq_nonneg b]
    exact (sq_lt_sq₀ (norm_nonneg x) hb.le).mp hs
  have hND : N ⊆ D := by
    intro x hx
    apply hballD
    rw [Metric.mem_ball, dist_zero_right]
    exact (hsmall x hx).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have happrox : ∀ x ∈ N, |R x - P (fun _ => x)| ≤ A * ‖x‖ ^ 4 :=
    fun x hx => hTaylor x ((hsmall x hx).le.trans (min_le_left _ _))
  have hRsmall : ∀ x ∈ N, |R x| ≤ G x / 4 := by
    intro x hx
    have hrcommon : 4 * (r : ℝ) ∈ Ioc (0 : ℝ) rₙ :=
      ⟨mul_pos (by norm_num) r.property.pos,
        by have := hr.trans (min_le_left _ _); linarith only [this]⟩
    have h2 : (2 : ℝ) • e x ∈ neckY V (4 * (r : ℝ)) := by
      change saddleTransQuad V (↑((2 : ℝ) • e x)) < _
      rw [← map_smul e, ← hG_eq, QuadraticMap.map_smul]
      have hg := (hN x).mp hx
      norm_num [smul_eq_mul]
      linarith only [hg]
    have hcommon2 := hcommon _ hrcommon _ (subset_closure h2)
    have hPeq : saddleTransCubic V (↑((2 : ℝ) • e x)) = 8 * P (fun _ => x) := by
      rw [← map_smul e, ← hP]
      simp only [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      norm_num
    have hG2 : saddleTransQuad V (↑((2 : ℝ) • e x)) = 4 * G x := by
      rw [← map_smul e, ← hG_eq, QuadraticMap.map_smul]
      norm_num [smul_eq_mul]
    rw [hPeq, hG2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at hcommon2
    have hquartic : 0 ≤ Cₙ * ‖(↑((2 : ℝ) • e x) : EuclideanSpace ℝ (Fin d))‖ ^ 4 :=
      mul_nonneg hCₙ.le (by positivity)
    have hPsmall : |P (fun _ => x)| ≤ G x / 8 := by
      linarith only [hcommon2, hquartic]
    have hnorm : ‖x‖ ^ 2 ≤ a / (8 * A) := by
      have hxroot := (hsmall x hx).le.trans
        ((min_le_right _ _).trans (min_le_right _ _))
      exact (Real.le_sqrt (norm_nonneg x) (by positivity)).mp hxroot
    have hAerr : A * ‖x‖ ^ 4 ≤ G x / 8 := by
      have h := (le_div_iff₀ (by positivity : 0 < 8 * A)).mp hnorm
      have hm := mul_le_mul_of_nonneg_right h (sq_nonneg ‖x‖)
      nlinarith only [hm, hcoercive x]
    have hpabs := le_abs_self (P (fun _ => x))
    have hnabs := neg_le_abs (P (fun _ => x))
    have herr := abs_le.mp (happrox x hx)
    rw [abs_le]
    constructor <;> linarith only [herr.1, herr.2, hPsmall, hAerr, hpabs, hnabs]
  refine ⟨max K 0, c, ε₁, le_max_right _ _, hc, hε₁, fun ε hεsmall => ?_⟩
  have hε := ε.property.1
  have hεone := ε.property.2
  obtain ⟨hfulli, hZpos, hfullEq⟩ := hfull ε
  have htailbound := htail 0 0 hBδ ε hε hεone
  rw [hfullEq] at htailbound
  have hexp : Real.exp (-c₀ / ε) ≤ (ε : ℝ) / c₀ := exp_neg_div_le_div hc₀ hε
  have hKε : |K₀| * (ε : ℝ) / c₀ ≤ 1 / 2 := by
    have hs := hεsmall.trans (min_le_right _ _)
    have hs' := (le_div_iff₀ (by positivity : 0 < 2 * (|K₀| + 1))).mp hs
    apply (div_le_iff₀ hc₀).mpr
    nlinarith only [hs', hε.le]
  have htailhalf : K₀ * Real.exp (-c₀ / ε) * saddleZ V ε ≤ saddleZ V ε / 2 := by
    calc
      _ ≤ |K₀| * ((ε : ℝ) / c₀) * saddleZ V ε :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (le_abs_self K₀) hexp (Real.exp_pos _).le (abs_nonneg _)) hZpos.le
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hKε hZpos.le
        simpa only [mul_div_assoc, one_div_mul_eq_div] using hh
  have hmassB : 0 < ∫ x in B, Real.exp (-G x / ε) := by
    have hh := (neg_le_abs _).trans (htailbound.trans htailhalf)
    linarith only [hh, hZpos]
  have hmassD : 0 < ∫ x in D, Real.exp (-G x / ε) :=
    hmassB.trans_le (setIntegral_mono_set hfulli.integrableOn
      (ae_of_all _ fun _ => (Real.exp_pos _).le) (ae_of_all _ hBD))
  let W : E → ℝ := fun x => Real.exp (-G x / ε) *
    Real.exp (-(P (fun _ => x) - A * ‖x‖ ^ 4) / ε)
  have hWcont : Continuous W := by
    have hPc : Continuous (fun x : E => P (fun _ => x)) :=
      P.cont.comp (continuous_pi fun _ => continuous_id)
    exact (G.continuous.neg.div_const _).rexp.mul
      ((hPc.sub ((continuous_norm.pow 4).const_mul A)).neg.div_const _).rexp
  have hWi : IntegrableOn W D := hWcont.continuousOn.integrableOn_of_subset_isCompact
    hD.isBounded.isCompact_closure hD.measurableSet subset_closure hD.isBounded.measure_lt_top.ne
  have hratio := henvRatio ε hε hεone
  simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hratio
  have hWbound : (∫ x in D, W x) ≤ saddleZ V ε * (1 + max K 0 * ε) := by
    have hh : (∫ x in D, W x) / (∫ x in D, Real.exp (-G x / ε)) ≤
        1 + max K 0 * ε := by
      have hh := (le_abs_self _).trans hratio
      have hK := mul_le_mul_of_nonneg_right (le_max_left K 0) hε.le
      change (∫ x in D, W x) / (∫ x in D, Real.exp (-G x / ε)) - 1 ≤ K * ε at hh
      linarith only [hh, hK]
    have hdom : (∫ x in D, Real.exp (-G x / ε)) ≤ saddleZ V ε :=
      (setIntegral_le_integral hfulli (ae_of_all _ fun _ => (Real.exp_pos _).le)).trans_eq hfullEq
    exact ((div_le_iff₀ hmassD).mp hh).trans
      ((mul_le_mul_of_nonneg_left hdom (by positivity)).trans_eq (mul_comm _ _))
  let F : E → ℝ := fun x => Real.exp (-V.U (V.z + e x) / ε)
  have hFc : Continuous F :=
    ((V.isEKPotential.smooth.continuous.comp
      (continuous_const.add (continuous_subtypeVal.comp e.continuous))).neg.div_const _).rexp
  have hFi : IntegrableOn F N := by
    have hgauss := (gaussian_integrable_moments_and_tail volume
      ((3 / (4 * (ε : ℝ))) • G) (hG.smul (by positivity))).1 0 le_rfl
    have hdomi : Integrable (fun x : E =>
        Real.exp (-V.U V.z / ε) * Real.exp (-(3 * G x) / (4 * ε))) := by
      convert hgauss.const_mul (Real.exp (-V.U V.z / ε)) using 1
      ext x
      simp only [Real.rpow_zero, one_mul, smul_apply, smul_eq_mul]
      congr 2
      ring
    apply hdomi.integrableOn.mono' hFc.aestronglyMeasurable
    filter_upwards [ae_restrict_mem hNmeas] with x hx
    change ‖Real.exp (-V.U (V.z + e x) / ε)‖ ≤ _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hrem := (abs_le.mp (hRsmall x hx)).1
    dsimp only [R] at hrem
    have hh : -V.U (V.z + e x) ≤ -V.U V.z - 3 * G x / 4 := by
      linarith only [hrem]
    convert div_le_div_of_nonneg_right hh hε.le using 1; ring
  have hpoint : ∀ x ∈ N, F x ≤ Real.exp (-V.U V.z / ε) * W x := by
    intro x hx
    dsimp only [F, W]
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hh := (abs_le.mp (happrox x hx)).1
    dsimp only [R] at hh
    rw [← add_div, ← add_div]
    apply (div_le_div_iff_of_pos_right hε).2
    linarith only [hh]
  have hsource : (∫ x in N, F x) ≤
      (Real.exp (-V.U V.z / ε) * saddleZ V ε) * (1 + max K 0 * ε) := by
    calc
      _ ≤ ∫ x in N, Real.exp (-V.U V.z / ε) * W x :=
        setIntegral_mono_on hFi ((hWi.mono_set hND).const_mul _) hNmeas hpoint
      _ ≤ ∫ x in D, Real.exp (-V.U V.z / ε) * W x :=
        setIntegral_mono_set (hWi.const_mul _) (ae_of_all _ fun _ => by positivity)
          (ae_of_all _ hND)
      _ = Real.exp (-V.U V.z / ε) * ∫ x in D, W x := integral_const_mul _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left hWbound (Real.exp_pos _).le).trans_eq (by ring)
  have hEmb := e.toHomeomorph.isClosedEmbedding.measurableEmbedding
  refine ⟨(e.measurePreserving.integrableOn_comp_preimage hEmb).mp hFi, ?_, (hZscale ε).le⟩
  rw [← e.measurePreserving.setIntegral_preimage_emb hEmb]
  exact hsource

end EyringKramer

end
