/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Geometry.Integrals
import EyringKramer.Geometry.AreaComparison
import EyringKramer.Geometry.CommonNeck
import EyringKramer.Geometry.TubeProjection
import EyringKramer.Geometry.AxisGaussian
import EyringKramer.GaussianIntegration.Envelopes
import EyringKramer.GaussianIntegration.Moments
import EyringKramer.Lib.Calculus.SmoothTaylor
import EyringKramer.Setting.ModelIntegrals
import EyringKramer.Setting.SaddleTaylor
import TauCeti.Topology.Algebra.QuadraticForm.Continuity

/-!
# The uniform lower bound for separating areas

Bounds every separating surface below by the transverse Gaussian mass, then
takes the infimum to obtain the minimum-cut lower bound.
-/

public noncomputable section

open MeasureTheory Set Matrix Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer

private theorem gaussian_envelope_lintegral_lower
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (F : QuadraticForm ℝ E) (hF : F.PosDef) (P : E [×3]→L[ℝ] ℝ) (C : ℝ)
    (N : Set E) (hN : N ∈ 𝓝 (0 : E)) :
    ∃ K : ℝ, ∀ ε : Ioc (0 : ℝ) 1,
      ENNReal.ofReal ((∫ x, Real.exp (-F x / ε) ∂μ) * (1 - K * ε)) ≤
        ∫⁻ x in N, ENNReal.ofReal
          (Real.exp (-(F x + P (fun _ => x) + C * ‖x‖ ^ 4) / ε)) ∂μ := by
  classical
  let instGaussianModuleTopology : IsModuleTopology ℝ E := isModuleTopologyOfFiniteDimensional
  obtain ⟨D, hD, ⟨Kt, c, hc, htail⟩, henvelopes⟩ :=
    gaussian_integration_envelopes μ F hF P C
  obtain ⟨b, hb, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hD.mem_nhds hN)
  let B := Metric.ball (0 : E) b
  have hB : IsGaussianDomain B := isGaussianDomain_ball hb
  have hBD : B ⊆ D := fun _ hx => (hball hx).1
  have hBN : B ⊆ N := fun _ hx => (hball hx).2
  let χ : E → ℝ := B.indicator (fun _ => 1)
  have hχ : IsGaussianCutoff χ := hB.isGaussianCutoff_indicator
  obtain ⟨Km, hratio⟩ := (henvelopes χ hχ).1
  obtain ⟨⟨a, ha, hmass⟩, -⟩ := gaussian_domain_moments μ F hF D hD
  refine ⟨|Km| + |Kt| / c, fun ε => ?_⟩
  have hε := ε.property.1
  have hεone := ε.property.2
  let m := ∫ x in D, Real.exp (-F x / ε) ∂μ
  let M := ∫ x, Real.exp (-F x / ε) ∂μ
  let w : E → ℝ := fun x =>
    Real.exp (-(F x + P (fun _ => x) + C * ‖x‖ ^ 4) / ε)
  let p := ∫ x in B, w x ∂μ
  have hmi : 0 < m :=
    (mul_pos ha (Real.rpow_pos_of_pos hε _)).trans_le (hmass ε hε hεone)
  have hfulli : Integrable (fun x => Real.exp (-F x / ε)) μ := by
    have h := (gaussian_integrable_moments_and_tail μ ((ε : ℝ)⁻¹ • F)
      (hF.smul (inv_pos.mpr hε))).1 0 le_rfl
    simpa only [Real.rpow_zero, one_mul, smul_apply, smul_eq_mul, neg_mul,
      mul_comm ((ε : ℝ)⁻¹), ← div_eq_mul_inv, neg_div] using h
  have hmM : m ≤ M :=
    setIntegral_le_integral hfulli (ae_of_all _ fun _ => (Real.exp_pos _).le)
  have hM : 0 < M := hmi.trans_le hmM
  have hw : Continuous w := by
    have hP : Continuous (fun x : E => P (fun _ => x)) :=
      P.cont.comp (continuous_pi fun _ => continuous_id)
    exact (((F.continuous.add hP).add
      ((continuous_norm.pow 4).const_mul C)).neg.div_const _).rexp
  have hwi : IntegrableOn w B μ :=
    hw.continuousOn.integrableOn_of_subset_isCompact
      hB.isBounded.isCompact_closure hB.measurableSet subset_closure
      hB.isBounded.measure_lt_top.ne
  have hrestrict : (∫ x in D, χ x * Real.exp (-F x / ε) *
      Real.exp (-(P (fun _ => x) + C * ‖x‖ ^ 4) / ε) ∂μ) = p := by
    calc
      _ = ∫ x in D, B.indicator w x ∂μ := by
        apply setIntegral_congr_fun hD.measurableSet
        intro x _
        by_cases hx : x ∈ B
        · simp only [χ, indicator_of_mem hx, one_mul, w, ← Real.exp_add, ← add_div]
          congr 2
          ring
        · simp only [χ, indicator_of_notMem hx, zero_mul]
      _ = _ := by
        rw [setIntegral_indicator hB.measurableSet, inter_eq_right.mpr hBD]
  have hmean : |p / m - 1| ≤ Km * ε := by
    have h := (hratio 1 (Or.inl rfl)).1 (-1) (Or.inr rfl) ε hε hεone
    simp only [one_mul, neg_one_mul] at h
    rw [hrestrict] at h
    exact h
  rw [div_sub_one hmi.ne', abs_div, abs_of_pos hmi] at hmean
  have hpm := (div_le_iff₀ hmi).mp hmean
  have hpm' : |p - m| ≤ |Km| * (ε : ℝ) * M :=
    hpm.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self Km) hε.le) hmi.le).trans
        (mul_le_mul_of_nonneg_left hmM (by positivity)))
  have hexp := exp_neg_div_le_div hc hε
  have ht := htail ε hε hεone
  change |m - M| ≤ Kt * Real.exp (-c / (ε : ℝ)) * M at ht
  have ht' : |m - M| ≤ |Kt| / c * (ε : ℝ) * M := by
    calc
      _ ≤ |Kt| * ((ε : ℝ) / c) * M :=
        ht.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul (le_abs_self Kt) hexp (Real.exp_pos _).le (abs_nonneg _)) hM.le)
      _ = _ := by ring
  have hlower : M * (1 - (|Km| + |Kt| / c) * ε) ≤ p := by
    have hp := (neg_le_abs (p - m)).trans hpm'
    have hm := (neg_le_abs (m - M)).trans ht'
    linarith only [hp, hm]
  exact (ENNReal.ofReal_le_ofReal hlower).trans
    ((ofReal_integral_eq_lintegral_ofReal hwi
      (ae_of_all _ fun _ => (Real.exp_pos _).le)).le.trans (lintegral_mono_set hBN))

private theorem transverseEnvelope_lintegral_lower {d : ℕ} (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (ς : ℝ) (hO : IsSaddleFrame V O ς) (C r : ℝ) (hr : 0 < r) :
    ∃ K : ℝ, ∀ ε : Ioc (0 : ℝ) 1,
      ENNReal.ofReal (saddleZ V ε * (1 - K * ε)) ≤
        ∫⁻ y in frameNeckY V O r, ENNReal.ofReal
          (Real.exp (-transverseEnvelope V C (frameTransverse O y) / ε)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let instTransverseModuleTopology : IsModuleTopology ℝ E := isModuleTopologyOfFiniteDimensional
  let Q := frameTransverseHessian V O
  obtain ⟨_, _, _, _, hframes⟩ := (saddle_taylor V).2.2
  have hQ : Q.PosDef := (hframes O ς hO).1
  let F : QuadraticForm ℝ E := (1 / 2 : ℝ) •
    (Q.toQuadraticForm'.comp (WithLp.linearEquiv 2 ℝ (Fin (d - 1) → ℝ)).toLinearMap)
  have hFmatrix (x : E) : F x = 1 / 2 * (x.ofLp ⬝ᵥ Q *ᵥ x.ofLp) := by
    simp only [F, smul_apply, smul_eq_mul, QuadraticMap.comp_apply, Matrix.toQuadraticForm',
      LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply',
      LinearEquiv.coe_coe]
    rfl
  have hF : F.PosDef := by
    intro x hx
    rw [hFmatrix]
    exact mul_pos (by norm_num) (by
      simpa only [star_trivial] using
        hQ.dotProduct_mulVec_pos ((WithLp.ofLp_eq_zero 2).not.mpr hx))
  obtain ⟨hIso, _, _, hquad, hmodel⟩ := saddle_model_integrals V O ς hO
  have hF_eq (x : E) : F x = saddleTransQuad V (frameTransverse O x) := by
    rw [hFmatrix, saddleTransQuad, ← hquad]
  let L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := frameTransverse O
      map_add' := fun x y => by
        dsimp only [E] at x y ⊢
        simp only [frameTransverse, transverseInsert, PiLp.add_apply, add_smul,
          Finset.sum_add_distrib, map_add]
      map_smul' := fun a x => by
        dsimp only [E] at x ⊢
        simp only [frameTransverse, transverseInsert, PiLp.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [← map_smul, Finset.smul_sum]
        simp only [smul_smul] }
  let i := L.toContinuousLinearMap
  let P : E [×3]→L[ℝ] ℝ :=
    ((6 : ℝ)⁻¹ • iteratedFDeriv ℝ 3 V.U V.z).compContinuousLinearMap (fun _ => i)
  have hP (x : E) : P (fun _ => x) = saddleTransCubic V (frameTransverse O x) := by
    rw [saddleTransCubic, eval_jet]
    norm_num [P, i, L, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      Nat.factorial, div_eq_inv_mul]
  have hnorm (x : E) : ‖frameTransverse O x‖ = ‖x‖ :=
    hIso.norm_map_of_map_zero L.map_zero x
  have hN : frameNeckY V O r ∈ 𝓝 (0 : E) := by
    have heq : frameNeckY V O r = {x : E | F x < r} := by
      ext x
      change saddleTransQuad V (frameTransverse O x) < r ↔ F x < r
      rw [hF_eq]
    rw [heq]
    exact (isOpen_lt F.continuous continuous_const).mem_nhds (by
      simpa only [mem_ofPred_eq, map_zero] using hr)
  obtain ⟨K, hK⟩ := gaussian_envelope_lintegral_lower volume F hF P C
    (frameNeckY V O r) hN
  refine ⟨K, fun ε => ?_⟩
  have hZ : (∫ x : E, Real.exp (-F x / ε)) = saddleZ V ε := by
    rw [(hmodel ε).2.1]
    simp only [hFmatrix, Q]
    rfl
  have hw (x : E) : F x + P (fun _ => x) + C * ‖x‖ ^ 4 =
      transverseEnvelope V C (frameTransverse O x) := by
    rw [transverseEnvelope, hF_eq, hP, hnorm]
  simpa only [hZ, hw] using hK ε

/-- Every separating surface, and hence its infimum, has the saddle Gaussian lower
bound with a relative error of order temperature. -/
theorem minCut_lower {d : ℕ} {V : EKPotential d} (Tm : Terminals V) :
    ∃ K ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
      (∀ S : Set (EuclideanSpace ℝ (Fin d)), S ∈ separatingSurfaces Tm.A Tm.B →
        ENNReal.ofReal ((Real.exp (-V.U V.z / ε) * saddleZ V ε) * (1 - K * ε)) ≤
          surfaceWeightedArea V ε S) ∧
      ENNReal.ofReal ((Real.exp (-V.U V.z / ε) * saddleZ V ε) * (1 - K * ε)) ≤
        minCut Tm ε := by
  obtain ⟨C, _, r₁, hr₁, harea⟩ := surface_area_ge_projection_integral Tm
  obtain ⟨_, _, r₂, hr₂, hneck⟩ := exists_common_geometry_neck Tm
  let ρ := min r₁ r₂
  have hρ : 0 < ρ := lt_min hr₁ hr₂
  obtain ⟨hscale, _, _, _, _, ς, hς, ⟨T⟩, _⟩ :=
    hneck ρ ⟨hρ, min_le_right _ _⟩
  let r : {r : ℝ // IsNeckScale V r} := ⟨ρ, hscale⟩
  obtain ⟨O₀, hO₀, _⟩ := (saddle_precision_posDef V).2
  have hframe : ∃ O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      IsSaddleFrame V O ς := by
    rcases hς.1 with hsign | hsign
    · exact ⟨O₀, hsign.symm ▸ hO₀⟩
    · refine ⟨O₀.trans (LinearIsometryEquiv.neg ℝ), hς.1, ?_⟩
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_neg,
        hO₀.2, one_smul, hsign, neg_one_smul]
  obtain ⟨O, hO⟩ := hframe
  obtain ⟨_, _, _, hprojection⟩ := tube_projection_jacobian_bounds Tm r ς hς T
  obtain ⟨π, hπ⟩ := (hprojection O hO).1
  obtain ⟨ε₀, hε₀, harea⟩ := harea r (min_le_left _ _) ς hς T
  obtain ⟨K, hgauss⟩ := transverseEnvelope_lintegral_lower V O ς hO C ρ hρ
  refine ⟨K, ε₀, hε₀, fun ε hε => ?_⟩
  have hsurfaces : ∀ S : Set (EuclideanSpace ℝ (Fin d)),
      S ∈ separatingSurfaces Tm.A Tm.B →
      ENNReal.ofReal ((Real.exp (-V.U V.z / ε) * saddleZ V ε) * (1 - K * ε)) ≤
        surfaceWeightedArea V ε S := by
    intro S hS
    obtain ⟨hweight, hproj⟩ := harea O hO π hπ ε hε S hS
    calc
      _ = ENNReal.ofReal (Real.exp (-V.U V.z / ε)) *
          ENNReal.ofReal (saddleZ V ε * (1 - K * ε)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
      _ ≤ _ := (mul_le_mul_right (hgauss ε) _).trans (hproj.trans hweight)
  refine ⟨hsurfaces, ?_⟩
  rw [minCut_eq_iInf_surfaceWeightedArea]
  exact le_iInf₂ hsurfaces

end EyringKramer

end
