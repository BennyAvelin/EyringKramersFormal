/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Geometry.Integrals
public import EyringKramer.Passage.NeckScale
public import EyringKramer.GaussianIntegration.ExpBounds
import EyringKramer.Setting.SaddleSpectrum
import EyringKramer.Setting.SaddleTaylor
import EyringKramer.GaussianIntegration.Envelopes
import EyringKramer.Lib.Calculus.CubicTaylor
import EyringKramer.Lib.Gaussian.Quadratic
import EyringKramer.GaussianIntegration.Moments
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace
import TauCeti.Topology.Algebra.QuadraticForm.Continuity

/-!
# Signed cubic cancellation on the saddle axis

Restricts the cubic Taylor estimate to the saddle axis and uses signed cubic
cancellation to compare its neck integral with the Gaussian mass.
-/

public noncomputable section

open MeasureTheory Set Topology Matrix
open scoped RealInnerProductSpace

namespace EyringKramer

/-- Restriction of the saddle Taylor expansion to the canonical axis. -/
theorem saddle_axis_cubic_remainder {d : ℕ} (V : EKPotential d) :
    ∃ P : ℝ [×3]→L[ℝ] ℝ, ∃ C > 0, ∃ ρ > 0, ∀ s : ℝ, |s| ≤ ρ →
      |(V.U (V.z + s • saddleAxis V) - V.U V.z + saddleLongQuad V s) -
        P (fun _ => s)| ≤ C * ‖s‖ ^ 4 := by
  obtain ⟨_, _, _, _, _, he, _, _, _, _, heig, _, _⟩ := saddle_axis_canonical V
  obtain ⟨⟨O, hO⟩, _⟩ := saddle_taylor V
  have hOe : O (EuclideanSpace.single (saddleIdx V) 1) = saddleAxis V := by
    simpa only [one_smul] using hO.2
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    O.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (saddleIdx V) 1))
  let P := ((6 : ℝ)⁻¹ • iteratedFDeriv ℝ 3 V.U V.z).compContinuousLinearMap
    (fun _ : Fin 3 => L)
  have hP (s : ℝ) : P (fun _ => s) =
      iteratedFDeriv ℝ 3 V.U V.z (fun _ => s • saddleAxis V) / 6 := by
    norm_num [P, L, map_smul, hOe, Nat.factorial, div_eq_inv_mul]
  let D := fderiv ℝ (fderiv ℝ V.U) V.z
  have hD (x : EuclideanSpace ℝ (Fin d)) : D x x =
      WithLp.ofLp x ⬝ᵥ hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ WithLp.ofLp x :=
    fderiv_fderiv_apply_eq_dotProduct_hessianMatrix V.U V.isEKPotential.smooth V.z x x
  have hee : (saddleAxis V).ofLp ⬝ᵥ (saddleAxis V).ofLp = 1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, he, one_pow] using
      real_inner_self_eq_norm_sq (saddleAxis V)
  have hquad (s : ℝ) : D (s • saddleAxis V) (s • saddleAxis V) =
      -saddleLam V * s ^ 2 := by
    rw [hD, WithLp.ofLp_smul, Matrix.mulVec_smul, heig,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, hee]
    simp only [smul_eq_mul]
    ring
  have hquadone := hquad 1
  simp only [one_smul, one_pow, mul_one] at hquadone
  have hcrit : fderiv ℝ V.U V.z = 0 :=
    (V.isEKPotential.fderiv_eq_zero_iff V.z).mpr (Or.inr (Or.inr rfl))
  have hpoly (s : ℝ) : taylorValue V.U V.z 3 (s • saddleAxis V) =
      V.U V.z - saddleLongQuad V s + P (fun _ => s) := by
    rw [hP]
    simp only [taylorValue, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, iteratedFDeriv_two_apply,
      hcrit, zero_apply]
    norm_num [Nat.factorial, saddleLongQuad]
    rw [show fderiv ℝ (fderiv ℝ V.U) V.z (saddleAxis V) (saddleAxis V) =
      -saddleLam V from hquadone]
    ring
  obtain ⟨C, hC, _, hbound⟩ := cubic_taylor_remainder_bound V.U univ isOpen_univ
    (V.isEKPotential.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
    (Metric.closedBall V.z 1) (isCompact_closedBall _ _) (convex_closedBall _ _)
    (subset_univ _) V.z (Metric.mem_closedBall_self zero_le_one)
  refine ⟨P, C / 24, by positivity, 1, one_pos, fun s hs => ?_⟩
  have hn : ‖s • saddleAxis V‖ = |s| := by
    rw [norm_smul, Real.norm_eq_abs, he, mul_one]
  have hx : V.z + s • saddleAxis V ∈ Metric.closedBall V.z 1 := by
    simpa only [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hn] using hs
  have h := hbound _ hx
  rw [add_sub_cancel_left, hpoly, hn] at h
  rw [Real.norm_eq_abs]
  convert h using 1
  · congr 1
    ring
  · ring

/-- The neck integral on the canonical axis has relative error of order `ε`. -/
theorem saddle_axis_integral_ratio {d : ℕ} (V : EKPotential d) :
    ∃ r₀ > 0, ∀ r : {r : ℝ // IsNeckScale V r}, (r : ℝ) ≤ r₀ →
      ∃ K : ℝ, ∀ ε : Ioc (0 : ℝ) 1,
        |(∫ s in neckI V r, Real.exp (V.U (V.z + s • saddleAxis V) / ε)) /
          (Real.exp (V.U V.z / ε) * saddleI V ε) - 1| ≤ K * ε := by
  classical
  obtain ⟨_, _, _, _, _, _, _, _, _, hlam, _, _, _⟩ := saddle_axis_canonical V
  obtain ⟨P, C, _, ρ, hρ, htaylor⟩ := saddle_axis_cubic_remainder V
  let F : QuadraticForm ℝ ℝ := (saddleLam V / 2) • QuadraticMap.sq
  have hF (s : ℝ) : F s = saddleLongQuad V s := by
    simp only [F, smul_apply, smul_eq_mul, QuadraticMap.sq_apply,
      saddleLongQuad, pow_two]
  have hpos : F.PosDef := by
    intro s hs
    rw [hF, saddleLongQuad]
    exact mul_pos (half_pos hlam) (sq_pos_of_ne_zero hs)
  obtain ⟨D, hD, ⟨Kt, c, hc, htail⟩, henvelopes⟩ :=
    gaussian_integration_envelopes volume F hpos P C
  obtain ⟨δ, hδ, hδD⟩ := Metric.mem_nhds_iff.mp hD.mem_nhds
  let η := min ρ δ
  have hη : 0 < η := lt_min hρ hδ
  refine ⟨saddleLam V * η ^ 2 / 16, by positivity, fun r hr => ?_⟩
  have hsmall (s : ℝ) (hs : s ∈ neckI V r) : |s| < η := by
    change saddleLongQuad V s < 4 * (r : ℝ) at hs
    rw [saddleLongQuad] at hs
    have hsq : s ^ 2 < η ^ 2 := by
      apply (mul_lt_mul_iff_right₀ (half_pos hlam)).mp
      nlinarith only [hs, hr, mul_pos hlam (sq_pos_of_pos hη)]
    exact (sq_lt_sq₀ (abs_nonneg s) hη.le).mp (by rwa [sq_abs])
  have hL : 0 < neckL V r :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) r.property.pos) hlam)
  have hNball : neckI V r = Metric.ball 0 (neckL V r) := by
    rw [neckI_eq_Ioo V hlam, Real.ball_eq_Ioo]
    simp only [zero_add, zero_sub]
  have hN : IsGaussianDomain (neckI V r) :=
    hNball.symm ▸ isGaussianDomain_ball hL
  have hND : neckI V r ⊆ D := by
    intro s hs
    apply hδD
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using
      (hsmall s hs).trans_le (min_le_right _ _)
  let χ : ℝ → ℝ := (neckI V r).indicator (fun _ => 1)
  have hχ : IsGaussianCutoff χ := hN.isGaussianCutoff_indicator
  obtain ⟨Ke, he⟩ := (henvelopes χ hχ).1
  obtain ⟨c₀, hc₀, hlower⟩ := (gaussian_domain_moments volume F hpos D hD).1
  refine ⟨|Ke| + |Kt| / c, fun ε => ?_⟩
  let m := ∫ s in D, Real.exp (-F s / ε)
  let M := ∫ s : ℝ, Real.exp (-F s / ε)
  let p := ∫ s in neckI V r, Real.exp ((V.U (V.z + s • saddleAxis V) - V.U V.z) / ε)
  let G := fun τ s : ℝ => Real.exp (-F s / ε) *
    Real.exp ((P (fun _ => s) + τ * C * ‖s‖ ^ 4) / ε)
  have hε := ε.property.1
  have hεone := ε.property.2
  have hmi : 0 < m :=
    (mul_pos hc₀ (Real.rpow_pos_of_pos hε _)).trans_le (hlower ε hε hεone)
  have hfulli : Integrable (fun s : ℝ => Real.exp (-F s / ε)) := by
    convert integrable_exp_neg_mul_sq (div_pos (half_pos hlam) hε) using 1
    funext s
    rw [hF, saddleLongQuad]
    congr 1
    ring
  have hmM : m ≤ M :=
    setIntegral_le_integral hfulli (ae_of_all _ fun _ => (Real.exp_pos _).le)
  have hM : 0 < M := hmi.trans_le hmM
  have hInt (f : ℝ → ℝ) (hf : Continuous f) : IntegrableOn f (neckI V r) := by
    rw [neckI_eq_Ioo V hlam]
    exact hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hPcont : Continuous (fun s : ℝ => P (fun _ => s)) :=
    P.cont.comp (continuous_pi fun _ => continuous_id)
  have hGi (τ : ℝ) : IntegrableOn (G τ) (neckI V r) := by
    apply hInt
    exact ((F.continuous.neg.div_const ε).rexp).mul
      ((hPcont.add ((continuous_norm.pow 4).const_mul (τ * C))).div_const ε).rexp
  have hpi : IntegrableOn
      (fun s => Real.exp ((V.U (V.z + s • saddleAxis V) - V.U V.z) / ε))
      (neckI V r) := by
    apply hInt
    exact (((V.isEKPotential.smooth.continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).sub
        continuous_const).div_const ε).rexp
  have hrestrict (τ : ℝ) :
      (∫ s in D, χ s * Real.exp (-F s / ε) *
        Real.exp ((P (fun _ => s) + τ * C * ‖s‖ ^ 4) / ε)) =
          ∫ s in neckI V r, G τ s := by
    calc
      _ = ∫ s in D, (neckI V r).indicator (G τ) s := by
        apply setIntegral_congr_fun hD.measurableSet
        intro s _
        by_cases hs : s ∈ neckI V r <;>
          simp only [χ, indicator, hs, ite_true, ite_false, one_mul, zero_mul, G]
      _ = _ := by
        rw [setIntegral_indicator hN.measurableSet, inter_eq_right.mpr hND]
  have hbounds (τ : ℝ) (hτ : τ = 1 ∨ τ = -1) :
      |(∫ s in neckI V r, G τ s) / m - 1| ≤ Ke * (ε : ℝ) := by
    have h := (he τ hτ).1 1 (Or.inl rfl) ε hε hεone
    simp only [one_mul] at h
    rw [hrestrict] at h
    exact h
  have hpoint (s : ℝ) (hs : s ∈ neckI V r) :
      G (-1) s ≤ Real.exp ((V.U (V.z + s • saddleAxis V) - V.U V.z) / ε) ∧
        Real.exp ((V.U (V.z + s • saddleAxis V) - V.U V.z) / ε) ≤ G 1 s := by
    have h := abs_le.mp (htaylor s ((hsmall s hs).le.trans (min_le_left _ _)))
    dsimp only [G]
    rw [← Real.exp_add, ← Real.exp_add, ← add_div, ← add_div, hF]
    constructor <;> apply Real.exp_le_exp.mpr <;>
      apply div_le_div_of_nonneg_right _ hε.le <;> linarith only [h.1, h.2]
  have hpLower := setIntegral_mono_on (hGi (-1)) hpi hN.measurableSet
    (fun s hs => (hpoint s hs).1)
  have hpUpper := setIntegral_mono_on hpi (hGi 1) hN.measurableSet
    (fun s hs => (hpoint s hs).2)
  have hmean : |p / m - 1| ≤ Ke * (ε : ℝ) := by
    have hlo := (abs_le.mp (hbounds (-1) (Or.inr rfl))).1
    have hhi := (abs_le.mp (hbounds 1 (Or.inl rfl))).2
    have hdivlo := div_le_div_of_nonneg_right hpLower hmi.le
    have hdivhi := div_le_div_of_nonneg_right hpUpper hmi.le
    exact abs_le.mpr ⟨by linarith only [hlo, hdivlo], by linarith only [hhi, hdivhi]⟩
  rw [div_sub_one hmi.ne', abs_div, abs_of_pos hmi] at hmean
  have hpm := (div_le_iff₀ hmi).mp hmean
  have hpm' : |p - m| ≤ |Ke| * (ε : ℝ) * M :=
    hpm.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self Ke) hε.le) hmi.le).trans
        (mul_le_mul_of_nonneg_left hmM (by positivity)))
  have hexp := exp_neg_div_le_div hc hε
  have ht := htail ε hε hεone
  change |m - M| ≤ Kt * Real.exp (-c / (ε : ℝ)) * M at ht
  have ht' : |m - M| ≤ |Kt| / c * (ε : ℝ) * M := by
    calc
      _ ≤ |Kt| * Real.exp (-c / (ε : ℝ)) * M := ht.trans (by gcongr; exact le_abs_self Kt)
      _ ≤ |Kt| * ((ε : ℝ) / c) * M := by gcongr
      _ = _ := by ring
  have herr : |p - M| ≤ (|Ke| + |Kt| / c) * (ε : ℝ) * M := by
    calc
      _ = |(p - m) + (m - M)| := by congr 1; ring
      _ ≤ |p - m| + |m - M| := abs_add_le _ _
      _ ≤ |Ke| * (ε : ℝ) * M + |Kt| / c * (ε : ℝ) * M := add_le_add hpm' ht'
      _ = _ := by ring
  have hactual : (∫ s in neckI V r, Real.exp (V.U (V.z + s • saddleAxis V) / ε)) =
      Real.exp (V.U V.z / ε) * p := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun hN.measurableSet
    intro s _
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hactual]
  have hIM : saddleI V ε = M := by
    rw [saddleI_eq]
    simp only [M, hF]
  rw [hIM, mul_div_mul_left _ _ (Real.exp_pos _).ne',
    div_sub_one hM.ne', abs_div, abs_of_pos hM]
  exact (div_le_iff₀ hM).mpr herr

/-- A linear lower bound for the saddle Gaussian mass on `0 < ε ≤ 1`. -/
theorem saddleI_linear_lower {d : ℕ} (V : EKPotential d) :
    ∃ b > 0, ∀ ε : Ioc (0 : ℝ) 1, 0 < saddleI V ε ∧ b * (ε : ℝ) ≤ saddleI V ε := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hlam, _, _, _⟩ := saddle_axis_canonical V
  let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ => saddleLam V)
  have hS : S.PosDef := Matrix.posDef_diagonal_iff.mpr (fun _ => hlam)
  let b := quadraticNormalization S 1
  have hb : 0 < b :=
    ((quadratic_gaussian_integral_and_l2_bound S hS).1 1 zero_lt_one).2.1
  refine ⟨b, hb, fun ε => ?_⟩
  have h := (quadratic_gaussian_integral_and_l2_bound S hS).1 ε ε.property.1
  let f : ℝ → ℝ := fun s => Real.exp (-saddleLongQuad V s / ε)
  have he (x : EuclideanSpace ℝ (Fin 1)) : f (x 0) = quadraticDensity S ε x := by
    change Real.exp (-(saddleLam V / 2 * x 0 ^ 2) / (ε : ℝ)) = _
    simp only [quadraticDensity, quadraticPhase, Fin.sum_univ_one, S, Matrix.diagonal_apply_eq]
    congr 2
    ring
  have hieq : saddleI V ε = quadraticNormalization S ε := by
    calc
      saddleI V ε = ∫ s, f s := saddleI_eq V ε
      _ = ∫ x : EuclideanSpace ℝ (Fin 1), f (x 0) :=
        ((TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)).integral_comp
          (TauCeti.measurableEmbedding_euclideanSpace_proj (0 : Fin 1)) f).symm
      _ = ∫ x, quadraticDensity S ε x := integral_congr_ae (ae_of_all _ he)
      _ = quadraticNormalization S ε := h.2.2
  have hscale : quadraticNormalization S ε = b * (ε : ℝ) ^ (1 / 2 : ℝ) := by
    dsimp only [b, quadraticNormalization]
    norm_num only [Nat.cast_one]
    change (2 * Real.pi * (ε : ℝ)) ^ (1 / 2 : ℝ) / Real.sqrt S.det =
      ((2 * Real.pi * 1) ^ (1 / 2 : ℝ) / Real.sqrt S.det) * (ε : ℝ) ^ (1 / 2 : ℝ)
    rw [Real.mul_rpow (show 0 ≤ 2 * Real.pi by positivity) ε.property.1.le, mul_one]
    ring
  have hεpow : (ε : ℝ) ≤ (ε : ℝ) ^ (1 / 2 : ℝ) :=
    Real.self_le_rpow_of_le_one ε.property.1.le ε.property.2 (by norm_num)
  rw [hieq]
  refine ⟨h.2.1, ?_⟩
  rw [hscale]
  exact mul_le_mul_of_nonneg_left hεpow hb.le

end EyringKramer
