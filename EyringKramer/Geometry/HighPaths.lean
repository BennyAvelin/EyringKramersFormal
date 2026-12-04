/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Geometry.Integrals
public import EyringKramer.Frozen.Defs.SaddleI
import EyringKramer.Setting.Assumptions
import EyringKramer.Setting.SaddleTaylor
import EyringKramer.Lib.Gaussian.Quadratic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Weighted length of high paths
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace EyringKramer

/-- Take the first upper-level hit and the last lower-level hit before it. -/
private theorem exists_band_crossing {F : ℝ → ℝ} {T low high : ℝ}
    (hT : 0 ≤ T) (hF : ContinuousOn F (Icc 0 T))
    (hstart : F 0 < low) (hlevels : low < high) (hhit : F T = high) :
    ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ T ∧ F a = low ∧ F b = high ∧
      MapsTo F (Icc a b) (Icc low high) := by
  let upper := Icc 0 T ∩ F ⁻¹' {high}
  have hUpper : IsCompact upper := isCompact_Icc.of_isClosed_subset
    (hF.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨b, hb, hbMin⟩ := hUpper.exists_isMinOn
    ⟨T, right_mem_Icc.mpr hT, hhit⟩ continuousOn_id
  have hbLevel : F b = high := hb.2
  have hFb := hF.mono (Icc_subset_Icc_right hb.1.2)
  obtain ⟨s, hs, hsLevel⟩ := intermediate_value_Icc hb.1.1 hFb
    (show low ∈ Icc (F 0) (F b) from ⟨hstart.le, hlevels.le.trans hbLevel.symm.le⟩)
  let lower := Icc 0 b ∩ F ⁻¹' {low}
  have hLower : IsCompact lower := isCompact_Icc.of_isClosed_subset
    (hFb.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨a, ha, haMax⟩ := hLower.exists_isMaxOn ⟨s, hs, hsLevel⟩ continuousOn_id
  have haLevel : F a = low := ha.2
  have hab : a < b := ha.1.2.lt_of_ne (by
    intro heq
    exact hlevels.ne (haLevel.symm.trans ((congrArg F heq).trans hbLevel)))
  refine ⟨a, b, ha.1.1, hab, hb.1.2, haLevel, hbLevel, fun t ht => ⟨?_, ?_⟩⟩
  · by_contra! hlow
    have hFtb := hFb.mono (Icc_subset_Icc_left (ha.1.1.trans ht.1))
    obtain ⟨u, hu, huLevel⟩ := intermediate_value_Icc ht.2 hFtb
      (show low ∈ Icc (F t) (F b) from ⟨hlow.le, hlevels.le.trans hbLevel.symm.le⟩)
    have hua := isMaxOn_iff.mp haMax u ⟨⟨ha.1.1.trans (ht.1.trans hu.1), hu.2⟩, huLevel⟩
    have hut : u = t := le_antisymm (hua.trans ht.1) hu.1
    exact hlow.ne (hut ▸ huLevel)
  · by_contra! hhigh
    have hbne : t ≠ b := by
      intro heq
      exact hhigh.ne ((congrArg F heq).trans hbLevel).symm
    have hF0t := hFb.mono (Icc_subset_Icc_right ht.2)
    obtain ⟨u, hu, huLevel⟩ := intermediate_value_Icc (ha.1.1.trans ht.1) hF0t
      (show high ∈ Icc (F 0) (F t) from ⟨(hstart.trans hlevels).le, hhigh.le⟩)
    have hbu := isMinOn_iff.mp hbMin u ⟨⟨hu.1, hu.2.trans (ht.2.trans hb.1.2)⟩, huLevel⟩
    exact (hbu.trans hu.2).not_gt (ht.2.lt_of_ne hbne)

private theorem ofReal_dist_le_pathLength {d : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin d)}
    {a b : ℝ} (hab : a ≤ b) (hγ : AbsolutelyContinuousOnInterval γ a b) :
    ENNReal.ofReal (dist (γ b) (γ a)) ≤ pathLength γ a b := by
  have hi := hγ.intervalIntegrable_deriv_of_finiteDimensional
  have hle : dist (γ b) (γ a) ≤ ∫ t in a..b, ‖deriv γ t‖ := by
    rw [dist_eq_norm, ← hγ.integral_deriv_eq_sub_of_finiteDimensional]
    exact intervalIntegral.norm_integral_le_integral_norm hab
  refine (ENNReal.ofReal_le_ofReal hle).trans_eq ?_
  rw [intervalIntegral.integral_of_le hab,
    ofReal_integral_eq_lintegral_ofReal hi.norm.1 (ae_of_all _ fun _ => norm_nonneg _),
    restrict_Ioc_eq_restrict_Icc]
  simp only [pathLength, ofReal_norm]

/-- Every joining path reaching the upper energy level crosses the intervening band with a
uniform positive length. For small temperature its weighted length dominates the saddle model. -/
theorem high_path_weighted_length_lower {d : ℕ} {V : EKPotential d} (Tm : Terminals V)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ c > 0, ∃ ε₀ > 0,
      (∀ γ : ℝ → EuclideanSpace ℝ (Fin d), IsPiecewiseC1 γ → γ 0 ∈ Tm.A → γ 1 ∈ Tm.B →
        (∃ t ∈ Icc (0 : ℝ) 1, V.U (γ t) = V.U V.z + δ) →
        ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
          (∀ t ∈ Icc a b, V.U (γ t) ∈ Icc (V.U V.z + δ / 2) (V.U V.z + δ)) ∧
          ENNReal.ofReal c ≤ pathLength γ a b) ∧
      ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        ∀ γ : ℝ → EuclideanSpace ℝ (Fin d), IsPiecewiseC1 γ → γ 0 ∈ Tm.A → γ 1 ∈ Tm.B →
        (∃ t ∈ Icc (0 : ℝ) 1, V.U (γ t) = V.U V.z + δ) →
        ENNReal.ofReal (c * Real.exp ((V.U V.z + δ / 2) / ε)) ≤
          pathWeightedLength V ε γ 0 1 ∧
        ENNReal.ofReal (Real.exp (V.U V.z / ε) * saddleI V ε) ≤
          pathWeightedLength V ε γ 0 1 := by
  let low := V.U V.z + δ / 2
  let high := V.U V.z + δ
  have hhalf : 0 < δ / 2 := half_pos hδ
  have hlevels : low < high := by dsimp [low, high]; linarith only [hδ]
  have hU := (potential_assumptions V).smooth
  obtain ⟨q, hq, C, hC⟩ := (potential_assumptions V).quadratic_lower
  let R := Real.sqrt (max 0 ((high + C) / q))
  have hball {x : EuclideanSpace ℝ (Fin d)} (hx : V.U x ≤ high) :
      x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R := by
    rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) (le_max_left _ _)]
    apply le_max_of_le_right
    exact (le_div_iff₀' hq).2 (by linarith only [hC x, hx])
  obtain ⟨K, hK⟩ := hU.contDiffOn.exists_lipschitzOnWith (by simp)
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin d)) R) (isCompact_closedBall _ _)
  let c : ℝ := (δ / 2) / ((K : ℝ) + 1)
  have hc : 0 < c := div_pos hhalf (by positivity)
  have hcross (γ : ℝ → EuclideanSpace ℝ (Fin d)) (hγ : IsPiecewiseC1 γ)
      (hA : γ 0 ∈ Tm.A) (hhit : ∃ T ∈ Icc (0 : ℝ) 1, V.U (γ T) = high) :
      ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
        (∀ t ∈ Icc a b, V.U (γ t) ∈ Icc low high) ∧
        ENNReal.ofReal c ≤ pathLength γ a b := by
    have hAC := hγ.absolutelyContinuousOnInterval
    obtain ⟨T, hT, hTLevel⟩ := hhit
    have hF : ContinuousOn (fun t => V.U (γ t)) (Icc 0 T) := by
      have hcont := hAC.continuousOn
      rw [uIcc_of_le zero_le_one] at hcont
      exact hU.continuous.comp_continuousOn (hcont.mono (Icc_subset_Icc_right hT.2))
    have hAlevel : V.U (γ 0) < V.U V.z :=
      connectedComponentIn_subset {x | V.U x < V.U V.z} V.mA (Tm.subset_wellA hA)
    have hstart : V.U (γ 0) < low := hAlevel.trans (lt_add_of_pos_right _ hhalf)
    obtain ⟨a, b, ha, hab, hb, haLevel, hbLevel, hband⟩ :=
      exists_band_crossing hT.1 hF hstart hlevels hTLevel
    have hba := hb.trans hT.2
    have hACab : AbsolutelyContinuousOnInterval γ a b := hAC.mono (by
      rw [uIcc_of_le hab.le, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc ha hba)
    have hdist := hK.dist_le_mul (γ b) (hball (le_of_eq hbLevel))
      (γ a) (hball (haLevel.le.trans hlevels.le))
    have hgap : δ / 2 ≤ (K : ℝ) * dist (γ b) (γ a) := by
      rw [Real.dist_eq, hbLevel, haLevel,
        show high - low = δ / 2 by dsimp [high, low]; ring,
        abs_of_pos hhalf] at hdist
      exact hdist
    have hcDist : c ≤ dist (γ b) (γ a) :=
      (div_le_iff₀' (by positivity)).2 (hgap.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg))
    exact ⟨a, b, ha, hab, hba, hband,
      (ENNReal.ofReal_le_ofReal hcDist).trans (ofReal_dist_le_pathLength hab.le hACab)⟩
  have hLam := (saddle_precision_posDef V).1.1
  let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (fun _ => saddleLam V)
  have hS : S.PosDef := Matrix.posDef_diagonal_iff.mpr (fun _ => hLam)
  obtain ⟨hGaussianInt, hGaussianPos, hGaussianValue⟩ :=
    (quadratic_gaussian_integral_and_l2_bound S hS).1 1 zero_lt_one
  let M := quadraticNormalization S 1
  have hM : 0 ≤ M := hGaussianPos.le
  let majorant : ℝ → ℝ := fun s => Real.exp (-(saddleLam V / 2 * s ^ 2))
  have hphase (x : EuclideanSpace ℝ (Fin 1)) :
      majorant (x 0) = quadraticDensity S 1 x := by
    dsimp only [majorant]
    simp only [quadraticDensity, quadraticPhase, Fin.sum_univ_one, S,
      Matrix.diagonal_apply_eq, div_one]
    congr 2
    ring
  have hMajorantInt : Integrable majorant := by
    rw [← (TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)).integrable_comp_emb
      (TauCeti.measurableEmbedding_euclideanSpace_proj (0 : Fin 1))]
    simpa only [Function.comp_def, EuclideanSpace.coe_proj, hphase] using hGaussianInt
  have hMajorantValue : (∫ s, majorant s) = M := by
    calc
      (∫ s, majorant s) = ∫ x : EuclideanSpace ℝ (Fin 1), majorant (x 0) :=
        ((TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)).integral_comp
          (TauCeti.measurableEmbedding_euclideanSpace_proj (0 : Fin 1)) majorant).symm
      _ = ∫ x, quadraticDensity S 1 x := integral_congr_ae (ae_of_all _ hphase)
      _ = M := hGaussianValue
  have hI (ε : Ioc (0 : ℝ) 1) : saddleI V ε ≤ M := by
    rw [saddleI, ← hMajorantValue]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
      hMajorantInt (ae_of_all _ fun s => ?_)
    apply Real.exp_le_exp.mpr
    have hneg : -(saddleLam V / 2 * s ^ 2) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg (half_pos hLam).le (sq_nonneg s))
    exact (div_le_iff₀ ε.property.1).2 (le_mul_of_le_one_right hneg ε.property.2)
  let N := M / c + 1
  have hN : 0 < N := by dsimp [N]; positivity
  let ε₀ := (δ / 2) / N
  refine ⟨c, hc, ε₀, div_pos hhalf hN, fun γ hγ hA _ hhit => hcross γ hγ hA hhit, ?_⟩
  intro ε hε₀ γ hγ hA _ hhit
  have hε := ε.property.1
  obtain ⟨a, b, ha, _, hb, hband, hlength⟩ := hcross γ hγ hA hhit
  let w := ENNReal.ofReal (Real.exp (low / (ε : ℝ)))
  have hweight : ENNReal.ofReal (c * Real.exp (low / ε)) ≤ pathWeightedLength V ε γ 0 1 := by
    calc
      ENNReal.ofReal (c * Real.exp (low / ε)) = w * ENNReal.ofReal c := by
        rw [ENNReal.ofReal_mul hc.le, mul_comm]
      _ ≤ w * pathLength γ a b := by gcongr
      _ = ∫⁻ t in Icc a b, w * ‖deriv γ t‖ₑ :=
        (lintegral_const_mul' w _ ENNReal.ofReal_ne_top).symm
      _ ≤ pathWeightedLength V ε γ a b := by
        apply setLIntegral_mono' measurableSet_Icc
        intro t ht
        exact mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (hband t ht).1 hε.le))) zero_le
      _ ≤ pathWeightedLength V ε γ 0 1 := lintegral_mono_set (Icc_subset_Icc ha hb)
  refine ⟨hweight, (ENNReal.ofReal_le_ofReal ?_).trans hweight⟩
  have hNle : N ≤ (δ / 2) / (ε : ℝ) := by
    apply (le_div_iff₀ hε).2
    exact (le_div_iff₀' hN).1 hε₀
  have hMle : M ≤ c * Real.exp ((δ / 2) / (ε : ℝ)) := by
    rw [mul_comm c, ← div_le_iff₀ hc]
    exact (le_add_of_nonneg_right zero_le_one : M / c ≤ N).trans
      (hNle.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
  calc
    Real.exp (V.U V.z / ε) * saddleI V ε ≤
        Real.exp (V.U V.z / ε) * (c * Real.exp ((δ / 2) / (ε : ℝ))) :=
      mul_le_mul_of_nonneg_left ((hI ε).trans hMle) (Real.exp_pos _).le
    _ = c * Real.exp (low / ε) := by
      rw [show low / (ε : ℝ) = V.U V.z / ε + (δ / 2) / (ε : ℝ) by exact add_div ..,
        Real.exp_add, mul_left_comm]

end EyringKramer

end
