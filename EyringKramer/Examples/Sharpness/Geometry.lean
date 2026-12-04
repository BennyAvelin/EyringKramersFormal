/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.Construction
public import EyringKramer.Examples.Sharpness.GeometryCoordinates
import EyringKramer.Examples.Sharpness.Capacity
import EyringKramer.Examples.Sharpness.CompetitorErrors
import EyringKramer.Passage.NeckScale
import EyringKramer.Examples.Sharpness.GeometryGaussian
import EyringKramer.Examples.Sharpness.GeometryDistance
import EyringKramer.Examples.Sharpness.GeometryArea
import EyringKramer.Examples.Sharpness.Neck
import EyringKramer.Geometry.TubeAxisCalculus
import EyringKramer.Geometry.AxisGaussian
import EyringKramer.Geometry.AreaUpper
import EyringKramer.Geometry.ProjectedWeight
import EyringKramer.Geometry.TubeProjection
import EyringKramer.Lib.Geometry.AreaFormula
import EyringKramer.Setting.ModelIntegrals
import EyringKramer.Setting.SaddleTaylor
import EyringKramer.Passage.Profile
import EyringKramer.Passage.SaddlePassage
import Mathlib.Tactic.Ring

/-! # Exact geometric envelopes and exponential errors for the coupled example

For sufficiently small terminals, the weighted distance and minimum cut agree with
their respective Gaussian saddle expressions up to exponentially small relative
errors. The first-order capacity correction persists when normalized by these
geometric quantities.
-/

public section

open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace EyringKramer.Sharpness

/-- The quadratic bounds on the exact neck are attained on the longitudinal axis and
the central transverse cut, respectively. -/
theorem exact_neck_envelopes (M : Model) (l t : ℝ) (hD : IsExactRectangle M l t) :
    (∀ x ∈ rectangle l t,
      M.V.U M.V.z - M.profile.a * (x 0) ^ 2 / 2 ≤ M.V.U x ∧
        M.V.U x ≤ M.V.U M.V.z + M.b * (x 1) ^ 2 / 2) ∧
    (∀ s : ℝ, |s| < l → M.V.U (point s 0) = M.V.U M.V.z - M.profile.a * s ^ 2 / 2) ∧
    (∀ y : ℝ, |y| < t → M.V.U (point 0 y) = M.V.U M.V.z + M.b * y ^ 2 / 2) := by
  obtain ⟨hl, ht, hExact⟩ := hD
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨hvalue, _, hsmall⟩ := hExact x (subset_closure hx)
    rw [hvalue]
    constructor
    · have hquad : 0 ≤ M.b * (x 1) ^ 2 / 2 :=
        div_nonneg (mul_nonneg M.b_pos.le (sq_nonneg _)) zero_le_two
      have hquartic : 0 ≤ M.c * (x 0) ^ 2 * (x 1) ^ 2 :=
        mul_nonneg (mul_nonneg M.c_pos.le (sq_nonneg _)) (sq_nonneg _)
      exact (le_add_of_nonneg_right hquad).trans (le_add_of_nonneg_right hquartic)
    · calc
        _ = M.V.U M.V.z + M.b * (x 1) ^ 2 / 2 +
              (M.c * (x 1) ^ 2 - M.profile.a / 2) * (x 0) ^ 2 := by ring
        _ ≤ _ := add_le_of_nonpos_right
          (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsmall.le) (sq_nonneg _))
  · intro s hs
    have hx : point s 0 ∈ rectangle l t :=
      ⟨hs, show |(0 : ℝ)| < t from by simpa only [abs_zero] using ht⟩
    simpa only [point, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_pow two_ne_zero, mul_zero, zero_div, add_zero] using
      (hExact (point s 0) (subset_closure hx)).1
  · intro y hy
    have hx : point 0 y ∈ rectangle l t :=
      ⟨show |(0 : ℝ)| < l from by simpa only [abs_zero] using hl, hy⟩
    simpa only [point, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_pow two_ne_zero, mul_zero, zero_div, sub_zero, zero_mul, add_zero] using
      (hExact (point 0 y) (subset_closure hx)).1

private theorem exact_axis_integral_upper (M : Model) {l t : ℝ}
    (hD : IsExactRectangle M l t) (r : {r : ℝ // IsNeckScale M.V r})
    (hbox : closure (neckBox M.V r) ⊆ rectangle l t) (ε : Ioc (0 : ℝ) 1) :
    (∫ s in neckI M.V r, Real.exp (M.V.U (M.V.z + s • saddleAxis M.V) / ε)) ≤
      Real.exp (M.V.U M.V.z / ε) * saddleI M.V ε := by
  have haxis (s : ℝ) (hs : s ∈ neckI M.V r) :
      M.V.U (M.V.z + s • saddleAxis M.V) =
        M.V.U M.V.z - saddleLongQuad M.V s := by
    have hmem : point s 0 ∈ rectangle l t := by
      apply hbox
      apply subset_closure
      constructor
      · have heq : saddleS M.V (point s 0) = s := by
          rw [Competitor.saddleS_eq_apply_zero]
          rfl
        rw [heq]
        exact hs.trans (by linarith only [r.property.pos])
      · rw [Competitor.saddleY_eq_point, Competitor.transverse_quad]
        simpa [point] using mul_pos (by norm_num : (0 : ℝ) < 2) r.property.pos
    rw [model_axis_point, (exact_neck_envelopes M l t hD).2.1 s hmem.1,
      saddleLongQuad, (saddle_data M).1]
    ring
  have heq : (∫ s in neckI M.V r,
      Real.exp (M.V.U (M.V.z + s • saddleAxis M.V) / ε)) =
      Real.exp (M.V.U M.V.z / ε) *
        ∫ s in neckI M.V r, Real.exp (-saddleLongQuad M.V s / ε) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun (by
      rw [neckI_eq_Ioo M.V (saddle_witness M).1]
      exact measurableSet_Ioo)
    intro s hs
    dsimp only
    rw [haxis s hs, sub_div, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, neg_div]
  rw [heq, saddleI_eq]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hi : Integrable (fun s : ℝ => Real.exp (-saddleLongQuad M.V s / ε)) := by
    have hphase (s : ℝ) : -saddleLongQuad M.V s / (ε : ℝ) =
        -(M.profile.a / (2 * (ε : ℝ))) * s ^ 2 := by
      rw [saddleLongQuad, (saddle_data M).1]
      ring
    simp only [hphase]
    exact integrable_exp_neg_mul_sq
      (div_pos M.profile.a_pos (mul_pos two_pos ε.property.1))
  exact setIntegral_le_integral hi (ae_of_all _ fun _ => (Real.exp_pos _).le)

/-- The exact axis and the access gap give an exponentially accurate distance upper bound. -/
private theorem exact_distance_upper (M : Model) {l t : ℝ} (hD : IsExactRectangle M l t)
    {Tm : Terminals M.V} (r : {r : ℝ // IsNeckScale M.V r})
    (hbox : closure (neckBox M.V r) ⊆ rectangle l t) {ς : ℝ}
    (hς : IsWellAOrientation M.V ς) (T : AccessTube M.V Tm r ς) :
    ∃ C > 0, ∃ δ > 0, ∀ ε : Ioc (0 : ℝ) 1,
      weightedDist Tm ε ≤ ENNReal.ofReal
        ((Real.exp (M.V.U M.V.z / ε) * saddleI M.V ε) *
          (1 + C * Real.exp (-δ / (ε : ℝ)))) := by
  obtain ⟨A, hA, haccess⟩ := tube_axis_access_gap_bound r.property T
  obtain ⟨K, hK, hgap⟩ := exponential_gap_over_sqrt M.profile.a_pos T.δa_pos
  obtain ⟨_, _, hreg, hleft, hright⟩ := tube_axis_regular r.property T
  refine ⟨A * K + 1, by positivity, T.δa / 2, half_pos T.δa_pos, fun ε => ?_⟩
  have hM : 0 ≤ Real.exp (M.V.U M.V.z / ε) * saddleI M.V ε := by
    rw [(Competitor.gaussian_normalizations M ε).1]
    positivity
  have hacc : tubeAxisAccessLength T ε ≤ ENNReal.ofReal
      ((Real.exp (M.V.U M.V.z / ε) * saddleI M.V ε) *
        (A * K * Real.exp (-(T.δa / 2) / (ε : ℝ)))) := by
    apply (haccess ε).trans
    apply ENNReal.ofReal_le_ofReal
    rw [sub_div, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg,
      (Competitor.gaussian_normalizations M ε).1, neg_div]
    calc
      _ = (A * Real.exp (M.V.U M.V.z / ε)) * Real.exp (-T.δa / (ε : ℝ)) := by
        simp only [neg_div]
        ring
      _ ≤ (A * Real.exp (M.V.U M.V.z / ε)) *
          (Real.sqrt (2 * Real.pi * ε / M.profile.a) * K *
            Real.exp (-(T.δa / 2) / (ε : ℝ))) :=
        mul_le_mul_of_nonneg_left (hgap ε) (mul_nonneg hA (Real.exp_pos _).le)
      _ = _ := by
        simp only [neg_div]
        ring
  rw [weightedDist_eq_iInf_pathWeightedLength]
  apply iInf_le_of_le (tubeAxis T)
  apply iInf_le_of_le ⟨hreg, hleft, hright⟩
  rw [tube_axis_length_split r.property hς T ε]
  calc
    _ ≤ ENNReal.ofReal ((Real.exp (M.V.U M.V.z / ε) * saddleI M.V ε) *
          (A * K * Real.exp (-(T.δa / 2) / (ε : ℝ)))) +
        ENNReal.ofReal (Real.exp (M.V.U M.V.z / ε) * saddleI M.V ε) :=
      add_le_add hacc (ENNReal.ofReal_le_ofReal (exact_axis_integral_upper M hD r hbox ε))
    _ = ENNReal.ofReal ((Real.exp (M.V.U M.V.z / ε) * saddleI M.V ε) *
          (1 + A * K * Real.exp (-(T.δa / 2) / (ε : ℝ)))) := by
      rw [← ENNReal.ofReal_add (by positivity) hM]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le) 1) hM)

/-- The exact central cut and the compact exterior give an exponential area upper bound. -/
private theorem exact_area_upper (M : Model) (Tm : Terminals M.V) :
    ∃ R > 0, ∀ r : {r : ℝ // IsNeckScale M.V r}, (r : ℝ) ≤ R →
      ∀ ς : ℝ, IsWellAOrientation M.V ς → ∀ p : ℝ → ℝ,
        IsNeckProfile (neckj M.V r) p → ∀ _Z : Separator M.V Tm r ς p,
          ∃ C > 0, ∃ δ > 0, ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            minCut Tm ε ≤ ENNReal.ofReal
              ((Real.exp (-M.V.U M.V.z / ε) * saddleZ M.V ε) *
                (1 + C * Real.exp (-δ / (ε : ℝ)))) := by
  obtain ⟨R, hR, hupper⟩ := separator_half_level_area_upper Tm
  refine ⟨R, hR, fun r hr ς hς p hp Z => ?_⟩
  obtain ⟨_, _, _, _, K, ε₀, hε₀, hbound⟩ := hupper r hr ς hς p hp Z
  obtain ⟨L, hL, hgap⟩ := exponential_gap_over_sqrt M.b_pos Z.δs_pos
  refine ⟨|K| * L + 1, by positivity, Z.δs / 2, half_pos Z.δs_pos,
    ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨hi, htotal⟩ := model_transverse_gaussian M ε
  have hslice : (∫ y in neckY M.V r,
      Real.exp (-M.V.U (M.V.z + (y : EuclideanSpace ℝ (Fin 2))) / ε)) ≤
      Real.exp (-M.V.U M.V.z / ε) * saddleZ M.V ε := by
    simp_rw [model_central_potential, neg_add, add_div, Real.exp_add]
    rw [integral_const_mul, ← htotal]
    exact mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hi (ae_of_all _ fun _ => (Real.exp_pos _).le))
      (Real.exp_pos _).le
  have hM : 0 ≤ Real.exp (-M.V.U M.V.z / ε) * saddleZ M.V ε := by
    rw [(Competitor.gaussian_normalizations M ε).2]
    positivity
  have houter : K * Real.exp (-(M.V.U M.V.z + Z.δs) / ε) ≤
      (Real.exp (-M.V.U M.V.z / ε) * saddleZ M.V ε) *
        (|K| * L * Real.exp (-(Z.δs / 2) / (ε : ℝ))) := by
    rw [neg_add, add_div, Real.exp_add, (Competitor.gaussian_normalizations M ε).2]
    calc
      _ ≤ |K| * (Real.exp (-M.V.U M.V.z / ε) * Real.exp (-Z.δs / (ε : ℝ))) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
      _ = (|K| * Real.exp (-M.V.U M.V.z / ε)) * Real.exp (-Z.δs / (ε : ℝ)) := by
        ring
      _ ≤ (|K| * Real.exp (-M.V.U M.V.z / ε)) *
          (Real.sqrt (2 * Real.pi * ε / M.b) * L *
            Real.exp (-(Z.δs / 2) / (ε : ℝ))) :=
        mul_le_mul_of_nonneg_left (hgap ε) (by positivity)
      _ = _ := by ring
  obtain ⟨hcut, harea, _⟩ := hbound ε hε
  apply hcut.trans (harea.trans (ENNReal.ofReal_le_ofReal ?_))
  calc
    _ ≤ (Real.exp (-M.V.U M.V.z / ε) * saddleZ M.V ε) +
        (Real.exp (-M.V.U M.V.z / ε) * saddleZ M.V ε) *
          (|K| * L * Real.exp (-(Z.δs / 2) / (ε : ℝ))) := add_le_add hslice houter
    _ = (Real.exp (-M.V.U M.V.z / ε) * saddleZ M.V ε) *
        (1 + |K| * L * Real.exp (-(Z.δs / 2) / (ε : ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (Real.exp_pos _).le) 1) hM

/-- Every joining path crosses a fixed exact quadratic interval. -/
private theorem exact_distance_lower (M : Model) {l t : ℝ} (hD : IsExactRectangle M l t)
    (Tm : Terminals M.V)
    (hA : Tm.A ⊆ Metric.ball M.V.mA (1 / 4))
    (hB : Tm.B ⊆ Metric.ball M.V.mB (1 / 4)) :
    ∃ C > 0, ∃ δ > 0, ∀ ε : Ioc (0 : ℝ) 1,
      ENNReal.ofReal ((Real.exp (M.V.U M.V.z / ε) * saddleI M.V ε) *
        (1 - C * Real.exp (-δ / (ε : ℝ)))) ≤ weightedDist Tm ε := by
  let j := min (l / 2) (1 / 2)
  have hj : 0 < j := lt_min (half_pos hD.1) (by norm_num)
  have hjl : j < l := (min_le_left _ _).trans_lt (half_lt_self hD.1)
  have hjhalf : j ≤ 1 / 2 := min_le_right _ _
  have hlocal (s : ℝ) (hs : |s| ≤ j) :
      M.profile.W s = M.V.U M.V.z - M.profile.a * s ^ 2 / 2 := by
    have h := (exact_neck_envelopes M l t hD).2.1 s (hs.trans_lt hjl)
    simpa only [M.potential_eq, potential, point, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_pow two_ne_zero, mul_zero,
      zero_div, add_zero] using h
  obtain ⟨C, hC, δ, hδ, htail⟩ :=
    gaussian_interval_relative_truncation M.profile.a_pos hj
  refine ⟨C, hC, δ, hδ, fun ε => ?_⟩
  have hε := ε.property.1
  let I := ∫ s in (-j)..j, Real.exp (-(M.profile.a / 2 * s ^ 2) / ε)
  have hroot : 0 < Real.sqrt (2 * Real.pi * (ε : ℝ) / M.profile.a) := by
    exact Real.sqrt_pos.mpr (div_pos
      (mul_pos (mul_pos two_pos Real.pi_pos) hε) M.profile.a_pos)
  have hlow : Real.sqrt (2 * Real.pi * (ε : ℝ) / M.profile.a) *
      (1 - C * Real.exp (-δ / (ε : ℝ))) ≤ I := by
    have h := (neg_le_abs _).trans (htail ε)
    have hratio : 1 - C * Real.exp (-δ / (ε : ℝ)) ≤
        I / Real.sqrt (2 * Real.pi * (ε : ℝ) / M.profile.a) := by
      dsimp only [I]
      linarith only [h]
    simpa only [mul_comm] using (le_div_iff₀ hroot).mp hratio
  have hprofile : (∫ s in (-j)..j, Real.exp (M.profile.W s / ε)) =
      Real.exp (M.V.U M.V.z / ε) * I := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s hs
    have hs' : |s| ≤ j := by
      rw [uIcc_of_le (neg_lt_self hj).le] at hs
      exact abs_le.mpr hs
    dsimp only
    rw [hlocal s hs', sub_div, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [weightedDist_eq_iInf_pathWeightedLength]
  apply le_iInf₂
  rintro γ ⟨hγ, hγA, hγB⟩
  have hleft : γ 0 0 ≤ -j := by
    have hn : ‖γ 0 - M.V.mA‖ < 1 / 4 := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hA hγA
    have hc := (PiLp.norm_apply_le (γ 0 - M.V.mA) 0).trans_lt hn
    simp only [PiLp.sub_apply, M.mA_eq, point,
      Matrix.cons_val_zero, Real.norm_eq_abs] at hc
    have hx := (abs_lt.mp hc).2
    linarith only [hx, hjhalf]
  have hright : j ≤ γ 1 0 := by
    have hn : ‖γ 1 - M.V.mB‖ < 1 / 4 := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hB hγB
    have hc := (PiLp.norm_apply_le (γ 1 - M.V.mB) 0).trans_lt hn
    simp only [PiLp.sub_apply, M.mB_eq, point,
      Matrix.cons_val_zero, Real.norm_eq_abs] at hc
    have hx := (abs_lt.mp hc).1
    linarith only [hx, hjhalf]
  have hpath := profile_integral_le_path_length M ε hj hγ hleft hright
  rw [hprofile] at hpath
  apply (ENNReal.ofReal_le_ofReal ?_).trans hpath
  rw [(Competitor.gaussian_normalizations M ε).1, mul_assoc]
  exact mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le

private theorem exact_neck_projected_weight (M : Model) {l t : ℝ}
    (hD : IsExactRectangle M l t) {Tm : Terminals M.V}
    (r : {r : ℝ // IsNeckScale M.V r})
    (hbox : closure (neckBox M.V r) ⊆ rectangle l t)
    {ς : ℝ} (hς : IsWellAOrientation M.V ς) (T : AccessTube M.V Tm r ς)
    (O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
    (hO : IsSaddleFrame M.V O ς)
    (π : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1))
    (hπ : IsTubeProjection T O π) (ε : Ioc (0 : ℝ) 1)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (hS : S ∈ separatingSurfaces Tm.A Tm.B)
    (x : EuclideanSpace ℝ (Fin 2)) (hxS : x ∈ S) (hx : x ∈ neck M.V r) :
    ENNReal.ofReal (Real.exp (-M.V.U M.V.z / ε) *
      Real.exp (-saddleTransQuad M.V (frameTransverse O (π x)) / ε) *
      tangentialJacobian S π x) ≤ ENNReal.ofReal (Real.exp (-M.V.U x / ε)) := by
  let q : ℝ × (ℝ ∙ saddleAxis M.V)ᗮ :=
    (ς * saddleS M.V x, ⟨saddleY M.V x, saddleY_mem_orthogonal M.V
      (saddle_witness M).2.1 x⟩)
  have ht : q.1 ∈ neckI M.V r := by
    change saddleLongQuad M.V (ς * saddleS M.V x) < 4 * (r : ℝ)
    rcases hO.1 with h | h <;>
      simpa only [h, one_mul, neg_one_mul, saddleLongQuad, neg_sq] using hx.1
  have hy : q.2 ∈ neckY M.V r := hx.2
  have ht' := ht
  rw [neckI_eq_Ioo M.V (saddle_witness M).1] at ht'
  have hq : q ∈ openTubeParameters T :=
    ⟨⟨T.tMinus_lt.trans ht'.1, ht'.2.trans T.lt_tPlus⟩, hy⟩
  have hsign : ς * ς = 1 := by
    rcases hO.1 with h | h <;> simp only [h, one_mul, neg_mul_neg]
  have hqx : T.Ψ q = x := by
    rw [T.eq_saddleChart q ⟨subset_closure ht, subset_closure hy⟩]
    change M.V.z + ((ς * saddleS M.V x) * ς) • saddleAxis M.V + saddleY M.V x = x
    rw [mul_right_comm ς, hsign, one_mul]
    exact (eq_add_saddleS_smul_add_saddleY M.V x).symm
  have hxTube : x ∈ openTube T := ⟨q, hq, hqx⟩
  obtain ⟨_, _, _, hproj⟩ := tube_projection_jacobian_bounds Tm r ς hς T
  have hJ := (((hproj O hO).2 π hπ).2 S hS x ⟨hxS, hxTube⟩).1 hx
  have hπx : frameTransverse O (π x) = saddleY M.V x := by
    have hrange := (saddle_model_integrals M.V O ς hO).2.1
    have hv : (q.2 : EuclideanSpace ℝ (Fin 2)) ∈ Set.range (frameTransverse O) := by
      rw [hrange]
      exact q.2.property
    obtain ⟨y, hyq⟩ := hv
    have hπq := hπ q hq
    rw [hqx] at hπq
    rw [hπq]
    change frameTransverse O (frameTransverseCoords O (q.2 : EuclideanSpace ℝ (Fin 2))) = _
    rw [← hyq, frame_transverse_coords_apply]
    exact hyq
  have hxbox : x ∈ neckBox M.V r :=
    ⟨hx.1.trans (by linarith only [r.property.pos]),
      hx.2.trans (by linarith only [r.property.pos])⟩
  have hU := (exact_neck_envelopes M l t hD).1 x (hbox (subset_closure hxbox))
  have hquad : saddleTransQuad M.V (saddleY M.V x) = M.b * (x 1) ^ 2 / 2 := by
    rw [Competitor.saddleY_eq_point, Competitor.transverse_quad]
    simp only [point, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_pow two_ne_zero, mul_zero, zero_add]
  rw [hπx, hquad]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (-M.V.U M.V.z / ε) * Real.exp (-(M.b * (x 1) ^ 2 / 2) / ε) :=
      mul_le_of_le_one_right (by positivity) hJ
    _ = Real.exp (-(M.V.U M.V.z + M.b * (x 1) ^ 2 / 2) / ε) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hU.2) ε.property.1.le)

/-- Compact pieces meeting a fixed family of fibers give the exponential cut lower bound. -/
private theorem exact_area_lower (M : Model) (Tm : Terminals M.V) :
    ∃ R > 0, ∀ r : {r : ℝ // IsNeckScale M.V r}, (r : ℝ) ≤ R →
      ∀ l t : ℝ, IsExactRectangle M l t →
        closure (neckBox M.V r) ⊆ rectangle l t →
        ∀ ς : ℝ, IsWellAOrientation M.V ς → ∀ _T : AccessTube M.V Tm r ς,
          ∃ C > 0, ∃ δ > 0, ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            ENNReal.ofReal ((Real.exp (-M.V.U M.V.z / ε) * saddleZ M.V ε) *
              (1 - C * Real.exp (-δ / (ε : ℝ)))) ≤ minCut Tm ε := by
  obtain ⟨R, hR, haccess⟩ := access_weight_dominates_projected_weight Tm 0
  refine ⟨R, hR, fun r hr l t hD hbox ς hς T => ?_⟩
  obtain ⟨ε₀, hε₀, haccess⟩ := haccess r hr ς hς T
  obtain ⟨O₀, hO₀, _⟩ := (saddle_precision_posDef M.V).2
  have hframe : ∃ O : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2),
      IsSaddleFrame M.V O ς := by
    rcases hς.1 with hsign | hsign
    · exact ⟨O₀, hsign.symm ▸ hO₀⟩
    · refine ⟨O₀.trans (LinearIsometryEquiv.neg ℝ), hς.1, ?_⟩
      simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_neg,
        hO₀.2, one_smul, hsign, neg_one_smul]
  obtain ⟨O, hO⟩ := hframe
  obtain ⟨hTube, _, _, hproj⟩ := tube_projection_jacobian_bounds Tm r ς hς T
  obtain ⟨π, hπ⟩ := (hproj O hO).1
  have hπsmooth := ((hproj O hO).2 π hπ).1
  let Q := frameTransverseHessian M.V O
  obtain ⟨_, _, _, _, hframes⟩ := (saddle_taylor M.V).2.2
  have hQ : Q.PosDef := (hframes O ς hO).1
  obtain ⟨_, _, _, hquad, hmodel⟩ := saddle_model_integrals M.V O ς hO
  have hphase (y : EuclideanSpace ℝ (Fin 1)) :
      quadraticPhase Q y = saddleTransQuad M.V (frameTransverse O y) := by
    rw [quadraticPhase_eq_dotProduct, saddleTransQuad, ← hquad, one_div_mul_eq_div]
  have hN : frameNeckY M.V O r ∈ nhds (0 : EuclideanSpace ℝ (Fin 1)) := by
    have hopen : IsOpen (frameNeckY M.V O r) := by
      unfold frameNeckY
      simp_rw [← hphase]
      exact isOpen_lt (continuous_quadraticPhase Q) continuous_const
    apply hopen.mem_nhds
    change saddleTransQuad M.V (frameTransverse O 0) < (r : ℝ)
    simpa [frameTransverse, transverseInsert, saddleTransQuad] using r.property.pos
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hN
  let D : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 (η / 2)
  have hDY : D ⊆ frameNeckY M.V O r :=
    (Metric.closedBall_subset_ball (half_lt_self hη)).trans hball
  have hDcompact : IsCompact D := isCompact_closedBall _ _
  have hD0 : D ∈ nhds (0 : EuclideanSpace ℝ (Fin 1)) :=
    Metric.closedBall_mem_nhds _ (half_pos hη)
  obtain ⟨C, hC, δ, hδ, htail⟩ :=
    gaussian_relative_truncation Q hQ D hDcompact.measurableSet hD0
  refine ⟨C, hC, δ, hδ, ε₀, hε₀, fun ε hε => ?_⟩
  obtain ⟨hi, hZpos, htotal⟩ := (quadratic_gaussian_integral_and_l2_bound Q hQ).1
    ε ε.property.1
  have hZ : quadraticNormalization Q ε = saddleZ M.V ε := by
    rw [← htotal, (hmodel ε).2.1]
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      rw [quadraticDensity, hphase, saddleTransQuad, ← hquad]
  have hlow : saddleZ M.V ε * (1 - C * Real.exp (-δ / (ε : ℝ))) ≤
      ∫ y in D, quadraticDensity Q ε y := by
    have h := (neg_le_abs _).trans (htail ε)
    rw [hZ] at hZpos h
    have hratio : 1 - C * Real.exp (-δ / (ε : ℝ)) ≤
        (∫ y in D, quadraticDensity Q ε y) / saddleZ M.V ε := by
      linarith only [h]
    simpa only [mul_comm] using (le_div_iff₀ hZpos).mp hratio
  let w : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (Real.exp (-M.V.U M.V.z / ε) * quadraticDensity Q ε y)
  have hw : Measurable w := by
    dsimp only [w, quadraticDensity, quadraticPhase]
    fun_prop
  have henv (y : EuclideanSpace ℝ (Fin 2)) :
      transverseEnvelope M.V 0 y = saddleTransQuad M.V y := by
    simp only [transverseEnvelope, saddleTransCubic, (saddle_jets M).1,
      map_zero, zero_mul, add_zero]
  have hweight (S) (hS : S ∈ separatingSurfaces Tm.A Tm.B) (x)
      (hx : x ∈ S ∩ openTube T) :
      w (π x) * ENNReal.ofReal (tangentialJacobian S π x) ≤
        ENNReal.ofReal (Real.exp (-M.V.U x / ε)) := by
    dsimp only [w, quadraticDensity]
    rw [← ENNReal.ofReal_mul
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    simp only [hphase]
    by_cases hxN : x ∈ neck M.V r
    · exact exact_neck_projected_weight M hD r hbox hς T O hO π hπ ε S hS x hx.1 hxN
    · simpa only [henv] using haccess O hO π hπ ε hε S hS x ⟨hx, hxN⟩
  have hsurface (S) (hS : S ∈ separatingSurfaces Tm.A Tm.B) :
      ENNReal.ofReal ((Real.exp (-M.V.U M.V.z / ε) * saddleZ M.V ε) *
        (1 - C * Real.exp (-δ / (ε : ℝ)))) ≤ surfaceWeightedArea M.V ε S := by
    obtain ⟨K, hK, hKsub, hcover⟩ :=
      compact_tube_projection_piece Tm r ς hς T O hO π hπ D hDcompact hDY S hS
    have hmass : ENNReal.ofReal (Real.exp (-M.V.U M.V.z / ε) *
        ∫ y in D, quadraticDensity Q ε y) = ∫⁻ y in D, w y := by
      rw [← integral_const_mul]
      exact ofReal_integral_eq_lintegral_ofReal (hi.integrableOn.const_mul _)
        (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    calc
      _ ≤ ENNReal.ofReal (Real.exp (-M.V.U M.V.z / ε) *
          ∫ y in D, quadraticDensity Q ε y) := ENNReal.ofReal_le_ofReal (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le)
      _ = ∫⁻ y in D, w y := hmass
      _ ≤ ∫⁻ y, w y * ({x ∈ K | π x = y}).encard := by
        rw [← lintegral_indicator hDcompact.measurableSet]
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ D
        · rw [indicator_of_mem hy]
          obtain ⟨x, hx, hxy⟩ := hcover hy
          have hcount : 1 ≤ ({x ∈ K | π x = y}).encard :=
            one_le_encard_iff_nonempty.mpr ⟨x, hx, hxy⟩
          simpa only [ENat.toENNReal_one, mul_one] using
            mul_le_mul_right (ENat.toENNReal_mono hcount) (w y)
        · rw [indicator_of_notMem hy]
          exact bot_le
      _ = ∫⁻ x in K, w (π x) * ENNReal.ofReal (tangentialJacobian S π x) ∂μHE[1] :=
        (lintegral_tangentialJacobian_eq_fiber_multiplicity S hS.1 K hK
          (fun x hx => (hKsub hx).1) (openTube T) hTube (fun x hx => (hKsub hx).2)
          π hπsmooth w hw).symm
      _ ≤ ∫⁻ x in K, ENNReal.ofReal (Real.exp (-M.V.U x / ε)) ∂μHE[1] :=
        setLIntegral_mono' hK.measurableSet fun x hx => hweight S hS x (hKsub hx)
      _ ≤ _ := lintegral_mono_set (fun x hx => (hKsub hx).1)
  rw [minCut_eq_iInf_surfaceWeightedArea]
  exact le_iInf₂ hsurface

/-- The two geometric saddle approximations have a common exponential relative error. -/
theorem geometry_exponential_accuracy (M : Model) :
    ∃ r₀ > 0, ∀ Tm : Terminals M.V,
      Tm.A ⊆ Metric.ball M.V.mA r₀ → Tm.B ⊆ Metric.ball M.V.mB r₀ →
      ∃ C > 0, ∃ δ > 0, ∃ ε₀ > 0, ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        weightedDist Tm ε ≠ ⊤ ∧ minCut Tm ε ≠ ⊤ ∧
        0 < (weightedDist Tm ε).toReal ∧ 0 < (minCut Tm ε).toReal ∧
        |(weightedDist Tm ε).toReal /
          (Real.exp (M.V.U M.V.z / ε) * Real.sqrt (2 * Real.pi * ε / M.profile.a)) - 1| ≤
            C * Real.exp (-δ / (ε : ℝ)) ∧
        |(minCut Tm ε).toReal /
          (Real.exp (-M.V.U M.V.z / ε) * Real.sqrt (2 * Real.pi * ε / M.b)) - 1| ≤
            C * Real.exp (-δ / (ε : ℝ)) := by
  obtain ⟨r₀, hr₀, hneck⟩ := exists_exact_neck M
  refine ⟨min r₀ (1 / 4), lt_min hr₀ (by norm_num), fun Tm hA hB => ?_⟩
  have hA₀ := hA.trans (Metric.ball_subset_ball (min_le_left _ _))
  have hB₀ := hB.trans (Metric.ball_subset_ball (min_le_left _ _))
  have hAquarter := hA.trans (Metric.ball_subset_ball (min_le_right _ _))
  have hBquarter := hB.trans (Metric.ball_subset_ball (min_le_right _ _))
  obtain ⟨l, t, hD, _, rb, hboxb, _⟩ := hneck Tm hA₀ hB₀
  obtain ⟨ra, hra, hAU⟩ := exact_area_upper M Tm
  obtain ⟨rl, hrl, hAL⟩ := exact_area_lower M Tm
  obtain ⟨rp, hrp, hpassage⟩ := exists_saddle_passage Tm
  let ρ := min (rb : ℝ) (min ra (min rl rp))
  have hρ : 0 < ρ := lt_min rb.property.pos (lt_min hra (lt_min hrl hrp))
  have hρb : ρ ≤ (rb : ℝ) := min_le_left _ _
  have hρa : ρ ≤ ra := (min_le_right _ _).trans (min_le_left _ _)
  have hρl : ρ ≤ rl :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρp : ρ ≤ rp :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hscale, _, ⟨ς, hς, ⟨T⟩, hsep⟩, _⟩ := hpassage ρ ⟨hρ, hρp⟩
  let r : {r : ℝ // IsNeckScale M.V r} := ⟨ρ, hscale⟩
  have hbox : closure (neckBox M.V r) ⊆ rectangle l t := by
    apply (closure_mono ?_).trans hboxb
    intro x hx
    exact ⟨hx.1.trans_le (mul_le_mul_of_nonneg_left hρb (by norm_num)),
      hx.2.trans_le (mul_le_mul_of_nonneg_left hρb (by norm_num))⟩
  have hj : 0 < neckj M.V r := Real.sqrt_pos.mpr
    (div_pos hρ (mul_pos (by norm_num) (saddle_witness M).1))
  obtain ⟨p, hp⟩ := exists_isNeckProfile hj
  obtain ⟨Z⟩ := hsep p hp
  obtain ⟨Cdu, hCdu, δdu, hδdu, hdu⟩ := exact_distance_upper M hD r hbox hς T
  obtain ⟨Cdl, hCdl, δdl, hδdl, hdl⟩ := exact_distance_lower M hD Tm hAquarter hBquarter
  obtain ⟨Cau, hCau, δau, hδau, εau, hεau, hau⟩ := hAU r hρa ς hς p hp Z
  obtain ⟨Cal, hCal, δal, hδal, εal, hεal, hal⟩ := hAL r hρl l t hD hbox ς hς T
  let C := Cdu + Cdl + Cau + Cal
  have hC : 0 < C := by dsimp only [C]; positivity
  let δ := min (min δdu δdl) (min δau δal)
  have hδ : 0 < δ := lt_min (lt_min hδdu hδdl) (lt_min hδau hδal)
  let ε₀ := min (min εau εal) (δ / (2 * C))
  have hε₀ : 0 < ε₀ := lt_min (lt_min hεau hεal) (div_pos hδ (by positivity))
  refine ⟨C, hC, δ, hδ, ε₀, hε₀, fun ε hεsmall => ?_⟩
  have hε := ε.property.1
  let E := C * Real.exp (-δ / (ε : ℝ))
  have hE : 0 ≤ E := mul_nonneg hC.le (Real.exp_pos _).le
  have hEhalf : E ≤ 1 / 2 := by
    calc
      _ ≤ C * ((ε : ℝ) / δ) :=
        mul_le_mul_of_nonneg_left (exp_neg_div_le_div hδ hε) hC.le
      _ ≤ C * ((δ / (2 * C)) / δ) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hεsmall.trans (min_le_right _ _)) hδ.le) hC.le
      _ = _ := by field_simp
  have hdom (K c : ℝ) (hKC : K ≤ C) (hδc : δ ≤ c) :
      K * Real.exp (-c / (ε : ℝ)) ≤ E :=
    mul_le_mul hKC (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (neg_le_neg hδc) hε.le)) (Real.exp_pos _).le hC.le
  have hCduC : Cdu ≤ C := by dsimp only [C]; linarith only [hCdl, hCau, hCal]
  have hCdlC : Cdl ≤ C := by dsimp only [C]; linarith only [hCdu, hCau, hCal]
  have hCauC : Cau ≤ C := by dsimp only [C]; linarith only [hCdu, hCdl, hCal]
  have hCalC : Cal ≤ C := by dsimp only [C]; linarith only [hCdu, hCdl, hCau]
  have hduE := hdom Cdu δdu hCduC
    ((min_le_left _ _).trans (min_le_left _ _))
  have hdlE := hdom Cdl δdl hCdlC
    ((min_le_left _ _).trans (min_le_right _ _))
  have hauE := hdom Cau δau hCauC
    ((min_le_right _ _).trans (min_le_left _ _))
  have halE := hdom Cal δal hCalC
    ((min_le_right _ _).trans (min_le_right _ _))
  let md := Real.exp (M.V.U M.V.z / ε) * saddleI M.V ε
  let ma := Real.exp (-M.V.U M.V.z / ε) * saddleZ M.V ε
  have hmd : 0 < md := by
    dsimp only [md]
    rw [(Competitor.gaussian_normalizations M ε).1]
    exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr
      (div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hε) M.profile.a_pos))
  have hma : 0 < ma := by
    dsimp only [ma]
    rw [(Competitor.gaussian_normalizations M ε).2]
    exact mul_pos (Real.exp_pos _) (Real.sqrt_pos.mpr
      (div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hε) M.b_pos))
  have hfinish (x : ℝ≥0∞) (m : ℝ) (hm : 0 < m)
      (hl : ENNReal.ofReal (m * (1 - E)) ≤ x)
      (hu : x ≤ ENNReal.ofReal (m * (1 + E))) :
      x ≠ ⊤ ∧ 0 < x.toReal ∧ |x.toReal / m - 1| ≤ E := by
    have hfinite : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
    have hlo := (ENNReal.ofReal_le_iff_le_toReal hfinite).mp hl
    have hup := ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hm.le (add_nonneg zero_le_one hE)) hu
    have hpos : 0 < x.toReal := (mul_pos hm (by linarith only [hEhalf])).trans_le hlo
    have hlratio : 1 - E ≤ x.toReal / m :=
      (le_div_iff₀ hm).mpr (by simpa only [mul_comm] using hlo)
    have huratio : x.toReal / m ≤ 1 + E :=
      (div_le_iff₀ hm).mpr (by simpa only [mul_comm] using hup)
    exact ⟨hfinite, hpos, abs_le.mpr
      ⟨by linarith only [hlratio], by linarith only [huratio]⟩⟩
  obtain ⟨hdFinite, hdPos, hdError⟩ := hfinish (weightedDist Tm ε) md hmd
    ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hdlE 1) hmd.le)).trans (hdl ε))
    ((hdu ε).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (add_le_add_right hduE 1) hmd.le)))
  have hεarea := hεsmall.trans (min_le_left _ _)
  obtain ⟨haFinite, haPos, haError⟩ := hfinish (minCut Tm ε) ma hma
    ((ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (sub_le_sub_left halE 1) hma.le)).trans
        (hal ε (hεarea.trans (min_le_right _ _))))
    ((hau ε (hεarea.trans (min_le_left _ _))).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (add_le_add_right hauE 1) hma.le)))
  refine ⟨hdFinite, haFinite, hdPos, haPos, ?_, ?_⟩
  · simpa only [md, (Competitor.gaussian_normalizations M ε).1] using hdError
  · simpa only [ma, (Competitor.gaussian_normalizations M ε).2] using haError

/-- Exponentially accurate geometry preserves the mixed-quartic capacity correction. -/
theorem capacity_geometric_first_order (M : Model) :
    ∃ r₀ > 0, ∀ Tm : Terminals M.V,
      Tm.A ⊆ Metric.ball M.V.mA r₀ → Tm.B ⊆ Metric.ball M.V.mB r₀ →
      ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
        |(capacity Tm ε).toReal /
          (ε * Real.exp (M.V.U M.V.z / ε) * (minCut Tm ε).toReal /
            (weightedDist Tm ε).toReal) - (1 - M.c / (M.profile.a * M.b) * ε)| ≤
          C * (ε : ℝ) ^ 2 := by
  obtain ⟨rc, hrc, hcapacity⟩ := capacity_first_order M
  obtain ⟨rg, hrg, hgeometry⟩ := geometry_exponential_accuracy M
  refine ⟨min rc rg, lt_min hrc hrg, fun Tm hA hB => ?_⟩
  obtain ⟨Cc, εc, hεc, hcap⟩ := hcapacity Tm
    (hA.trans (Metric.ball_subset_ball (min_le_left _ _)))
    (hB.trans (Metric.ball_subset_ball (min_le_left _ _)))
  obtain ⟨Cg, hCg, δ, hδ, εg, hεg, hgeom⟩ := hgeometry Tm
    (hA.trans (Metric.ball_subset_ball (min_le_right _ _)))
    (hB.trans (Metric.ball_subset_ball (min_le_right _ _)))
  let k := M.c / (M.profile.a * M.b)
  let L := 1 + |k|
  let D := Cg * (2 / δ ^ 2)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let C := 4 * |Cc| + 4 * L * D
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, min (min εc εg) (δ / (2 * (|Cg| + 1))),
    lt_min (lt_min hεc hεg) (by positivity), fun ε hεsmall => ?_⟩
  have hε := ε.property.1
  have hεcg := hεsmall.trans (min_le_left _ _)
  obtain ⟨_, _, hdpos, hcpos, hd, hc⟩ :=
    hgeom ε (hεcg.trans (min_le_right _ _))
  rw [← (Competitor.gaussian_normalizations M ε).1] at hd
  rw [← (Competitor.gaussian_normalizations M ε).2] at hc
  let a := (capacity Tm ε).toReal / saddleK M.V ε
  let b := (weightedDist Tm ε).toReal /
    (Real.exp (M.V.U M.V.z / ε) * saddleI M.V ε)
  let c := (minCut Tm ε).toReal /
    (Real.exp (-M.V.U M.V.z / ε) * saddleZ M.V ε)
  let f := 1 - k * (ε : ℝ)
  have ha : |a - f| ≤ |Cc| * (ε : ℝ) ^ 2 :=
    (hcap ε (hεcg.trans (min_le_left _ _))).trans
      (mul_le_mul_of_nonneg_right (le_abs_self Cc) (sq_nonneg _))
  have hsmall := hεsmall.trans (min_le_right _ _)
  obtain ⟨hblo, hbhi⟩ := Competitor.near_one_of_exp hδ hε hsmall hd
  obtain ⟨hclo, _⟩ := Competitor.near_one_of_exp hδ hε hsmall hc
  have hbpos : 0 < b := lt_of_lt_of_le (by norm_num) hblo
  have hcsep : 0 < c := lt_of_lt_of_le (by norm_num) hclo
  have hbabs : |b| ≤ 2 := by rw [abs_of_pos hbpos]; exact hbhi
  have herror : Cg * Real.exp (-δ / (ε : ℝ)) ≤ D * (ε : ℝ) ^ 2 := by
    simpa only [D, mul_assoc] using
      mul_le_mul_of_nonneg_left (exp_neg_div_le_mul_sq hδ hε) hCg.le
  have hb : |b - 1| ≤ D * (ε : ℝ) ^ 2 := hd.trans herror
  have hc' : |c - 1| ≤ D * (ε : ℝ) ^ 2 := hc.trans herror
  have hf : |f| ≤ L := by
    simpa only [f, L, neg_mul, ← sub_eq_add_neg, abs_neg] using
      (Competitor.linear_factor_bound (b := -k) hε.le ε.property.2)
  have hI : saddleI M.V ε ≠ 0 :=
    (mul_ne_zero_iff.mp (div_ne_zero_iff.mp hbpos.ne').2).2
  have hZ : saddleZ M.V ε ≠ 0 :=
    (mul_ne_zero_iff.mp (div_ne_zero_iff.mp hcsep.ne').2).2
  have hratio : (capacity Tm ε).toReal /
      (ε * Real.exp (M.V.U M.V.z / ε) * (minCut Tm ε).toReal /
        (weightedDist Tm ε).toReal) = a * b / c := by
    dsimp only [a, b, c, saddleK]
    simp only [neg_div, Real.exp_neg]
    field_simp [hI, hZ, hdpos.ne', hcpos.ne', hε.ne', Real.exp_ne_zero]
  have hnum : |(a - f) * b + f * ((b - 1) - (c - 1))| ≤
      (2 * |Cc| + 2 * L * D) * (ε : ℝ) ^ 2 := by
    calc
      _ ≤ |(a - f) * b| + |f * ((b - 1) - (c - 1))| := abs_add_le _ _
      _ = |a - f| * |b| + |f| * |(b - 1) - (c - 1)| := by
        rw [abs_mul, abs_mul]
      _ ≤ (|Cc| * (ε : ℝ) ^ 2) * 2 + L *
          (D * (ε : ℝ) ^ 2 + D * (ε : ℝ) ^ 2) :=
        add_le_add (mul_le_mul ha hbabs (abs_nonneg _) (by positivity))
          (mul_le_mul hf ((abs_sub _ _).trans (add_le_add hb hc'))
            (abs_nonneg _) hL)
      _ = _ := by ring
  rw [hratio]
  change |a * b / c - f| ≤ C * (ε : ℝ) ^ 2
  rw [show a * b / c - f = ((a - f) * b + f * ((b - 1) - (c - 1))) / c by
    field_simp [hcsep.ne']; ring, abs_div, abs_of_pos hcsep]
  apply (div_le_iff₀ hcsep).mpr
  calc
    _ ≤ (2 * |Cc| + 2 * L * D) * (ε : ℝ) ^ 2 := hnum
    _ = (C * (ε : ℝ) ^ 2) * (1 / 2) := by dsimp only [C]; ring
    _ ≤ (C * (ε : ℝ) ^ 2) * c :=
      mul_le_mul_of_nonneg_left hclo (mul_nonneg hC (sq_nonneg _))

end EyringKramer.Sharpness

end
