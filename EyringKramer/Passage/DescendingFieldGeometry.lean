/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.SaddleCoordinates
import EyringKramer.Passage.NeckScaleChoice
import EyringKramer.Setting.Assumptions
import EyringKramer.Setting.SaddleSpectrum

/-! # Compact slabs and shrinking disks for the descending-field construction

The neck bound and confinement bound the transverse ellipsoid at one fixed scale.
Homogeneity then makes the central disks shrink to the saddle. This uses the
neck estimates without a separate spectral positivity argument.
-/

public noncomputable section

open Set Filter Topology Matrix
open scoped RealInnerProductSpace

namespace EyringKramer

/-- Closed saddle slabs are compact at small transverse scales, and the central disks
eventually lie in every neighborhood of the saddle. -/
theorem exists_compact_saddle_slabs {d : ℕ} (V : EKPotential d) :
    ∃ R > 0,
      (∀ a b r : ℝ, r ≤ R → IsCompact
        {x | saddleS V x ∈ Icc a b ∧ saddleTransQuad V (saddleY V x) ≤ r}) ∧
      ∀ W ∈ 𝓝 V.z, ∃ ρ > 0, ρ ≤ R ∧ ∀ r ∈ Ioc 0 ρ,
        {x | saddleS V x = 0 ∧ saddleTransQuad V (saddleY V x) ≤ r} ⊆ W := by
  obtain ⟨R, hR, hscale⟩ := exists_isNeckScale V
  obtain ⟨R', hRR', hpotential⟩ := (hscale R ⟨hR, le_rfl⟩).potential_bounds
  obtain ⟨_, _, _, _, _, he, _, _, _, _, _, _, _⟩ := saddle_axis_canonical V
  obtain ⟨c, hc, C, hC⟩ := (potential_assumptions V).quadratic_lower
  let T := (ℝ ∙ saddleAxis V)ᗮ
  let M := Real.sqrt (max 0 ((V.U V.z + 9 / 8 * R + C) / c))
  let B := M + ‖V.z‖ + 1
  have hB : 0 < B := by
    dsimp only [B, M]
    positivity
  have hbound (y : EuclideanSpace ℝ (Fin d)) (hy : y ∈ T)
      (hG : saddleTransQuad V y ≤ R) : ‖y‖ ≤ B := by
    have hs : saddleS V (V.z + y) = 0 := by
      simpa only [saddleS, add_sub_cancel_left] using
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy
    have hY : saddleY V (V.z + y) = y := by
      have h := eq_add_saddleS_smul_add_saddleY V (V.z + y)
      rw [hs, zero_smul, add_zero] at h
      exact (add_left_cancel h).symm
    have hg : saddleLongQuad V (saddleS V (V.z + y)) = 0 := by
      rw [hs, saddleLongQuad]
      ring
    have hx : V.z + y ∈ neckBox V R' := by
      change saddleLongQuad V (saddleS V (V.z + y)) < 5 * R' ∧
        saddleTransQuad V (saddleY V (V.z + y)) < 2 * R'
      rw [hg, hY]
      constructor <;> linarith only [hR, hRR', hG]
    have hU := (hpotential (V.z + y) hx).2
    rw [hg, hY] at hU
    have hn : ‖V.z + y‖ ≤ M := by
      apply Real.le_sqrt_of_sq_le
      apply le_trans _ (le_max_right 0 _)
      apply (le_div_iff₀ hc).mpr
      linarith only [hC (V.z + y), hU, hG]
    calc
      ‖y‖ = ‖(V.z + y) - V.z‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖V.z + y‖ + ‖V.z‖ := norm_sub_le _ _
      _ ≤ B := by dsimp only [B]; linarith only [hn]
  have hscont := continuous_saddleS V
  have hGcont := (continuous_saddleTransQuad V).comp (continuous_saddleY V)
  refine ⟨R, hR, ?_, ?_⟩
  · intro a b r hr
    apply (isCompact_closedBall V.z (|a| + |b| + B)).of_isClosed_subset
      ((isClosed_Icc.preimage hscont).inter (isClosed_le hGcont continuous_const))
    intro x hx
    have hy := hbound (saddleY V x) (saddleY_mem_orthogonal V he x) (hx.2.trans hr)
    have hs : |saddleS V x| ≤ |a| + |b| := by
      apply abs_le.mpr
      constructor <;> linarith only [hx.1.1, hx.1.2, neg_abs_le a, le_abs_self b,
        abs_nonneg a, abs_nonneg b]
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsplit : x - V.z = saddleS V x • saddleAxis V + saddleY V x := by
      calc
        x - V.z = (V.z + saddleS V x • saddleAxis V + saddleY V x) - V.z :=
          congrArg (fun y => y - V.z) (eq_add_saddleS_smul_add_saddleY V x)
        _ = _ := by rw [add_assoc, add_sub_cancel_left]
    rw [hsplit]
    calc
      _ ≤ ‖saddleS V x • saddleAxis V‖ + ‖saddleY V x‖ := norm_add_le _ _
      _ = |saddleS V x| + ‖saddleY V x‖ := by
        rw [norm_smul, he, mul_one, Real.norm_eq_abs]
      _ ≤ |a| + |b| + B := add_le_add hs hy
  · intro W hW
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hW
    let t := B / ε + 1
    have ht : 0 < t := by dsimp only [t]; positivity
    have hBt : B < t * ε := by dsimp only [t]; field_simp; linarith only [hε]
    refine ⟨min R (R / t ^ 2), lt_min hR (div_pos hR (sq_pos_of_pos ht)),
      min_le_left _ _, ?_⟩
    intro r hr x hx
    have htr : r * t ^ 2 ≤ R := (le_div_iff₀ (sq_pos_of_pos ht)).mp
      (hr.2.trans (min_le_right _ _))
    have hy := saddleY_mem_orthogonal V he x
    have hscaled : saddleTransQuad V (t • saddleY V x) ≤ R := by
      rw [saddleTransQuad_smul]
      exact (mul_le_mul_of_nonneg_left hx.2 (sq_nonneg t)).trans (by
        rwa [mul_comm] at htr)
    have hn := hbound (t • saddleY V x) (T.smul_mem t hy) hscaled
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hn
    have hny : ‖saddleY V x‖ < ε := by nlinarith only [hn, hBt, ht]
    apply hεW
    rw [Metric.mem_ball, dist_eq_norm]
    have hsplit := eq_add_saddleS_smul_add_saddleY V x
    rw [hx.1, zero_smul, add_zero] at hsplit
    rw [hsplit, add_sub_cancel_left]
    exact hny

end EyringKramer

end
