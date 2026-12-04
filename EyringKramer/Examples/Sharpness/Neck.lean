/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.Construction
public import EyringKramer.Passage.NeckScale
public import EyringKramer.Capacity.Trial
import EyringKramer.Examples.Sharpness.SaddleJets
import EyringKramer.Examples.Sharpness.SmoothPatching
import EyringKramer.Passage.SaddlePassage
import EyringKramer.Passage.Profile
import EyringKramer.Capacity.TransverseCutoff

/-! # A fixed exact rectangular neck for the coupled example

The local profile and coupling formulas hold on a fixed rectangle whose transverse
width keeps the mixed quartic small relative to the Gaussian quadratic form.
For sufficiently small terminals, the passage scale can be chosen so that the closed
neck box lies inside this rectangle.
-/

public noncomputable section

open Set Filter Topology Matrix
open scoped RealInnerProductSpace

namespace EyringKramer.Sharpness

private theorem exists_exact_rectangle (M : Model) :
    ∃ l t : ℝ, IsExactRectangle M l t := by
  obtain ⟨δ, hδ, hlocal⟩ := Metric.eventually_nhds_iff.mp
    (M.profile.spec.near_zero.and M.coupling.near_zero)
  have hsmall : ∀ᶠ y : ℝ in 𝓝 0, M.c * y ^ 2 < M.profile.a / 16 :=
    (isOpen_lt (by fun_prop : Continuous (fun y : ℝ => M.c * y ^ 2))
      continuous_const).mem_nhds (by
        change M.c * (0 : ℝ) ^ 2 < M.profile.a / 16
        simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
          div_pos M.profile.a_pos (by norm_num : (0 : ℝ) < 16))
  obtain ⟨η, hη, hηsmall⟩ := Metric.eventually_nhds_iff.mp hsmall
  refine ⟨δ / 2, η / 2, half_pos hδ, half_pos hη, ?_⟩
  intro x hx
  obtain ⟨hs, hy⟩ := closure_rectangle_bounds hx
  have hsδ : dist (x 0) 0 < δ := by
    rw [Real.dist_eq, sub_zero]
    exact hs.trans_lt (half_lt_self hδ)
  have hyη : dist (x 1) 0 < η := by
    rw [Real.dist_eq, sub_zero]
    exact hy.trans_lt (half_lt_self hη)
  obtain ⟨hW, hφ⟩ := hlocal hsδ
  have hheight : M.V.U M.V.z = M.profile.W 0 := by
    rw [model_z_eq_zero, M.potential_eq]
    simp only [potential, PiLp.zero_apply, zero_pow (by decide : 2 ≠ 0), mul_zero,
      zero_div, add_zero]
  have hc := hηsmall hyη
  refine ⟨?_, ?_, hc.trans (by linarith only [M.profile.a_pos])⟩
  · rw [hheight, M.potential_eq, potential, hW, hφ]
  · rw [abs_of_nonneg
      (mul_nonneg (mul_nonneg M.c_pos.le (sq_nonneg _)) (sq_nonneg _))]
    have hmul := mul_le_mul_of_nonneg_right hc.le (sq_nonneg (x 0))
    have hpos : 0 ≤ M.b * (x 1) ^ 2 := mul_nonneg M.b_pos.le (sq_nonneg _)
    nlinarith only [hmul, hpos]

private theorem exists_rectangle_cutoff {l t : ℝ} (hl : 0 < l) (ht : 0 < t) :
    ∃ χ : EuclideanSpace ℝ (Fin 2) → ℝ, IsEvenCutoff (rectangle l t) χ := by
  have hopen : IsOpen (rectangle l t) :=
    (isOpen_lt
      (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => |x 0|))
      continuous_const).inter (isOpen_lt
        (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => |x 1|))
        continuous_const)
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ rectangle l t := by
    exact ⟨by simpa using hl, by simpa using ht⟩
  obtain ⟨χ, hχ, hcompact, hsupp, h01, hone, heven⟩ :=
    smooth_positive_patching_and_cutoff.2 {0} (rectangle l t)
      (isCompact_singleton) hopen (singleton_subset_iff.mpr hzero)
  refine ⟨χ, ⟨hχ, h01, heven ?_ ?_, hone 0 (mem_singleton 0)⟩, hcompact, hsupp⟩
  · intro x
    simp only [mem_singleton_iff, neg_eq_zero]
  · intro x
    simp only [rectangle, mem_ofPred_eq, PiLp.neg_apply, abs_neg]

private theorem exists_small_box_in_rectangle (M : Model) {l t : ℝ}
    (hl : 0 < l) (ht : 0 < t) :
    ∃ R > 0, ∀ r ∈ Ioc (0 : ℝ) R,
      closure (neckBox M.V r) ⊆ rectangle l t := by
  let R := min (M.profile.a * l ^ 2 / 20) (M.b * t ^ 2 / 8)
  have hR : 0 < R := lt_min
    (div_pos (mul_pos M.profile.a_pos (sq_pos_of_pos hl)) (by norm_num))
    (div_pos (mul_pos M.b_pos (sq_pos_of_pos ht)) (by norm_num))
  refine ⟨R, hR, fun r hr x hx => ?_⟩
  have hclosed : closure (neckBox M.V r) ⊆
      {x : EuclideanSpace ℝ (Fin 2) |
        M.profile.a / 2 * (x 0) ^ 2 ≤ 5 * r ∧ M.b / 2 * (x 1) ^ 2 ≤ 2 * r} := by
    apply closure_minimal (s := neckBox M.V r) ?_
      ((isClosed_le
        (by fun_prop : Continuous
          (fun x : EuclideanSpace ℝ (Fin 2) => M.profile.a / 2 * (x 0) ^ 2))
        continuous_const).inter (isClosed_le
          (by fun_prop : Continuous
            (fun x : EuclideanSpace ℝ (Fin 2) => M.b / 2 * (x 1) ^ 2))
          continuous_const))
    intro y hy
    change saddleLongQuad M.V (saddleS M.V y) < 5 * r ∧
      saddleTransQuad M.V (saddleY M.V y) < 2 * r at hy
    obtain ⟨hs, htrans⟩ := model_saddle_coordinates M y
    have hg : saddleLongQuad M.V (saddleS M.V y) = M.profile.a / 2 * (y 0) ^ 2 := by
      rw [saddleLongQuad, hs, (saddle_data M).1]
    have hG : saddleTransQuad M.V (saddleY M.V y) = M.b / 2 * (y 1) ^ 2 := by
      rw [saddleTransQuad, htrans, model_saddle_hessian_quadratic]
      change (-M.profile.a * (0 : ℝ) ^ 2 + M.b * (y 1) ^ 2) / 2 = _
      ring
    rw [hg, hG] at hy
    exact ⟨hy.1.le, hy.2.le⟩
  obtain ⟨hs, hy⟩ := hclosed hx
  have hrL := hr.2.trans (min_le_left _ _)
  have hrT := hr.2.trans (min_le_right _ _)
  change r ≤ M.profile.a * l ^ 2 / 20 at hrL
  change r ≤ M.b * t ^ 2 / 8 at hrT
  have hs2 : (x 0) ^ 2 < l ^ 2 := by
    have hpos : 0 < M.profile.a * l ^ 2 := mul_pos M.profile.a_pos (sq_pos_of_pos hl)
    nlinarith only [hs, hrL, hpos, M.profile.a_pos]
  have hy2 : (x 1) ^ 2 < t ^ 2 := by
    have hpos : 0 < M.b * t ^ 2 := mul_pos M.b_pos (sq_pos_of_pos ht)
    nlinarith only [hy, hrT, hpos, M.b_pos]
  exact ⟨(sq_lt_sq₀ (abs_nonneg _) hl.le).mp (by rwa [sq_abs]),
    (sq_lt_sq₀ (abs_nonneg _) ht.le).mp (by rwa [sq_abs])⟩

/-- A fixed exact rectangle contains a sufficiently small saddle passage, with all the
cutoffs and competitors used for the sharpness calculation. -/
theorem exists_exact_neck (M : Model) :
    ∃ r₀ > 0, ∀ Tm : Terminals M.V,
      Tm.A ⊆ Metric.ball M.V.mA r₀ → Tm.B ⊆ Metric.ball M.V.mB r₀ →
      ∃ l t : ℝ, IsExactRectangle M l t ∧
        (∃ χ : EuclideanSpace ℝ (Fin 2) → ℝ, IsEvenCutoff (rectangle l t) χ) ∧
        ∃ r : {r : ℝ // IsNeckScale M.V r},
          closure (neckBox M.V r) ⊆ rectangle l t ∧
          Disjoint (closure (neck M.V r)) (Tm.A ∪ Tm.B) ∧
          ∃ ς : ℝ, IsWellAOrientation M.V ς ∧ Nonempty (AccessTube M.V Tm r ς) ∧
            (∃ p : ℝ → ℝ, IsNeckProfile (neckj M.V r) p ∧
              Nonempty (Separator M.V Tm r ς p)) ∧
            ∃ χ : (ℝ ∙ saddleAxis M.V)ᗮ → ℝ, IsTransverseCutoff M.V r χ := by
  obtain ⟨l, t, hrect⟩ := exists_exact_rectangle M
  obtain ⟨χ, hχ⟩ := exists_rectangle_cutoff hrect.1 hrect.2.1
  obtain ⟨R, hR, hbox⟩ := exists_small_box_in_rectangle M hrect.1 hrect.2.1
  refine ⟨1, zero_lt_one, fun Tm _ _ => ?_⟩
  obtain ⟨ρ, hρ, hpassage⟩ := exists_saddle_passage Tm
  let s := min R ρ
  have hs : 0 < s := lt_min hR hρ
  obtain ⟨hscale, hdisjoint, ⟨ς, hς, hT, hsep⟩, _⟩ :=
    hpassage s ⟨hs, min_le_right _ _⟩
  let r : {r : ℝ // IsNeckScale M.V r} := ⟨s, hscale⟩
  have hj : 0 < neckj M.V r :=
    Real.sqrt_pos.mpr (div_pos hs (mul_pos (by norm_num) (saddle_witness M).1))
  obtain ⟨p, hp⟩ := exists_isNeckProfile hj
  exact ⟨l, t, hrect, ⟨χ, hχ⟩, r, hbox s ⟨hs, min_le_left _ _⟩,
    hdisjoint, ς, hς, hT, ⟨p, hp, hsep p hp⟩, (exists_transverse_cutoff M.V r).1⟩

end EyringKramer.Sharpness

end
