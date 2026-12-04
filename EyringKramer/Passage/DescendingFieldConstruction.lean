/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Passage.DescendingField
import EyringKramer.Passage.DescendingFieldGeometry
import EyringKramer.Passage.LocalDescent
import EyringKramer.Lib.Calculus.SmoothCutoff
import EyringKramer.Setting.Assumptions
import EyringKramer.Setting.SaddleSpectrum
import TauCeti.Analysis.Calculus.Gradient

/-! # Construction of the descending field

Three compactly supported smooth cutoffs replace the negative gradient by the linear
saddle field near the central disk and by the signed axis fields near the two corridors.
The corridor cutoffs have support on their respective sides of the central disk.
-/

public noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

private theorem patch_descends (V : EKPotential d)
    (X Y : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (χ : EuclideanSpace ℝ (Fin d) → ℝ) (hχ : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hX : ∀ x, fderiv ℝ V.U x ≠ 0 → fderiv ℝ V.U x (X x) < 0)
    (hY : ∀ x, χ x ≠ 0 → fderiv ℝ V.U x ≠ 0 → fderiv ℝ V.U x (Y x) < 0) :
    ∀ x, fderiv ℝ V.U x ≠ 0 →
      fderiv ℝ V.U x (χ x • Y x + (1 - χ x) • X x) < 0 := by
  intro x hx
  by_cases hzero : χ x = 0
  · simpa only [hzero, zero_smul, sub_zero, one_smul, zero_add] using hX x hx
  · rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact (convex_Iio (0 : ℝ)) (hY x hzero hx) (hX x hx)
      (hχ x).1 (sub_nonneg.mpr (hχ x).2) (by ring)

/-- A descending field, with all prescribed equalities on neighborhoods
of the closed disk and corridors, exists at every sufficiently small positive scale. -/
theorem exists_isDescendingField {d : ℕ} (V : EKPotential d) :
    ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀,
      ∃ X : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        IsDescendingField V r X := by
  obtain ⟨R, _, hcompact, hshrink⟩ := exists_compact_saddle_slabs V
  obtain ⟨W, hW, _, ρ, hρ, _, hlinear, _, hcorridor⟩ :=
    exists_saddle_descent_estimates V
  obtain ⟨ρ', hρ', hρ'R, hdisk⟩ :=
    hshrink (interior W) (interior_mem_nhds.mpr hW)
  obtain ⟨_, _, _, _, _, _, _, _, _, hlam, _, _, _⟩ := saddle_axis_canonical V
  have hscont : Continuous (saddleS V) := by unfold saddleS; fun_prop
  have hDcont : Continuous (fun x => fderiv ℝ V.U x (saddleAxis V)) :=
    (potential_assumptions V).smooth.continuous_fderiv (by simp) |>.clm_apply continuous_const
  have hgrad : ContDiff ℝ (⊤ : ℕ∞) (fun x => -gradient V.U x) :=
    ((potential_assumptions V).smooth.gradient_right (by simp)).neg
  have hgrad_descent (x : EuclideanSpace ℝ (Fin d)) (hx : fderiv ℝ V.U x ≠ 0) :
      fderiv ℝ V.U x (-gradient V.U x) < 0 := by
    have hn : gradient V.U x ≠ 0 := mt TauCeti.gradient_eq_zero_iff.mp hx
    rw [map_neg, ← inner_gradient_left, real_inner_self_eq_norm_sq]
    exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hn))
  refine ⟨min ρ ρ', lt_min hρ hρ', ?_⟩
  intro r hr
  have hrρ : r ≤ ρ := hr.2.trans (min_le_left _ _)
  have hrρ' : r ≤ ρ' := hr.2.trans (min_le_right _ _)
  have hrR : r ≤ R := hrρ'.trans hρ'R
  have hL : 0 < neckL V r := Real.sqrt_pos.mpr (div_pos (mul_pos (by norm_num) hr.1) hlam)
  let K₀ := {x | saddleS V x = 0 ∧ saddleTransQuad V (saddleY V x) ≤ r}
  let Kright := {x | neckL V r ≤ saddleS V x ∧ saddleS V x ≤ 2 * neckL V r ∧
    saddleTransQuad V (saddleY V x) ≤ r}
  let Kleft := {x | -(2 * neckL V r) ≤ saddleS V x ∧ saddleS V x ≤ -neckL V r ∧
    saddleTransQuad V (saddleY V x) ≤ r}
  have hK₀ : IsCompact K₀ := by
    simpa only [Icc_self, mem_singleton_iff] using hcompact 0 0 r hrR
  have hKright : IsCompact Kright := by
    simpa only [mem_Icc, and_assoc] using hcompact (neckL V r) (2 * neckL V r) r hrR
  have hKleft : IsCompact Kleft := by
    simpa only [mem_Icc, and_assoc] using hcompact (-(2 * neckL V r)) (-neckL V r) r hrR
  let Oright := {x | fderiv ℝ V.U x (saddleAxis V) < 0 ∧ neckL V r / 2 < saddleS V x}
  let Oleft := {x | 0 < fderiv ℝ V.U x (saddleAxis V) ∧ saddleS V x < -neckL V r / 2}
  have hOright : IsOpen Oright := (isOpen_lt hDcont continuous_const).inter
    (isOpen_lt continuous_const hscont)
  have hOleft : IsOpen Oleft := (isOpen_lt continuous_const hDcont).inter
    (isOpen_lt hscont continuous_const)
  obtain ⟨hright, hleft⟩ := hcorridor r ⟨hr.1, hrρ⟩
  have hKrightO : Kright ⊆ Oright := by
    intro x hx
    exact ⟨hright.self_of_nhdsSet x hx, by linarith only [hx.1, hL]⟩
  have hKleftO : Kleft ⊆ Oleft := by
    intro x hx
    exact ⟨hleft.self_of_nhdsSet x hx, by linarith only [hx.2.1, hL]⟩
  obtain ⟨χ₀, hχ₀, hc₀, hs₀, hv₀, hχ₀one⟩ :=
    (exists_smooth_partition_cutoff_bump.{0, 0} (E := EuclideanSpace ℝ (Fin d))).2.1
      K₀ (interior W) hK₀ isOpen_interior (hdisk r ⟨hr.1, hrρ'⟩)
  obtain ⟨χright, hχright, hcright, hsright, hvright, hχrightone⟩ :=
    (exists_smooth_partition_cutoff_bump.{0, 0} (E := EuclideanSpace ℝ (Fin d))).2.1
      Kright Oright hKright hOright hKrightO
  obtain ⟨χleft, hχleft, hcleft, hsleft, hvleft, hχleftone⟩ :=
    (exists_smooth_partition_cutoff_bump.{0, 0} (E := EuclideanSpace ℝ (Fin d))).2.1
      Kleft Oleft hKleft hOleft hKleftO
  let Y := fun x => saddleS V x • saddleAxis V - saddleY V x
  let X₀ := fun x => χ₀ x • Y x + (1 - χ₀ x) • (-gradient V.U x)
  let Xright := fun x => χright x • saddleAxis V + (1 - χright x) • X₀ x
  let X := fun x => χleft x • (-saddleAxis V) + (1 - χleft x) • Xright x
  have hY : ContDiff ℝ (⊤ : ℕ∞) Y := by
    have hs : ContDiff ℝ (⊤ : ℕ∞) (saddleS V) := by
      unfold saddleS
      exact contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)
    dsimp only [Y]
    exact (hs.smul contDiff_const).sub
      ((contDiff_id.sub contDiff_const).sub (hs.smul contDiff_const))
  have hX₀ : ContDiff ℝ (⊤ : ℕ∞) X₀ :=
    (hχ₀.smul hY).add ((contDiff_const.sub hχ₀).smul hgrad)
  have hXright : ContDiff ℝ (⊤ : ℕ∞) Xright :=
    (hχright.smul contDiff_const).add ((contDiff_const.sub hχright).smul hX₀)
  have hX : ContDiff ℝ (⊤ : ℕ∞) X :=
    (hχleft.smul contDiff_const).add ((contDiff_const.sub hχleft).smul hXright)
  have hd₀ : ∀ x, fderiv ℝ V.U x ≠ 0 → fderiv ℝ V.U x (X₀ x) < 0 := by
    apply patch_descends V _ _ χ₀ hv₀ hgrad_descent
    intro x hx hn
    apply hlinear x (interior_subset (hs₀ (subset_tsupport _ hx)))
    intro hxz
    apply hn
    rw [hxz]
    exact ((potential_assumptions V).fderiv_eq_zero_iff V.z).2 (Or.inr (Or.inr rfl))
  have hdright : ∀ x, fderiv ℝ V.U x ≠ 0 → fderiv ℝ V.U x (Xright x) < 0 := by
    apply patch_descends V _ _ χright hvright hd₀
    intro x hx _
    exact (hsright (subset_tsupport _ hx)).1
  have hd : ∀ x, fderiv ℝ V.U x ≠ 0 → fderiv ℝ V.U x (X x) < 0 := by
    apply patch_descends V _ _ χleft hvleft hdright
    intro x hx _
    rw [map_neg]
    exact neg_lt_zero.mpr (hsleft (subset_tsupport _ hx)).1
  have hzright (x : EuclideanSpace ℝ (Fin d)) (hx : saddleS V x ≤ neckL V r / 2) :
      χright x = 0 := by
    by_contra hn
    exact (not_lt_of_ge hx) (hsright (subset_tsupport _ hn)).2
  have hzleft (x : EuclideanSpace ℝ (Fin d)) (hx : -neckL V r / 2 ≤ saddleS V x) :
      χleft x = 0 := by
    by_contra hn
    exact (not_lt_of_ge hx) (hsleft (subset_tsupport _ hn)).2
  refine ⟨X, hX, hd, ?_, ?_, ?_, ?_⟩
  · have hslab : ∀ᶠ x in 𝓝ˢ K₀,
        -neckL V r / 2 < saddleS V x ∧ saddleS V x < neckL V r / 2 := by
      apply ((isOpen_lt continuous_const hscont).inter
        (isOpen_lt hscont continuous_const)).mem_nhdsSet.mpr
      intro x hx
      change saddleS V x = 0 ∧ _ at hx
      change -neckL V r / 2 < saddleS V x ∧ saddleS V x < neckL V r / 2
      rw [hx.1]
      constructor <;> linarith only [hL]
    filter_upwards [hχ₀one, hslab] with x hx hxs
    simp only [X, Xright, X₀, hx, hzright x hxs.2.le, hzleft x hxs.1.le, sub_self,
      zero_smul, one_smul, sub_zero, zero_add, add_zero, Y]
  · have hpos : ∀ᶠ x in 𝓝ˢ Kright, 0 < saddleS V x := by
      apply (isOpen_lt continuous_const hscont).mem_nhdsSet.mpr
      intro x hx
      exact hL.trans_le hx.1
    filter_upwards [hχrightone, hpos] with x hx hxs
    have hz := hzleft x (by linarith only [hxs, hL])
    simp only [X, Xright, hx, hz, sub_self, zero_smul, one_smul, sub_zero, zero_add, add_zero]
  · filter_upwards [hχleftone] with x hx
    simp only [X, hx, sub_self, zero_smul, one_smul, add_zero]
  · refine ⟨tsupport χ₀ ∪ tsupport χright ∪ tsupport χleft, (hc₀.union hcright).union hcleft, ?_⟩
    intro x hx
    have hx₀ : x ∉ tsupport χ₀ := fun h => hx (Or.inl (Or.inl h))
    have hxright : x ∉ tsupport χright := fun h => hx (Or.inl (Or.inr h))
    have hxleft : x ∉ tsupport χleft := fun h => hx (Or.inr h)
    simp only [X, Xright, X₀, image_eq_zero_of_notMem_tsupport hx₀,
      image_eq_zero_of_notMem_tsupport hxright, image_eq_zero_of_notMem_tsupport hxleft,
      zero_smul, sub_zero, one_smul, zero_add]

end EyringKramer

end
