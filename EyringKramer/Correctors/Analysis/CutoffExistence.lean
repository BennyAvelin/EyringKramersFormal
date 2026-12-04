/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Cutoff
import EyringKramer.Correctors.Analysis.SmoothCutoffs
import EyringKramer.Passage.SublevelConnected
import EyringKramer.Setting.SaddleTaylor

/-! # Existence and support of the corrector cutoffs

Even smooth cutoff pairs exist for each neck scale. Each such pair gives a product cutoff compactly
supported in `neck V r`.
-/

public noncomputable section

open Set Matrix
open scoped RealInnerProductSpace

namespace EyringKramer.CorrectorAnalysis

/-- At each neck scale, cutoff pairs satisfying `IsCutoffPair` exist. Every such pair gives a
product cutoff with compact support contained in `neck V r`. -/
theorem exists_cutoff_pair {d : ℕ} (V : EKPotential d)
    (r : {r : ℝ // IsNeckScale V r}) :
    (∃ (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ), IsCutoffPair V r χs χy) ∧
      ∀ (χs : ℝ → ℝ) (χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ), IsCutoffPair V r χs χy →
        HasCompactSupport (cutoff V χs χy) ∧ tsupport (cutoff V χs χy) ⊆ neck V r := by
  obtain ⟨hlam, he, _⟩ := (saddle_precision_posDef V).1
  have hr : 0 < (r : ℝ) := r.property.pos
  have hj : 0 < neckj V r :=
    Real.sqrt_pos.mpr (div_pos hr (mul_pos (by norm_num) hlam))
  have hGa : ContDiff ℝ (⊤ : ℕ∞) (saddleTransQuad V) := by
    unfold saddleTransQuad Matrix.mulVec dotProduct
    fun_prop
  constructor
  · obtain ⟨χs, hs, _, hseven, hsrange, hsone, hszero, _⟩ :=
      exists_even_smooth_cutoff (E := ℝ) (neckj V r) (2 * neckj V r) hj (by linarith)
    let χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ := fun y =>
      Real.smoothTransition ((3 * (r : ℝ) / 4 - saddleTransQuad V y) / ((r : ℝ) / 4))
    have hG : ContDiff ℝ (⊤ : ℕ∞)
        (fun y : (ℝ ∙ saddleAxis V)ᗮ => saddleTransQuad V y) :=
      hGa.comp (ℝ ∙ saddleAxis V)ᗮ.subtypeL.contDiff
    refine ⟨χs, χy, hs, ?_, hseven, ?_, hsrange, ?_, ?_, ?_, ?_, ?_⟩
    · exact Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub hG).div_const ((r : ℝ) / 4))
    · intro y
      dsimp only [χy]
      congr 3
      simp only [saddleTransQuad, Submodule.coe_neg, WithLp.ofLp_neg, mulVec_neg,
        neg_dotProduct, dotProduct_neg, neg_neg]
    · intro y
      exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · intro s hs'
      exact hsone s (by simpa only [Real.norm_eq_abs] using hs')
    · intro s hs'
      exact hszero s (by simpa only [Real.norm_eq_abs] using hs')
    · intro y hy
      apply Real.smoothTransition.one_of_one_le
      apply (le_div_iff₀ (by positivity : 0 < (r : ℝ) / 4)).2
      linarith only [hy]
    · intro y hy
      apply Real.smoothTransition.zero_of_nonpos
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy) (by positivity)
  · intro χs χy hχ
    obtain ⟨_, _, _, _, _, _, _, hszero, _, hyzero⟩ := hχ
    have hproj (x : EuclideanSpace ℝ (Fin d)) :
        ((ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto (x - V.z) :
          EuclideanSpace ℝ (Fin d)) = saddleY V x := by
      rw [Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.starProjection_orthogonal_val, Submodule.starProjection_unit_singleton ℝ he]
      rfl
    have hscont : Continuous (fun x => |saddleS V x|) := by
      unfold saddleS
      fun_prop
    have hY : Continuous (saddleY V) := by
      unfold saddleY saddleS
      fun_prop
    have hGcont : Continuous (fun x => saddleTransQuad V (saddleY V x)) :=
      hGa.continuous.comp hY
    have hsupp : tsupport (cutoff V χs χy) ⊆
        {x | |saddleS V x| ≤ 2 * neckj V r ∧
          saddleTransQuad V (saddleY V x) ≤ 3 * (r : ℝ) / 4} := by
      apply closure_minimal ?_
        ((isClosed_le hscont continuous_const).inter (isClosed_le hGcont continuous_const))
      intro x hx
      constructor
      · by_contra hn
        have hz := hszero (saddleS V x) (le_of_not_ge hn)
        exact hx (by simp only [cutoff, longitudinalCutoff, hz, zero_mul])
      · by_contra hn
        have hz := hyzero ((ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto (x - V.z))
          (by rw [hproj]; exact le_of_not_ge hn)
        exact hx (by simp only [cutoff, transverseCutoff, hz, mul_zero])
    have hjsq : (neckj V r) ^ 2 = (r : ℝ) / (8 * saddleLam V) :=
      Real.sq_sqrt (by positivity)
    have hlong (s : ℝ) (hs : |s| ≤ 2 * neckj V r) :
        saddleLongQuad V s ≤ (r : ℝ) / 4 := by
      have hsq : s ^ 2 ≤ (2 * neckj V r) ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hs 2
      have hbound := mul_le_mul_of_nonneg_left hsq (half_pos hlam).le
      have hcancel : saddleLam V * (neckj V r) ^ 2 = (r : ℝ) / 8 := by
        rw [hjsq]
        field_simp
      unfold saddleLongQuad
      nlinarith only [hbound, hcancel]
    have hneck : tsupport (cutoff V χs χy) ⊆ neck V r := by
      intro x hx
      obtain ⟨hs, hG⟩ := hsupp hx
      exact ⟨(hlong _ hs).trans_lt (by linarith only [hr]),
        hG.trans_lt (by linarith only [hr])⟩
    refine ⟨?_, hneck⟩
    obtain ⟨R, hR, hpotential⟩ := r.property.potential_bounds
    let h := V.U V.z + 27 / 32 * (r : ℝ)
    have hh : V.U V.z < h := by dsimp only [h]; linarith only [hr]
    have hrim : ∀ y ∈ (ℝ ∙ saddleAxis V)ᗮ,
        saddleTransQuad V y = (r : ℝ) → h < V.U (V.z + y) := by
      intro y hy hGy
      have hsy : saddleS V (V.z + y) = 0 := by
        simpa only [saddleS, add_sub_cancel_left] using
          Submodule.mem_orthogonal_singleton_iff_inner_right.mp hy
      have hyy : saddleY V (V.z + y) = y := by
        simp only [saddleY, hsy, zero_smul, sub_zero, add_sub_cancel_left]
      have hgy : saddleLongQuad V (saddleS V (V.z + y)) = 0 := by
        simp only [hsy, saddleLongQuad, zero_pow (by decide : 2 ≠ 0), mul_zero]
      have hyR : V.z + y ∈ neckBox V R := by
        change saddleLongQuad V (saddleS V (V.z + y)) < 5 * R ∧
          saddleTransQuad V (saddleY V (V.z + y)) < 2 * R
        rw [hgy, hyy, hGy]
        constructor <;> linarith only [hr, hR]
      have hU := (hpotential _ hyR).1
      rw [hgy, hyy, hGy] at hU
      dsimp only [h]
      linarith only [hU, hr]
    apply (isCompact_isPathConnected_sublevel V hh hrim).1.of_isClosed_subset
      (isClosed_tsupport _)
    intro x hx
    obtain ⟨hs, hG⟩ := hsupp hx
    have hg := hlong _ hs
    have hg₀ : 0 ≤ saddleLongQuad V (saddleS V x) :=
      mul_nonneg (half_pos hlam).le (sq_nonneg _)
    have hxR : x ∈ neckBox V R := by
      constructor <;> linarith only [hg, hG, hr, hR]
    have hU := (hpotential x hxR).2
    change V.U x ≤ h
    dsimp only [h]
    linarith only [hU, hG, hg₀]

end EyringKramer.CorrectorAnalysis
