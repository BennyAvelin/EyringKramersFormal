/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Analysis.Trial
import EyringKramer.Correctors.Analysis.Taylor

/-! # Cutoff bounds and rescaling for corrector integrals

The product cutoff is continuously differentiable and takes values in the unit interval. The Taylor
weight is continuous. Translation and dilation give the change of variables for the corrector
integrals.
-/

public section

open MeasureTheory

namespace EyringKramer.CorrectorAnalysis

variable {d : ℕ}

/-- A cutoff pair gives a continuous cutoff in physical coordinates. -/
theorem continuous_cutoff (V : EKPotential d) {r : ℝ} {χs : ℝ → ℝ}
    {χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ} (hχ : IsCutoffPair V r χs χy) :
    Continuous (cutoff V χs χy) := by
  obtain ⟨hχs, hχy, _⟩ := hχ
  unfold cutoff longitudinalCutoff transverseCutoff saddleS
  fun_prop

/-- For a cutoff pair, the product cutoff takes values in `[0, 1]`. -/
theorem cutoff_mem_Icc (V : EKPotential d) {r : ℝ} {χs : ℝ → ℝ}
    {χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ} (hχ : IsCutoffPair V r χs χy)
    (x : EuclideanSpace ℝ (Fin d)) : cutoff V χs χy x ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨_, _, _, _, hs, hy, _⟩ := hχ
  exact ⟨mul_nonneg (hs _).1 (hy _).1,
    (mul_le_of_le_one_left (hy _).1 (hs _).2).trans (hy _).2⟩

/-- The Taylor weight is continuous in the spatial variable at each fixed scaling parameter. -/
theorem continuous_weight (V : EKPotential d) (r : {r : ℝ // IsNeckScale V r})
    (t : ℝ) : Continuous (weight V t) := by
  exact (((taylor_continuation V r).1.comp₂ contDiff_const contDiff_id).neg.exp).continuous

/-- Translation by `z` and dilation by `δ > 0` rescale the ambient Lebesgue integral by the
Jacobian factor `δ^d`. -/
theorem integral_eq_pow_mul_integral_add_smul (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    ∫ x, f x = δ ^ d * ∫ ξ, f (z + δ • ξ) := by
  let g := fun ξ : EuclideanSpace ℝ (Fin d) => f (z + δ • ξ)
  calc
    _ = ∫ x, f (z + x) := (integral_add_left_eq_self f z).symm
    _ = ∫ x : EuclideanSpace ℝ (Fin d), g (δ⁻¹ • x) := by
      congr 1 with x
      dsimp only [g]
      rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]
    _ = _ := by
      rw [Measure.integral_comp_inv_smul_of_nonneg volume g hδ.le,
        finrank_euclideanSpace_fin, smul_eq_mul]

/-- For a cutoff pair, the product cutoff in physical coordinates is continuously differentiable. -/
theorem contDiff_one_cutoff (V : EKPotential d) {r : ℝ}
    {χs : ℝ → ℝ} {χy : (ℝ ∙ saddleAxis V)ᗮ → ℝ}
    (hχ : IsCutoffPair V r χs χy) : ContDiff ℝ 1 (cutoff V χs χy) := by
  have hs : ContDiff ℝ 1 (saddleS V) :=
    (innerSL ℝ (saddleAxis V)).contDiff.comp (contDiff_id.sub contDiff_const)
  have hy : ContDiff ℝ 1
      (fun x : EuclideanSpace ℝ (Fin d) =>
        (ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto (x - V.z)) :=
    (ℝ ∙ saddleAxis V)ᗮ.orthogonalProjectionOnto.contDiff.comp
      (contDiff_id.sub contDiff_const)
  exact ((hχ.1.of_le (by simp)).comp hs).mul ((hχ.2.1.of_le (by simp)).comp hy)

end EyringKramer.CorrectorAnalysis

end
