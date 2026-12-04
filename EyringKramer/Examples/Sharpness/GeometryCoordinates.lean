/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Sharpness.CompetitorCoordinates
public import EyringKramer.Geometry.Integrals

/-! # Physical coordinates for the exact geometric estimates

The saddle axis agrees with the physical horizontal axis, and the potential is
exactly quadratic on the central transverse cut. Its transverse Gaussian integral
has normalization `saddleZ`.
-/

public noncomputable section

open Set Matrix MeasureTheory
open scoped RealInnerProductSpace

namespace EyringKramer.Sharpness

/-- The central transverse potential is exactly quadratic on the whole hyperplane. -/
theorem model_central_potential (M : Model) (y : (ℝ ∙ saddleAxis M.V)ᗮ) :
    M.V.U (M.V.z + y) = M.V.U M.V.z + saddleTransQuad M.V y := by
  have hφ : M.coupling.φ 0 = 0 := by
    simpa only [zero_pow two_ne_zero] using M.coupling.near_zero.self_of_nhds
  rw [model_z_eq_zero, zero_add, M.potential_eq, potential, potential,
    Competitor.transverse_zero, hφ, Competitor.transverse_quad_subtype]
  simp only [PiLp.zero_apply, zero_pow two_ne_zero, mul_zero, zero_div, add_zero]
  ring

/-- The axis parametrization agrees with the physical horizontal axis. -/
theorem model_axis_point (M : Model) (s : ℝ) :
    M.V.z + s • saddleAxis M.V = point s 0 := by
  rw [model_z_eq_zero, zero_add, (saddle_data M).2.1]
  ext i
  fin_cases i <;> simp [point]

/-- The intrinsic transverse Gaussian has the same normalization as `saddleZ`. -/
theorem model_transverse_gaussian (M : Model) (ε : Ioc (0 : ℝ) 1) :
    Integrable (fun y : (ℝ ∙ saddleAxis M.V)ᗮ =>
      Real.exp (-saddleTransQuad M.V y / ε)) ∧
    (∫ y : (ℝ ∙ saddleAxis M.V)ᗮ, Real.exp (-saddleTransQuad M.V y / ε)) =
      saddleZ M.V ε := by
  let e := Competitor.transverseEquiv M
  have hphase (s : ℝ) :
      -saddleTransQuad M.V (e s) / (ε : ℝ) = -(M.b / (2 * (ε : ℝ))) * s ^ 2 := by
    rw [Competitor.transverse_quad_subtype]
    change -(M.b / 2 * s ^ 2) / (ε : ℝ) = _
    ring
  have hi : Integrable (fun y : (ℝ ∙ saddleAxis M.V)ᗮ =>
      Real.exp (-saddleTransQuad M.V y / ε)) := by
    apply (e.measurePreserving.integrable_comp_emb e.toHomeomorph.measurableEmbedding).mp
    simpa only [Function.comp_def, hphase] using
      integrable_exp_neg_mul_sq (div_pos M.b_pos (mul_pos two_pos ε.property.1))
  refine ⟨hi, ?_⟩
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding]
  simp only [hphase]
  rw [integral_gaussian, (Competitor.gaussian_normalizations M ε).2]
  congr 1
  field_simp

end EyringKramer.Sharpness

end
