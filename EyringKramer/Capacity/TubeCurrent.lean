/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Capacity.Flow

/-! # The unit current in the access tube

The normalized tube current `tubeCurrent` has the chart formula and zero extension. The cutoff
is one at the origin, so its nonnegative Gaussian mass is positive.
-/

public noncomputable section

open MeasureTheory Set Matrix
open scoped RealInnerProductSpace

namespace EyringKramer

private theorem cutoffNormalization_pos {d : ℕ} {V : EKPotential d}
    (r : {r : ℝ // IsNeckScale V r}) (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsTransverseCutoff V r χ) (ε : Ioc (0 : ℝ) 1) :
    0 < cutoffNormalization V r χ ε := by
  let Y := (ℝ ∙ saddleAxis V)ᗮ
  let f : Y → ℝ := fun y => χ y * Real.exp (-saddleTransQuad V y / ε)
  have hquad : Continuous (fun y : Y => saddleTransQuad V y) :=
    (continuous_saddleTransQuad V).comp continuous_subtypeVal
  have hf : Continuous f := hχ.1.continuous.mul (Real.continuous_exp.comp
    (hquad.neg.div_const _))
  have hfc : HasCompactSupport f := hχ.2.1.mul_right
  have hq0 : saddleTransQuad V (0 : Y) = 0 := by
    simp only [Submodule.coe_zero, saddleTransQuad, WithLp.ofLp_zero, mulVec_zero,
      dotProduct_zero, mul_zero]
  have hχ0 : χ (0 : Y) = 1 := hχ.2.2.2.2.1 _ (by
    rw [hq0]
    exact (div_pos r.property.pos (by norm_num)).le)
  have hf0 : f (0 : Y) ≠ 0 := by
    simp only [f, hχ0, hq0, neg_zero, zero_div, Real.exp_zero, mul_one, ne_eq,
      one_ne_zero, not_false_eq_true]
  have hpos : 0 < ∫ y, f y :=
    hf.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfc
      (fun y => mul_nonneg (hχ.2.2.2.1 y).1 (Real.exp_pos _).le) hf0
  change 0 < ∫ y in neckY V r, f y
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact hpos
  · intro y hy
    have hχy : χ y = 0 := image_eq_zero_of_notMem_tsupport (fun h => hy (hχ.2.2.1 h))
    exact mul_eq_zero_of_left hχy _

/--
For an admissible transverse cutoff, the normalization is positive and the transverse flux
integrates to one. The tube current has the Jacobian-normalized chart formula and vanishes
outside `tubeImage T`; the two end disks lie inside the respective terminals.
-/
theorem tube_current_spec {d : ℕ} {V : EKPotential d} (Tm : Terminals V)
    (r : {r : ℝ // IsNeckScale V r}) (ς : ℝ) (_hς : IsWellAOrientation V ς)
    (T : AccessTube V Tm r ς) (χ : (ℝ ∙ saddleAxis V)ᗮ → ℝ)
    (hχ : IsTransverseCutoff V r χ) (ε : Ioc (0 : ℝ) 1) :
    0 < cutoffNormalization V r χ ε ∧
      (∫ y in neckY V r, transverseFluxDensity V r χ ε y) = 1 ∧
      (∀ q : tubeParameterSet T, tubeCurrent r T χ ε (T.Ψ q) =
        (transverseFluxDensity V r χ ε q.val.2 / tubeJacobian T q) •
          fderiv ℝ T.Ψ q (1, 0)) ∧
      (∀ x ∉ tubeImage T, tubeCurrent r T χ ε x = 0) ∧
      (∀ y ∈ closure (neckY V r), T.Ψ (T.tMinus, y) ∈ interior Tm.A ∧
        T.Ψ (T.tPlus, y) ∈ interior Tm.B) := by
  classical
  have hZ := cutoffNormalization_pos r χ hχ ε
  refine ⟨hZ, ?_, ?_, ?_, fun y hy => ⟨T.left_end_mem y hy, T.right_end_mem y hy⟩⟩
  · simp only [transverseFluxDensity, integral_div]
    exact div_self hZ.ne'
  · intro q
    have hq : T.Ψ q ∈ tubeImage T := ⟨q, rfl⟩
    simp only [tubeCurrent, dite_eq_left hq]
    have hinv :
        (Equiv.ofInjective (tubeEmbedding T) (tubeEmbedding T).injective).symm
          ⟨T.Ψ q, hq⟩ = q := Equiv.ofInjective_symm_apply _ q
    rw [hinv]
  · intro x hx
    simp only [tubeCurrent, dite_eq_right hx]

end EyringKramer

end
