/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Exponent

/-! # L¹ duality and self-adjoint contractions

Tau Ceti supplies the L∞ norming witness and the finite-measure exponent inclusion.
A self-adjoint L² operator which preserves constant bounds contracts the L¹ norm
on L², and extends to L¹ by density of simple functions.
-/

public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Localization

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem linfty_ae_bound (v : Lp ℝ ⊤ μ) (hv : ‖v‖ ≤ 1) :
    ∀ᵐ x ∂μ, |v x| ≤ 1 := by
  have h : ∀ᵐ x ∂μ, ‖v x‖ ≤ ‖v‖ :=
    ae_le_lpNorm_exponent_top (Lp.memLp v)
  filter_upwards [h] with x hx
  exact hx.trans hv

private theorem integral_mul_bound (u : Lp ℝ 1 μ) {v : X → ℝ}
    (hv : ∀ᵐ x ∂μ, |v x| ≤ 1) : |∫ x, u x * v x ∂μ| ≤ ‖u‖ := by
  rw [L1.norm_eq_integral_norm]
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (L1.integrable_coeFn u).norm
  filter_upwards [hv] with x hx
  simpa only [Real.norm_eq_abs, abs_mul, mul_one] using
    mul_le_mul_of_nonneg_left hx (abs_nonneg (u x))

private theorem exists_norming_function (u : Lp ℝ 1 μ) :
    ∃ v : Lp ℝ ⊤ μ, ‖v‖ ≤ 1 ∧ |∫ x, u x * v x ∂μ| = ‖u‖ := by
  obtain ⟨v, hv, heq⟩ := Lp.exists_norm_le_one_integral_mul_eq u
  refine ⟨v, hv, ?_⟩
  rw [heq, RCLike.ofReal_real_eq_id, id_eq, abs_of_nonneg (norm_nonneg u)]

private theorem l1_dual_norm (u : Lp ℝ 1 μ) :
    ‖u‖ = sSup {a : ℝ | ∃ v : Lp ℝ ⊤ μ,
      ‖v‖ ≤ 1 ∧ a = |∫ x, u x * v x ∂μ|} := by
  obtain ⟨v, hv, heq⟩ := exists_norming_function u
  have hb : BddAbove {a : ℝ | ∃ v : Lp ℝ ⊤ μ,
      ‖v‖ ≤ 1 ∧ a = |∫ x, u x * v x ∂μ|} := by
    refine ⟨‖u‖, ?_⟩
    rintro a ⟨w, hw, rfl⟩
    exact integral_mul_bound u (linfty_ae_bound w hw)
  have hm : ‖u‖ ∈ {a : ℝ | ∃ v : Lp ℝ ⊤ μ,
      ‖v‖ ≤ 1 ∧ a = |∫ x, u x * v x ∂μ|} := ⟨v, hv, heq.symm⟩
  apply le_antisymm
  · exact le_csSup hb hm
  · apply csSup_le ⟨_, hm⟩
    rintro a ⟨w, hw, rfl⟩
    exact integral_mul_bound u (linfty_ae_bound w hw)

variable [IsFiniteMeasure μ]

private def l2ToL1 : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 1 μ :=
  (Lp.ofExponentLEL ℝ ℝ (by norm_num : (1 : ℝ≥0∞) ≤ 2)).toLinearMap

private theorem l2ToL1_ae (u : Lp ℝ 2 μ) : l2ToL1 u =ᵐ[μ] u :=
  .of_eq (Lp.coeFn_ofExponentLEL (𝕜 := ℝ) (by norm_num : (1 : ℝ≥0∞) ≤ 2) u)

private theorem denseRange_l2ToL1 : DenseRange (l2ToL1 (μ := μ)) := by
  apply (Lp.simpleFunc.denseRange (E := ℝ) (μ := μ) (p := 1) (by simp)).mono
  rintro _ ⟨s, rfl⟩
  let t := Lp.simpleFunc.toSimpleFunc s
  let u := (t.memLp_of_isFiniteMeasure 2 μ).toLp t
  refine ⟨u, Lp.ext ?_⟩
  exact (l2ToL1_ae u).trans
    ((MemLp.coeFn_toLp _).trans (Lp.simpleFunc.toSimpleFunc_eq_toFun s))

private theorem l2_l1_contraction (P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hP : IsSelfAdjoint P)
    (hbound : ∀ (u : Lp ℝ 2 μ) (M : ℝ), 0 ≤ M →
      (∀ᵐ x ∂μ, |u x| ≤ M) → ∀ᵐ x ∂μ, |P u x| ≤ M)
    (u : Lp ℝ 2 μ) : ‖l2ToL1 (P u)‖ ≤ ‖l2ToL1 u‖ := by
  obtain ⟨v, hv, heq⟩ := exists_norming_function (l2ToL1 (P u))
  have hv₂ : MemLp v 2 μ := (Lp.memLp v).mono_exponent le_top
  let v₂ : Lp ℝ 2 μ := hv₂.toLp v
  have hveq : v₂ =ᵐ[μ] v := hv₂.coeFn_toLp
  have hvb : ∀ᵐ x ∂μ, |v₂ x| ≤ 1 := by
    filter_upwards [hveq, linfty_ae_bound v hv] with x hx hbx
    simpa only [hx] using hbx
  have hsym : (∫ x, (P u) x * v₂ x ∂μ) = ∫ x, u x * (P v₂) x ∂μ := by
    simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, mul_comm,
      ContinuousLinearMap.coe_coe] using
      hP.isSymmetric u v₂
  calc
    ‖l2ToL1 (P u)‖ = |∫ x, (l2ToL1 (P u)) x * v x ∂μ| := heq.symm
    _ = |∫ x, (P u) x * v₂ x ∂μ| := by
      congr 1
      apply integral_congr_ae
      filter_upwards [l2ToL1_ae (P u), hveq] with x hx hy
      rw [hx, hy]
    _ = |∫ x, u x * (P v₂) x ∂μ| := congrArg abs hsym
    _ = |∫ x, (l2ToL1 u) x * (P v₂) x ∂μ| := by
      congr 1
      apply integral_congr_ae
      filter_upwards [l2ToL1_ae u] with x hx
      rw [hx]
    _ ≤ ‖l2ToL1 u‖ := integral_mul_bound _ (hbound v₂ 1 zero_le_one hvb)

/-- L¹ duality and the L¹ contraction extending a self-adjoint L² contraction on bounds. -/
theorem selfAdjoint_l1_contraction (μ : Measure X) [IsFiniteMeasure μ]
    (P : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hP : IsSelfAdjoint P)
    (hbound : ∀ (u : Lp ℝ 2 μ) (M : ℝ), 0 ≤ M →
      (∀ᵐ x ∂μ, |u x| ≤ M) → ∀ᵐ x ∂μ, |P u x| ≤ M) :
    (∀ u : Lp ℝ 1 μ, ‖u‖ = sSup {a : ℝ | ∃ v : Lp ℝ ⊤ μ,
      ‖v‖ ≤ 1 ∧ a = |∫ x, u x * v x ∂μ|}) ∧
      ∃ Q : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ, ‖Q‖ ≤ 1 ∧
        ∀ (u : Lp ℝ 2 μ) (v : Lp ℝ 1 μ),
          (u : X → ℝ) =ᵐ[μ] v → (P u : X → ℝ) =ᵐ[μ] Q v := by
  refine ⟨l1_dual_norm, ?_⟩
  let e : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 1 μ := l2ToL1
  let f : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 1 μ := e.comp P.toLinearMap
  have hd : DenseRange e := denseRange_l2ToL1
  have hb : ∀ u, ‖f u‖ ≤ 1 * ‖e u‖ := by
    intro u
    simpa only [f, e, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, one_mul] using
      l2_l1_contraction P hP hbound u
  refine ⟨f.extendOfNorm e, LinearMap.opNorm_extendOfNorm_le hd zero_le_one hb, ?_⟩
  intro u v huv
  have hev : e u = v := Lp.ext ((l2ToL1_ae u).trans huv)
  rw [← hev, LinearMap.extendOfNorm_eq hd ⟨1, hb⟩]
  exact (l2ToL1_ae (P u)).symm

end EyringKramer.Localization

end
