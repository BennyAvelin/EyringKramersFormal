/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.EKPotential
public import EyringKramer.Frozen.Defs.QuarticPotential

/-!
# Verification of the quartic double well

The critical points, Hessians, critical values, and confinement estimate realize
`quarticPotential` as an `EKPotential 2`, with the left well labeled `mA`.
-/

public noncomputable section

open Set
open scoped Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Quartic

private abbrev E := EuclideanSpace ℝ (Fin 2)

private def D (x : E) : E →L[ℝ] ℝ :=
  (x 0 ^ 3 - x 0) • EuclideanSpace.proj 0 + x 1 • EuclideanSpace.proj 1

private theorem smooth : ContDiff ℝ (⊤ : ℕ∞) quarticPotential := by
  unfold quarticPotential
  fun_prop

private theorem hasD (x : E) : HasFDerivAt quarticPotential (D x) x := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := x)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := x)
  convert ((((h0.pow 2).sub_const 1).pow 2).mul_const (1 / 4 : ℝ)).add
    ((h1.pow 2).mul_const (1 / 2 : ℝ)) using 1
  · funext y
    simp [quarticPotential, div_eq_mul_inv]
  · ext v
    simp [D]
    ring

private theorem fderiv_eq (x : E) : fderiv ℝ quarticPotential x = D x :=
  (hasD x).fderiv

private theorem second_apply (x v w : E) :
    fderiv ℝ (fderiv ℝ quarticPotential) x v w =
      (3 * x 0 ^ 2 - 1) * v 0 * w 0 + v 1 * w 1 := by
  have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := x)
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := x)
  have h := (((h0.pow 3).sub h0).smul_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0)).add
    (h1.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1))
  have heq : fderiv ℝ quarticPotential = D := funext fderiv_eq
  rw [heq]
  change HasFDerivAt D _ x at h
  rw [h.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.smulRight_apply,
    _root_.sub_apply, _root_.smul_apply, EuclideanSpace.coe_proj,
    smul_eq_mul, Nat.reduceSub, nsmul_eq_mul]
  ring

private theorem hessian_eq (h : ContDiff ℝ (⊤ : ℕ∞) quarticPotential) (x : E) :
    hessianMatrix quarticPotential h x = Matrix.diagonal ![3 * x 0 ^ 2 - 1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hessianMatrix, second_apply]

private theorem gradient_eq (x : E) :
    gradient quarticPotential x = !₂[x 0 ^ 3 - x 0, x 1] := by
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, fderiv_eq]
  ext v
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, D]
  ring

private theorem laplacian_eq (x : E) : Δ quarticPotential x = 3 * x 0 ^ 2 := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis quarticPotential
    (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp [Fin.sum_univ_two, iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply,
    second_apply]

private theorem norm_sq (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem confinement_formula (x : E) :
    ‖gradient quarticPotential x‖ ^ 2 / 4 - Δ quarticPotential x / 2 =
      ((x 0 ^ 3 - x 0) ^ 2 + x 1 ^ 2) / 4 - 3 * x 0 ^ 2 / 2 := by
  rw [gradient_eq, laplacian_eq, norm_sq]
  rfl

private theorem confinement_lower (x : E) :
    1 / 16 * (x 0 ^ 6 + x 1 ^ 2) - 16 ≤
      ‖gradient quarticPotential x‖ ^ 2 / 4 - Δ quarticPotential x / 2 := by
  rw [confinement_formula]
  have h := mul_nonneg (by positivity : 0 ≤ 3 * x 0 ^ 2 + 16)
    (sq_nonneg (x 0 ^ 2 - 4))
  nlinarith only [h, sq_nonneg (x 0), sq_nonneg (x 1)]

private theorem critical_iff (x : E) :
    fderiv ℝ quarticPotential x = 0 ↔
      x = !₂[-1, 0] ∨ x = !₂[1, 0] ∨ x = 0 := by
  constructor
  · intro h
    have h0 : x 0 ^ 3 - x 0 = 0 := by
      simpa [fderiv_eq, D] using congrArg (fun L : E →L[ℝ] ℝ => L !₂[1, 0]) h
    have h1 : x 1 = 0 := by
      simpa [fderiv_eq, D] using congrArg (fun L : E →L[ℝ] ℝ => L !₂[0, 1]) h
    have hf : x 0 * (x 0 - 1) * (x 0 + 1) = 0 := by nlinarith only [h0]
    rcases mul_eq_zero.mp hf with h | h
    · rcases mul_eq_zero.mp h with h | h
      · right; right
        ext i; fin_cases i <;> simp [h, h1]
      · right; left
        have hs : x 0 = 1 := by linarith only [h]
        ext i; fin_cases i <;> simp [hs, h1]
    · left
      have hs : x 0 = -1 := by linarith only [h]
      ext i; fin_cases i <;> simp [hs, h1]
  · rintro (rfl | rfl | rfl) <;> ext v <;> norm_num [fderiv_eq, D]

private theorem quadratic_lower :
    ∃ c > 0, ∃ C : ℝ, ∀ x : E, c * ‖x‖ ^ 2 - C ≤ quarticPotential x := by
  refine ⟨1 / 4, by norm_num, 1, ?_⟩
  intro x
  rw [norm_sq]
  unfold quarticPotential
  nlinarith only [sq_nonneg (x 0 ^ 2 - 2), sq_nonneg (x 0), sq_nonneg (x 1)]

private theorem confinement :
    ∃ K : Set E, IsCompact K ∧
      ∀ x ∉ K, 1 ≤ ‖gradient quarticPotential x‖ ^ 2 / 4 - Δ quarticPotential x / 2 := by
  refine ⟨Metric.closedBall 0 32, isCompact_closedBall _ _, ?_⟩
  intro x hx
  have hn : 32 < ‖x‖ := by simpa using hx
  have hn2 : 32 ^ 2 < x 0 ^ 2 + x 1 ^ 2 := by
    rw [← norm_sq]
    nlinarith only [hn, norm_nonneg x]
  have h := mul_nonneg (by positivity : 0 ≤ x 0 ^ 2 + 2)
    (sq_nonneg (x 0 ^ 2 - 1))
  have hl := confinement_lower x
  nlinarith only [h, hl, hn2, sq_nonneg (x 0)]

private theorem nonneg (x : E) : 0 ≤ quarticPotential x := by
  unfold quarticPotential
  positivity

private theorem local_min (x : E) (h : quarticPotential x = 0) :
    IsLocalMin quarticPotential x := by
  apply Filter.Eventually.of_forall
  intro y
  rw [h]
  exact nonneg y

private theorem index_one :
    (((Matrix.diagonal ![-1, 1] : Matrix (Fin 2) (Fin 2) ℝ).charpoly.roots).filter
      (fun r => r < 0)).card = 1 := by
  rw [Matrix.charpoly_diagonal]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _))]
  rw [Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  norm_num

private theorem admissible : IsEKPotential quarticPotential !₂[-1, 0] !₂[1, 0] 0 where
  two_le_dim := by norm_num
  smooth := smooth
  quadratic_lower := quadratic_lower
  confinement := confinement
  fderiv_eq_zero_iff := critical_iff
  mA_ne_mB := by
    intro h
    have := congrArg (fun x : E => x 0) h
    norm_num at this
  mA_ne_z := by
    intro h
    have := congrArg (fun x : E => x 0) h
    norm_num at this
  mB_ne_z := by
    intro h
    have := congrArg (fun x : E => x 0) h
    norm_num at this
  isLocalMin_mA := local_min _ (by norm_num [quarticPotential])
  isLocalMin_mB := local_min _ (by norm_num [quarticPotential])
  det_mA_ne_zero := by norm_num [hessian_eq, Matrix.det_diagonal, Fin.prod_univ_two]
  det_mB_ne_zero := by norm_num [hessian_eq, Matrix.det_diagonal, Fin.prod_univ_two]
  det_z_ne_zero := by norm_num [hessian_eq, Matrix.det_diagonal, Fin.prod_univ_two]
  index_one := by simpa [hessian_eq] using index_one
  height := by norm_num [quarticPotential]

/-- The quartic double well satisfies every potential assumption, with explicit critical
Hessians, critical values, and a polynomial confinement estimate. -/
theorem potential_verification :
    ∃ V : EKPotential 2, V.U = quarticPotential ∧ V.mA = !₂[-1, 0] ∧
      V.mB = !₂[1, 0] ∧ V.z = 0 ∧
      hessianMatrix V.U V.isEKPotential.smooth V.mA = Matrix.diagonal ![2, 1] ∧
      hessianMatrix V.U V.isEKPotential.smooth V.mB = Matrix.diagonal ![2, 1] ∧
      hessianMatrix V.U V.isEKPotential.smooth V.z = Matrix.diagonal ![-1, 1] ∧
      V.U V.mA = 0 ∧ V.U V.mB = 0 ∧ V.U V.z = 1 / 4 ∧
      (∀ x, ‖gradient V.U x‖ ^ 2 / 4 - Δ V.U x / 2 =
        ((x 0 ^ 3 - x 0) ^ 2 + x 1 ^ 2) / 4 - 3 * x 0 ^ 2 / 2) ∧
      ∃ c > 0, ∃ C : ℝ, ∀ x, c * (x 0 ^ 6 + x 1 ^ 2) - C ≤
        ‖gradient V.U x‖ ^ 2 / 4 - Δ V.U x / 2 := by
  let V : EKPotential 2 := ⟨quarticPotential, !₂[-1, 0], !₂[1, 0], 0, admissible⟩
  refine ⟨V, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change hessianMatrix quarticPotential _ !₂[-1, 0] = _
    norm_num [hessian_eq]
  · change hessianMatrix quarticPotential _ !₂[1, 0] = _
    norm_num [hessian_eq]
  · change hessianMatrix quarticPotential _ 0 = _
    norm_num [hessian_eq]
  · norm_num [V, quarticPotential]
  · norm_num [V, quarticPotential]
  · norm_num [V, quarticPotential]
  · exact confinement_formula
  · exact ⟨1 / 16, by norm_num, 16, confinement_lower⟩

end EyringKramer.Quartic
