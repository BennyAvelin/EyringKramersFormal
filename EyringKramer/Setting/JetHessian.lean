/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.SaddleCorrectorData
import EyringKramer.Setting.HessianTests

/-!
# Recovery of the saddle data from the quadratic jet

Evaluating the quadratic jet gives half the diagonal of the second derivative.
Polarization recovers its symmetric bilinear form and the coordinate Hessian.
Equality of the quadratic jets at two saddles gives equality of the canonical
projection, unit axis, negative eigenvalue magnitude, and positive definite precision
matrix. In the corrector data, equality of a jet of order `j` then identifies the
polynomial `P j`.
-/

public noncomputable section

open MvPolynomial

namespace EyringKramer

private lemma eval_jet_two {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (x v : EuclideanSpace ℝ (Fin d)) :
    eval (fun i => v i) (jet U hU x 2) =
      fderiv ℝ (fderiv ℝ U) x v v / 2 := by
  classical
  have hv : (∑ i, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
  simp only [jet, eval_sum, eval_mul, eval_C, eval_X,
    iteratedFDeriv_two_apply, Fin.prod_univ_two]
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin d)).symm]
  simp only [finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fintype.sum_prod_type]
  conv_rhs => rw [← hv]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.sum_div]
  norm_num [Nat.factorial]
  simp only [Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma hessianMatrix_eq_of_jet_two_eq {d : ℕ} (V W : EKPotential d)
    (x y : EuclideanSpace ℝ (Fin d))
    (h : jet V.U V.isEKPotential.smooth x 2 = jet W.U W.isEKPotential.smooth y 2) :
    hessianMatrix V.U V.isEKPotential.smooth x =
      hessianMatrix W.U W.isEKPotential.smooth y := by
  have hdiag (v : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fderiv ℝ V.U) x v v = fderiv ℝ (fderiv ℝ W.U) y v v := by
    have heval := congrArg (eval (fun i => v i)) h
    rw [eval_jet_two, eval_jet_two] at heval
    exact (div_left_inj₀ (by norm_num : (2 : ℝ) ≠ 0)).mp heval
  have hV : (hessianMatrix V.U V.isEKPotential.smooth x).IsHermitian :=
    isHermitian_hessianMatrix V.U V.isEKPotential.smooth x
  have hW : (hessianMatrix W.U W.isEKPotential.smooth y).IsHermitian :=
    isHermitian_hessianMatrix W.U W.isEKPotential.smooth y
  ext i j
  change fderiv ℝ (fderiv ℝ V.U) x (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) =
    fderiv ℝ (fderiv ℝ W.U) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have hi := hdiag (EuclideanSpace.single i 1)
  have hj := hdiag (EuclideanSpace.single j 1)
  have hij := hdiag (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)
  simp only [map_add, add_apply] at hij
  have hVij := hV.apply i j
  have hWij := hW.apply i j
  simp only [hessianMatrix, Matrix.of_apply, star_trivial] at hVij hWij
  rw [hVij, hWij] at hij
  linarith only [hi, hj, hij]

/-- The quadratic jet determines the Hessian and all canonical saddle data; each higher
Taylor polynomial in the corrector data depends on the corresponding jet alone. -/
theorem jet_two_determines_hessian {d : ℕ} (V W : EKPotential d) :
    (∀ x y : EuclideanSpace ℝ (Fin d),
      jet V.U V.isEKPotential.smooth x 2 = jet W.U W.isEKPotential.smooth y 2 →
      hessianMatrix V.U V.isEKPotential.smooth x =
        hessianMatrix W.U W.isEKPotential.smooth y) ∧
    (jet V.U V.isEKPotential.smooth V.z 2 = jet W.U W.isEKPotential.smooth W.z 2 →
      saddleProj V = saddleProj W ∧ saddleAxis V = saddleAxis W ∧
      saddleLam V = saddleLam W ∧ saddleAbsHessian V = saddleAbsHessian W ∧
      ∀ hV : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ hW : 0 < saddleLam W ∧ ‖saddleAxis W‖ = 1 ∧ (saddleAbsHessian W).PosDef,
        (saddleCorrectorData V hV).lam = (saddleCorrectorData W hW).lam ∧
        (saddleCorrectorData V hV).e = (saddleCorrectorData W hW).e ∧
        (saddleCorrectorData V hV).S = (saddleCorrectorData W hW).S ∧
        ∀ j : ℕ, jet V.U V.isEKPotential.smooth V.z j =
          jet W.U W.isEKPotential.smooth W.z j →
          (saddleCorrectorData V hV).P j = (saddleCorrectorData W hW).P j) := by
  refine ⟨hessianMatrix_eq_of_jet_two_eq V W, fun hjet => ?_⟩
  have hH := hessianMatrix_eq_of_jet_two_eq V W V.z W.z hjet
  have hproj : saddleProj V = saddleProj W := by
    unfold saddleProj
    rw [hH]
  have haxis : saddleAxis V = saddleAxis W := by
    unfold saddleAxis
    simp only [hproj]
  have hlam : saddleLam V = saddleLam W := by
    unfold saddleLam
    rw [hH, haxis]
  have habs : saddleAbsHessian V = saddleAbsHessian W := by
    unfold saddleAbsHessian
    rw [hH, hlam, haxis]
  refine ⟨hproj, haxis, hlam, habs, fun hV hW => ?_⟩
  exact ⟨hlam, haxis, habs, fun _ hj => hj⟩

end EyringKramer

end
