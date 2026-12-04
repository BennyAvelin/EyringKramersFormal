/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Algebra.SourceFrame
public import EyringKramer.Correctors.Algebra.OrthogonalInvariance
public import EyringKramer.Frozen.Defs.GaussMean
import EyringKramer.Lib.Calculus.SmoothTaylor
import EyringKramer.Setting.SaddleTaylor
import EyringKramer.Frozen.Thm.SaddleAxisSpec

/-!
# Calculus in the source saddle frame

An orthogonal saddle chart pulls back Taylor jets and conjugates the saddle precision.
Positive definiteness follows from the longitudinal eigenvalue and the positive transverse
Hessian. Polynomial means under the centered Gaussian are preserved when the polynomial
and precision are transformed together.
-/

public noncomputable section

open Matrix MvPolynomial
open scoped RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-- The iterated derivative of the pulled-back potential at zero is the derivative at the
saddle evaluated on the images of the input vectors under `O`. -/
theorem iteratedFDeriv_sourcePotential (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (j : ℕ)
    (v : Fin j → EuclideanSpace ℝ (Fin d)) :
    iteratedFDeriv ℝ j (sourcePotential V O) 0 v =
      iteratedFDeriv ℝ j V.U V.z (fun k => O (v k)) := by
  unfold sourcePotential
  have h := O.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right
    (f := fun x => V.U (V.z + x))
    (V.isEKPotential.smooth.comp (contDiff_const.add contDiff_id)) 0
    (i := j) (by simp only [WithTop.le_coe_top, ne_eq, WithTop.natCast_ne_top, not_false_eq_true])
  change iteratedFDeriv ℝ j ((fun x => V.U (V.z + x)) ∘
    O.toContinuousLinearEquiv.toContinuousLinearMap) 0 = _ at h
  have ha := congrArg (fun A => A v) h
  simpa only [sourcePotential, Function.comp_def,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    map_zero, iteratedFDeriv_comp_add_left, add_zero] using ha

/-- Each Taylor jet of the pulled-back potential at zero is the orthogonal pullback of the
corresponding jet at the saddle. -/
theorem jet_sourcePotential (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    jet (sourcePotential V O) (contDiff_sourcePotential V O) 0 j =
      polyComp O (jet V.U V.isEKPotential.smooth V.z j) := by
  apply MvPolynomial.funext
  intro x
  let ξ := WithLp.toLp 2 x
  change eval (WithLp.ofLp ξ) _ = eval (WithLp.ofLp ξ) _
  rw [eval_polyComp, eval_jet, eval_jet, iteratedFDeriv_sourcePotential]

/-- The Hessian at zero of the pulled-back potential is `Oᵀ D²U(z) O` in standard coordinates. -/
theorem hessianMatrix_sourcePotential (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    hessianMatrix (sourcePotential V O) (contDiff_sourcePotential V O) 0 =
      (frameMatrix O)ᵀ * hessianMatrix V.U V.isEKPotential.smooth V.z * frameMatrix O := by
  ext i j
  have h := iteratedFDeriv_sourcePotential V O 2
    (![EuclideanSpace.single i 1, EuclideanSpace.single j 1])
  simp only [iteratedFDeriv_two_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  rw [hessianMatrix, of_apply, h]
  have hexp (k : Fin d) : O (EuclideanSpace.single k 1) =
      ∑ a, frameMatrix O a k • EuclideanSpace.single a 1 := by
    simpa only [frameMatrix, of_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (O (EuclideanSpace.single k 1))).symm
  rw [hexp i, hexp j]
  simp only [map_sum, map_smul, sum_apply,
    smul_apply, smul_eq_mul, Matrix.mul_apply, transpose_apply,
    hessianMatrix, of_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The source axis is carried to the oriented canonical saddle axis. -/
theorem frameMatrix_sourceAxis (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ς : ℝ)
    (hO : IsSaddleFrame V O ς) :
    frameMatrix O *ᵥ WithLp.ofLp (sourceAxis V) =
      ς • WithLp.ofLp (saddleAxis V) := by
  rw [frameMatrix_mulVec, show O (sourceAxis V) = ς • saddleAxis V from hO.2,
    WithLp.ofLp_smul]

/-- The frame matrix times its transpose is the identity in either order, and its inverse
equals its transpose. -/
theorem frameMatrix_orthogonal
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (frameMatrix O)ᵀ * frameMatrix O = 1 ∧
      frameMatrix O * (frameMatrix O)ᵀ = 1 ∧ (frameMatrix O)⁻¹ = (frameMatrix O)ᵀ := by
  have h := transpose_frameMatrix_mul_self O
  exact ⟨h, mul_eq_one_comm.mp h, Matrix.inv_eq_left_inv h⟩

/-- The transpose frame sends the canonical axis to the oriented source axis. -/
theorem transpose_frameMatrix_saddleAxis (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ς : ℝ)
    (hO : IsSaddleFrame V O ς) :
    (frameMatrix O)ᵀ *ᵥ WithLp.ofLp (saddleAxis V) =
      ς • WithLp.ofLp (sourceAxis V) := by
  have hsign := hO.sign_mul_self
  have h := congrArg (fun v => (frameMatrix O)ᵀ *ᵥ v) (frameMatrix_sourceAxis V O ς hO)
  rw [mulVec_mulVec, (frameMatrix_orthogonal O).1, one_mulVec, mulVec_smul] at h
  calc
    _ = (ς * ς) • ((frameMatrix O)ᵀ *ᵥ WithLp.ofLp (saddleAxis V)) := by
      rw [hsign, one_smul]
    _ = ς • WithLp.ofLp (sourceAxis V) := by rw [← smul_smul, ← h]

/-- In a saddle frame, the precision is `Oᵀ S O`, where `S` is `saddleAbsHessian V`. -/
theorem sourcePrecision_conjugate (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ς : ℝ)
    (hO : IsSaddleFrame V O ς) :
    sourcePrecision V O =
      (frameMatrix O)ᵀ * saddleAbsHessian V * frameMatrix O := by
  have he := transpose_frameMatrix_saddleAxis V O ς hO
  have hsign := hO.sign_mul_self
  rw [sourcePrecision, hessianMatrix_sourcePotential, saddleAbsHessian,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_vecMulVec, vecMulVec_mul, ← mulVec_transpose, he]
  congr 1
  ext i j
  change (2 * saddleLam V) * (sourceAxis V i * sourceAxis V j) =
    (2 * saddleLam V) * ((ς * sourceAxis V i) * (ς * sourceAxis V j))
  linear_combination -(2 * saddleLam V * sourceAxis V i * sourceAxis V j) * hsign

/-- The source axis is an eigenvector of its precision with eigenvalue `λ`. -/
theorem sourcePrecision_mulVec_sourceAxis (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ς : ℝ)
    (hO : IsSaddleFrame V O ς) :
    sourcePrecision V O *ᵥ WithLp.ofLp (sourceAxis V) =
      saddleLam V • WithLp.ofLp (sourceAxis V) := by
  obtain ⟨_, hn, heig, _, _, _⟩ := saddleAxis_spec V
  have hn' : WithLp.ofLp (saddleAxis V) ⬝ᵥ WithLp.ofLp (saddleAxis V) = 1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using
      (show ⟪saddleAxis V, saddleAxis V⟫ = 1 by
        rw [real_inner_self_eq_norm_sq, hn, one_pow])
  have he : saddleAbsHessian V *ᵥ WithLp.ofLp (saddleAxis V) =
      saddleLam V • WithLp.ofLp (saddleAxis V) := by
    rw [saddleAbsHessian, add_mulVec, smul_mulVec, heig, vecMulVec_mulVec, hn',
      op_smul_eq_smul, one_smul]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hsign := hO.sign_mul_self
  rw [sourcePrecision_conjugate V O ς hO, ← mulVec_mulVec, frameMatrix_sourceAxis V O ς hO,
    mulVec_smul, ← mulVec_mulVec, he, mulVec_smul,
    transpose_frameMatrix_saddleAxis V O ς hO]
  simp only [smul_smul]
  congr 1
  calc
    ς * (saddleLam V * ς) = saddleLam V * (ς * ς) := by ring
    _ = saddleLam V := by rw [hsign, mul_one]

/-- If the canonical saddle precision is positive definite, so is the precision in any saddle
frame. The quadratic form splits into the positive longitudinal and transverse blocks. -/
theorem sourcePrecision_posDef (V : EKPotential d)
    (hS : (saddleAbsHessian V).PosDef)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ς : ℝ)
    (hO : IsSaddleFrame V O ς) : (sourcePrecision V O).PosDef := by
  classical
  obtain ⟨_, _, _, _, hTaylor⟩ := (saddle_taylor V).2.2
  have hQ := (hTaylor O ς hO).1
  have hlam := (saddleAxis_spec V).1
  have hHerm : (sourcePrecision V O).IsHermitian := by
    rw [sourcePrecision_conjugate V O ς hO]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_conjTranspose_mul_mul (frameMatrix O) hS.isHermitian
  have heig := sourcePrecision_mulVec_sourceAxis V O ς hO
  have htail (i j : Fin (d - 1)) :
      sourcePrecision V O (transverseIdx i) (transverseIdx j) =
        frameTransverseHessian V O i j := by
    have hi : sourceAxis V (transverseIdx i) = 0 := by
      simp [sourceAxis, saddleIdx, transverseIdx, Fin.ext_iff]
    have hj : sourceAxis V (transverseIdx j) = 0 := by
      simp [sourceAxis, saddleIdx, transverseIdx, Fin.ext_iff]
    simp only [sourcePrecision, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
      hi, hj, zero_mul, smul_zero, add_zero, hessianMatrix_sourcePotential,
      frameTransverseHessian, of_apply, Matrix.mul_apply, transpose_apply,
      frameMatrix, dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hHerm
  intro x hx
  rw [star_trivial]
  cases d with
  | zero => exact Fin.elim0 (saddleIdx V)
  | succ n =>
    have hcol (i : Fin (n + 1)) : sourcePrecision V O i 0 =
        if i = 0 then saddleLam V else 0 := by
      have h := congrFun heig i
      simpa [sourceAxis, saddleIdx, Matrix.mulVec_single_one, Pi.single_apply,
        PiLp.single_apply] using h
    have hrow (i : Fin (n + 1)) : sourcePrecision V O 0 i =
        if i = 0 then saddleLam V else 0 := by
      rw [show sourcePrecision V O 0 i = sourcePrecision V O i 0 by
        simpa only [star_trivial] using hHerm.apply i 0]
      exact hcol i
    have htail' (i j : Fin n) : sourcePrecision V O i.succ j.succ =
        frameTransverseHessian V O i j := htail i j
    have hquad : x ⬝ᵥ sourcePrecision V O *ᵥ x =
        saddleLam V * x 0 ^ 2 +
          (fun i : Fin n => x i.succ) ⬝ᵥ frameTransverseHessian V O *ᵥ
            (fun i : Fin n => x i.succ) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, hcol, hrow, htail',
        ite_true, Fin.succ_ne_zero, ite_false, zero_mul, Finset.sum_const_zero,
        add_zero, zero_add]
      congr 1
      ring
    rw [hquad]
    by_cases ht : (fun i : Fin n => x i.succ) = 0
    · have hx0 : x 0 ≠ 0 := by
        intro hz
        apply hx
        funext i
        cases i using Fin.cases with
        | zero => exact hz
        | succ i => exact congrFun ht i
      rw [ht, mulVec_zero, dotProduct_zero, add_zero]
      exact mul_pos hlam (sq_pos_of_ne_zero hx0)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hlam.le (sq_nonneg _))
        (by simpa only [star_trivial] using hQ.dotProduct_mulVec_pos ht)

/-- The centered Gaussian mean of a pulled-back polynomial with source precision equals its
mean with canonical precision, for a saddle frame and positive definite precisions. -/
theorem gaussMean_sourcePrecision (V : EKPotential d)
    (hS : (saddleAbsHessian V).PosDef)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ς : ℝ)
    (hO : IsSaddleFrame V O ς) (hsrc : (sourcePrecision V O).PosDef)
    (q : MvPolynomial (Fin d) ℝ) :
    gaussMean (sourcePrecision V O) hsrc (polyComp O q) =
      gaussMean (saddleAbsHessian V) hS q := by
  have hinv : (sourcePrecision V O)⁻¹ =
      (frameMatrix O)ᵀ * (saddleAbsHessian V)⁻¹ * frameMatrix O := by
    rw [sourcePrecision_conjugate V O ς hO]
    simp only [Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv,
      (frameMatrix_orthogonal O).2.2, transpose_transpose, Matrix.mul_assoc]
  have hcov : frameMatrix O * (sourcePrecision V O)⁻¹ * (frameMatrix O)ᵀ =
      (saddleAbsHessian V)⁻¹ := by
    rw [hinv]
    simp only [← Matrix.mul_assoc, (frameMatrix_orthogonal O).2.1, Matrix.one_mul]
    rw [Matrix.mul_assoc, (frameMatrix_orthogonal O).2.1, Matrix.mul_one]
  have h := (polyComp_orthogonal_invariance O q _ hsrc.inv).2.2.2
  rw [hcov] at h
  exact h.symm

end EyringKramer

end
