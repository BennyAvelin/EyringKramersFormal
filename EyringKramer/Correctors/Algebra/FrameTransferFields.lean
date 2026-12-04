/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Algebra.FrameTransferAlgebra

/-!
# Corrector fields under orthogonal source charts

The corrector fields and positive-index profiles carry the orientation sign of the
saddle frame. The leading profile is complemented when the orientation is reversed.
The signs cancel in dot products of corrector fields.
-/

public noncomputable section

open Matrix MvPolynomial
open scoped RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-- For any polynomial sequence, the field of its signed pullback in a saddle frame is the
componentwise pullback of the canonical field multiplied by the frame transpose and the
orientation sign. -/
theorem correctorField_source_pullback (V : EKPotential d)
    (hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ς : ℝ)
    (hO : IsSaddleFrame V O ς)
    (hsrc : 0 < saddleLam V ∧ (sourcePrecision V O).PosDef)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (k : ℕ) :
    correctorField (sourceCorrectorData V O hsrc) (fun k => C ς * polyComp O (p k)) k =
      (C ς : MvPolynomial (Fin d) ℝ) • (((frameMatrix O).map C)ᵀ *ᵥ
        (fun i => polyComp O (correctorField (saddleCorrectorData V hS) p k i))) := by
  have hsign : C ς * C ς = (1 : MvPolynomial (Fin d) ℝ) := by
    rw [← map_mul, hO.sign_mul_self, map_one]
  funext j
  have he := congrArg (C : ℝ →+* MvPolynomial (Fin d) ℝ)
    (congrFun (transpose_frameMatrix_saddleAxis V O ς hO) j)
  simp only [Matrix.mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul,
    map_sum, map_mul] at he
  by_cases hk : k = 0
  · simp only [correctorField, hk, ite_true, sourceCorrectorData, saddleCorrectorData,
      polyComp, aeval_C, algebraMap_eq, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, transpose_apply, Matrix.map_apply]
    rw [he, ← mul_assoc, hsign, one_mul]
  · simp only [correctorField, hk, ite_false, sourceCorrectorData, saddleCorrectorData]
    rw [pderiv_C_mul, (polyComp_orthogonal_invariance O (p k) 1 Matrix.PosDef.one).1 j]
    change C ς * (∑ i, C (frameMatrix O i j) * polyComp O (pderiv i (p k))) -
      C (saddleLam V) * (∑ i, C (sourceAxis V i) * X i) *
        (C ς * polyComp O (p k)) * C (sourceAxis V j) =
      C ς * ∑ i, C (frameMatrix O i j) *
        polyComp O (pderiv i (p k) - C (saddleLam V) *
          (∑ i, C (saddleAxis V i) * X i) * p k * C (saddleAxis V i))
    simp only [polyComp, map_sub, map_mul, aeval_C, algebraMap_eq]
    rw [show (aeval fun i => ∑ j, C (frameMatrix O i j) * X j)
        (∑ i, C (saddleAxis V i) * X i) =
          C ς * ∑ i, C (sourceAxis V i) * X i from axis_polyComp V O ς hO]
    simp only [mul_sub, Finset.sum_sub_distrib]
    have ht (a : MvPolynomial (Fin d) ℝ) :
        (∑ i, C (frameMatrix O i j) * (a * C (saddleAxis V i))) =
          a * (C ς * C (sourceAxis V j)) := by
      rw [← he]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [ht]
    congr 1
    calc
      _ = (C ς * C ς) * (C (saddleLam V) *
          (∑ i, C (sourceAxis V i) * X i) *
            (C ς * (aeval fun i => ∑ j, C (frameMatrix O i j) * X j) (p k)) *
              C (sourceAxis V j)) := by rw [hsign, one_mul]
      _ = _ := by ring

/-- Applying the saddle frame matrix to the field of a signed pullback gives the
componentwise pullback of the canonical field times the orientation sign. -/
theorem correctorField_source_pushforward (V : EKPotential d)
    (hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ς : ℝ)
    (hO : IsSaddleFrame V O ς)
    (hsrc : 0 < saddleLam V ∧ (sourcePrecision V O).PosDef)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (k : ℕ) (i : Fin d) :
    ∑ j, C (frameMatrix O i j) *
        correctorField (sourceCorrectorData V O hsrc) (fun k => C ς * polyComp O (p k)) k j =
      C ς * polyComp O (correctorField (saddleCorrectorData V hS) p k i) := by
  have hMM := frameMatrix_map_C_mul_transpose O
  change ((frameMatrix O).map C *ᵥ correctorField (sourceCorrectorData V O hsrc)
    (fun k => C ς * polyComp O (p k)) k) i = _
  rw [correctorField_source_pullback V hS O ς hO hsrc,
    mulVec_smul, mulVec_mulVec, hMM, one_mulVec]
  rfl

/-- The dot product of two fields of a signed pullback in a saddle frame equals the pullback
of the canonical dot product. The orientation signs cancel. -/
theorem correctorField_source_dot (V : EKPotential d)
    (hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ς : ℝ)
    (hO : IsSaddleFrame V O ς)
    (hsrc : 0 < saddleLam V ∧ (sourcePrecision V O).PosDef)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (k l : ℕ) :
    ∑ i, correctorField (sourceCorrectorData V O hsrc)
          (fun k => C ς * polyComp O (p k)) k i *
        correctorField (sourceCorrectorData V O hsrc)
          (fun k => C ς * polyComp O (p k)) l i =
      polyComp O (∑ i, correctorField (saddleCorrectorData V hS) p k i *
        correctorField (saddleCorrectorData V hS) p l i) := by
  change correctorField (sourceCorrectorData V O hsrc)
    (fun k => C ς * polyComp O (p k)) k ⬝ᵥ correctorField (sourceCorrectorData V O hsrc)
    (fun k => C ς * polyComp O (p k)) l = _
  rw [correctorField_source_pullback V hS O ς hO hsrc,
    correctorField_source_pullback V hS O ς hO hsrc, smul_dotProduct, dotProduct_smul,
    dotProduct_frameMatrix_transpose]
  have hsign : C ς * C ς = (1 : MvPolynomial (Fin d) ℝ) := by
    rw [← map_mul, hO.sign_mul_self, map_one]
  simp only [smul_eq_mul, ← mul_assoc, hsign, one_mul]
  simp only [dotProduct, polyComp, map_sum, map_mul]

/-- In a saddle frame, the profiles of the signed pullback are the canonical profiles composed
with `O` and multiplied by `ς`, with the offset `(1 - ς) / 2` at index zero. -/
theorem correctorProfile_source_pullback (V : EKPotential d)
    (hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ς : ℝ)
    (hO : IsSaddleFrame V O ς)
    (hsrc : 0 < saddleLam V ∧ (sourcePrecision V O).PosDef)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (k : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    correctorProfile (sourceCorrectorData V O hsrc) (fun k => C ς * polyComp O (p k)) k ξ =
      (if k = 0 then (1 - ς) / 2 else 0) +
        ς * correctorProfile (saddleCorrectorData V hS) p k (O ξ) := by
  have hlam := hS.1
  have hinner : ⟪sourceAxis V, ξ⟫ = ς * ⟪saddleAxis V, O ξ⟫ := by
    have h := O.inner_map_map (sourceAxis V) ξ
    rw [show O (sourceAxis V) = ς • saddleAxis V from hO.2, inner_smul_left] at h
    exact h.symm
  by_cases hk : k = 0
  · simp only [correctorProfile, hk, ite_true, sourceCorrectorData, saddleCorrectorData]
    rw [hinner]
    rcases hO.1 with hς | hς
    · simp only [hς, one_mul, sub_self, zero_div, zero_add]
    · simp only [hς, neg_one_mul]
      suffices leadingProfile (saddleLam V) (-⟪saddleAxis V, O ξ⟫) +
          leadingProfile (saddleLam V) ⟪saddleAxis V, O ξ⟫ = 1 by linarith only [this]
      simpa only [leadingProfile] using leadingProfile_reflect hlam ⟪saddleAxis V, O ξ⟫
  · simp only [correctorProfile, hk, ite_false, sourceCorrectorData, saddleCorrectorData,
      eval_mul, eval_C, eval_polyComp, hinner, zero_add]
    rcases hO.1 with hς | hς
    · simp only [hς, one_mul]
    · simp only [hς, neg_one_mul, leadingProfileDeriv, neg_sq]
      ring

end EyringKramer

end
