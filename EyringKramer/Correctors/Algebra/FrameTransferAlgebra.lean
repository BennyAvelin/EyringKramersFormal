/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Algebra.FrameTransferCalculus
public import EyringKramer.Correctors.Algebra.Recursion
public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Correctors.Algebra.Profile

/-!
# Polynomial identities for source-frame transfer

The chain rule gives the transformation of polynomial gradients under an orthogonal
change of frame. Pullback transports the shifted Ornstein–Uhlenbeck operator and the
weight polynomials, and a signed pullback transports the corrector recursion.
-/

public noncomputable section

open Matrix MvPolynomial
open scoped RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-- The gradient of an orthogonal polynomial pullback is the frame transpose applied to the
componentwise pullback of the gradient. -/
theorem pderiv_polyComp_vector
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (q : MvPolynomial (Fin d) ℝ) :
    (fun k => pderiv k (polyComp O q)) =
      ((frameMatrix O).map C)ᵀ *ᵥ (fun i => polyComp O (pderiv i q)) := by
  funext k
  exact (polyComp_orthogonal_invariance O q 1 Matrix.PosDef.one).1 k

/-- The frame matrix remains orthogonal when its entries are embedded as constant polynomials. -/
theorem frameMatrix_map_C_mul_transpose
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    (frameMatrix O).map C * ((frameMatrix O).map C)ᵀ =
      (1 : Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) ℝ)) := by
  rw [← Matrix.transpose_map, ← Matrix.map_mul, (frameMatrix_orthogonal O).2.1]
  exact Matrix.map_one _ (map_zero C) (map_one C)

/-- Applying the frame transpose to both polynomial vectors preserves their dot product. -/
theorem dotProduct_frameMatrix_transpose
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (f g : Fin d → MvPolynomial (Fin d) ℝ) :
    (((frameMatrix O).map C)ᵀ *ᵥ f) ⬝ᵥ (((frameMatrix O).map C)ᵀ *ᵥ g) = f ⬝ᵥ g := by
  have h := frameMatrix_map_C_mul_transpose O
  rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec,
    h, one_mulVec]

/-- The Euclidean contraction of two polynomial gradients commutes with the frame. -/
theorem gradient_polyComp_dot
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (p q : MvPolynomial (Fin d) ℝ) :
    ∑ i, pderiv i (polyComp O p) * pderiv i (polyComp O q) =
      polyComp O (∑ i, pderiv i p * pderiv i q) := by
  change (fun i => pderiv i (polyComp O p)) ⬝ᵥ
    (fun i => pderiv i (polyComp O q)) = _
  rw [pderiv_polyComp_vector, pderiv_polyComp_vector, dotProduct_frameMatrix_transpose]
  simp only [dotProduct, polyComp, map_sum, map_mul]

/-- In a saddle frame of orientation `ς`, the canonical longitudinal coordinate pulls back to
`ς` times the source longitudinal coordinate. -/
theorem axis_polyComp (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ς : ℝ)
    (hO : IsSaddleFrame V O ς) :
    polyComp O (∑ i, C (saddleAxis V i) * X i) =
      C ς * ∑ i, C (sourceAxis V i) * X i := by
  simp only [polyComp, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he := congrFun (transpose_frameMatrix_saddleAxis V O ς hO) j
  simp only [Matrix.mulVec, dotProduct, transpose_apply, Pi.smul_apply, smul_eq_mul] at he
  rw [show (∑ i, saddleAxis V i * frameMatrix O i j) = ς * sourceAxis V j by
    simpa only [mul_comm] using he]

/-- The directional derivative in a saddle frame carries its orientation sign. -/
theorem axis_pderiv_polyComp (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ς : ℝ)
    (hO : IsSaddleFrame V O ς) (q : MvPolynomial (Fin d) ℝ) :
    ∑ i, C (sourceAxis V i) * pderiv i (polyComp O q) =
      C ς * polyComp O (∑ i, C (saddleAxis V i) * pderiv i q) := by
  simp_rw [(polyComp_orthogonal_invariance O q 1 Matrix.PosDef.one).1]
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_mul, ← map_sum]
  simp only [polyComp, map_sum, map_mul, aeval_C, algebraMap_eq, Finset.mul_sum]
  simp only [← map_mul, ← map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have he := congrFun (frameMatrix_sourceAxis V O ς hO) j
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at he
  rw [show (∑ i, sourceAxis V i * frameMatrix O j i) = ς * saddleAxis V j by
    simpa only [mul_comm] using he]
  simp only [map_mul, mul_assoc]

/-- The shifted OU operator commutes with orthogonal conjugation of its precision. -/
theorem ouOperator_polyComp_conjugate (lam : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (q : MvPolynomial (Fin d) ℝ) :
    ouOperator lam ((frameMatrix O)ᵀ * S * frameMatrix O) (polyComp O q) =
      polyComp O (ouOperator lam S q) := by
  have hMM := frameMatrix_map_C_mul_transpose O
  have hdrift :
      ∑ i, ∑ j, C (((frameMatrix O)ᵀ * S * frameMatrix O) i j) * X j *
          pderiv i (polyComp O q) =
        polyComp O (∑ i, ∑ j, C (S i j) * X j * pderiv i q) := by
    simp_rw [← Finset.sum_mul]
    change ((((frameMatrix O)ᵀ * S * frameMatrix O).map C) *ᵥ X) ⬝ᵥ
      (fun i => pderiv i (polyComp O q)) = _
    rw [pderiv_polyComp_vector, dotProduct_mulVec, ← mulVec_transpose,
      transpose_transpose, mulVec_mulVec]
    simp only [Matrix.map_mul, Matrix.transpose_map]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hMM, Matrix.one_mul]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul,
      polyComp, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X, Finset.mul_sum, mul_assoc]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
  rw [ouOperator, (polyComp_orthogonal_invariance O q 1 Matrix.PosDef.one).2.1, hdrift]
  simp only [ouOperator, polyComp, map_sub, map_mul, aeval_C, algebraMap_eq]

/-- Finite exponential coefficient extraction commutes with polynomial substitution. -/
theorem weightPoly_polyComp
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (P : ℕ → MvPolynomial (Fin d) ℝ) (m : ℕ) :
    weightPoly (fun j => polyComp O (P j)) m = polyComp O (weightPoly P m) := by
  let F : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ :=
    aeval (fun i => ∑ j, C (frameMatrix O i j) * X j)
  have ha : PowerSeries.HasSubst
      (-∑ l ∈ Finset.Icc 1 m, PowerSeries.monomial l (P (l + 2))) := by
    apply PowerSeries.HasSubst.of_constantCoeff_zero'
    simp only [map_neg, map_sum]
    rw [Finset.sum_eq_zero]
    · exact neg_zero
    · intro l hl
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_monomial]
      exact ite_eq_right (by have := (Finset.mem_Icc.mp hl).1; omega)
  change PowerSeries.coeff m _ = F (PowerSeries.coeff m _)
  have hc := PowerSeries.coeff_map (f := F.toRingHom) m
    (PowerSeries.subst (-∑ l ∈ Finset.Icc 1 m, PowerSeries.monomial l (P (l + 2)))
      (PowerSeries.exp (MvPolynomial (Fin d) ℝ)))
  change PowerSeries.coeff m _ = F.toRingHom (PowerSeries.coeff m _)
  rw [← hc]
  congr 1
  rw [PowerSeries.map, PowerSeries.map_subst ha]
  rw [PowerSeries.map_exp F.toRingHom]
  simp only [map_neg, map_sum, PowerSeries.monomial, MvPowerSeries.map_monomial]
  rfl

/-- The shifted Ornstein–Uhlenbeck operator commutes with constant polynomial factors. -/
theorem ouOperator_C_mul (lam c : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (q : MvPolynomial (Fin d) ℝ) :
    ouOperator lam S (C c * q) = C c * ouOperator lam S q := by
  simpa only [smul_eq_C_mul, ouLinear_apply] using (ouLinear lam S).map_smul c q

/-- The source recursion is solved by the signed pullback of a canonical sequence. -/
theorem sourceCorrectorSeq_transfer (V : EKPotential d)
    (hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) (ς : ℝ)
    (hO : IsSaddleFrame V O ς)
    (hsrc : 0 < saddleLam V ∧ (sourcePrecision V O).PosDef)
    (p : ℕ → MvPolynomial (Fin d) ℝ) (hp : IsCorrectorSeq (saddleCorrectorData V hS) p) :
    IsCorrectorSeq (sourceCorrectorData V O hsrc) (fun k => C ς * polyComp O (p k)) := by
  intro k hk
  change ouOperator (saddleLam V) (sourcePrecision V O) (C ς * polyComp O (p k)) = _
  have hpk := hp k hk
  dsimp only [saddleCorrectorData] at hpk
  rw [ouOperator_C_mul, sourcePrecision_conjugate V O ς hO,
    ouOperator_polyComp_conjugate, hpk]
  change C ς * polyComp O
    (-(∑ i, C (saddleAxis V i) * pderiv i (jet V.U V.isEKPotential.smooth V.z (k + 2))) -
      ∑ j ∈ Finset.Ico 1 k,
        (∑ i, pderiv i (jet V.U V.isEKPotential.smooth V.z (j + 2)) *
          pderiv i (p (k - j)) - C (saddleLam V) * (∑ i, C (saddleAxis V i) * X i) *
          (∑ i, C (saddleAxis V i) *
            pderiv i (jet V.U V.isEKPotential.smooth V.z (j + 2))) * p (k - j))) =
    -(∑ i, C (sourceAxis V i) * pderiv i
      (jet (sourcePotential V O) (contDiff_sourcePotential V O) 0 (k + 2))) -
      ∑ j ∈ Finset.Ico 1 k,
        (∑ i, pderiv i
            (jet (sourcePotential V O) (contDiff_sourcePotential V O) 0 (j + 2)) *
          pderiv i (C ς * polyComp O (p (k - j))) -
          C (saddleLam V) * (∑ i, C (sourceAxis V i) * X i) *
          (∑ i, C (sourceAxis V i) * pderiv i
            (jet (sourcePotential V O) (contDiff_sourcePotential V O) 0 (j + 2))) *
          (C ς * polyComp O (p (k - j))))
  simp_rw [jet_sourcePotential, axis_pderiv_polyComp V O ς hO]
  have hgrad (a b : MvPolynomial (Fin d) ℝ) :
      (∑ i, pderiv i (polyComp O a) * pderiv i (C ς * polyComp O b)) =
        C ς * polyComp O (∑ i, pderiv i a * pderiv i b) := by
    simp only [pderiv_C_mul, ← mul_left_comm (C ς), ← Finset.mul_sum]
    rw [gradient_polyComp_dot]
  simp_rw [hgrad]
  let F : MvPolynomial (Fin d) ℝ →ₐ[ℝ] MvPolynomial (Fin d) ℝ :=
    aeval (fun i => ∑ j, C (frameMatrix O i j) * X j)
  have hmul (a b : MvPolynomial (Fin d) ℝ) :
      polyComp O (a * b) = polyComp O a * polyComp O b := F.map_mul a b
  have hsub (a b : MvPolynomial (Fin d) ℝ) :
      polyComp O (a - b) = polyComp O a - polyComp O b := F.map_sub a b
  have hneg (a : MvPolynomial (Fin d) ℝ) : polyComp O (-a) = -polyComp O a := F.map_neg a
  have hsum (s : Finset ℕ) (f : ℕ → MvPolynomial (Fin d) ℝ) :
      polyComp O (∑ j ∈ s, f j) = ∑ j ∈ s, polyComp O (f j) := map_sum F f s
  have hC (a : ℝ) : polyComp O (C a) = C a := by simp only [polyComp, aeval_C, algebraMap_eq]
  rw [hsub, hneg, hsum, mul_sub, mul_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [hsub, hmul, hC, axis_polyComp V O ς hO]
  ring

end EyringKramer

end
