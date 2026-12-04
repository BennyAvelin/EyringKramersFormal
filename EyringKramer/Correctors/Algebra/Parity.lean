/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Algebra.CorrectorSeq
import EyringKramer.Correctors.Algebra.FrameTransferAlgebra
import TauCeti.Algebra.Ring.Parity
import TauCeti.RingTheory.MvPolynomial.LinearSubst

/-!
# Parity of the saddle corrector sequence

Reflection commutes with the shifted Ornstein–Uhlenbeck operator, and homogeneity
of the jets gives the sign of each reflected source term. The signed reflection
therefore solves the same recursion and agrees with the original sequence at positive
indices.
-/

public noncomputable section

open MvPolynomial

namespace EyringKramer

variable {d : ℕ}

private abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℝ

private abbrev reflectPoly (d : ℕ) : Poly d →ₐ[ℝ] Poly d :=
  linearSubst (-(1 : Matrix (Fin d) (Fin d) ℝ))

private theorem reflectPoly_C (c : ℝ) : reflectPoly d (C c) = C c :=
  (reflectPoly d).commutes c

private theorem reflectPoly_X (i : Fin d) : reflectPoly d (X i) = -X i := by
  simp [reflectPoly, Matrix.one_apply, apply_ite, ite_mul]

private theorem pderiv_reflectPoly (i : Fin d) (q : Poly d) :
    pderiv i (reflectPoly d q) = -reflectPoly d (pderiv i q) := by
  change pderiv i (linearSubst (-(1 : Matrix (Fin d) (Fin d) ℝ)) q) = _
  rw [pderiv_linearSubst]
  simp [reflectPoly, Matrix.one_apply, apply_ite, ite_mul]

private theorem ouOperator_reflectPoly (lam : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (q : Poly d) :
    ouOperator lam S (reflectPoly d q) = reflectPoly d (ouOperator lam S q) := by
  simp only [ouOperator, pderiv_reflectPoly, map_neg, neg_neg, mul_neg, neg_mul,
    map_sub, map_mul, map_sum, reflectPoly_C, reflectPoly_X]

private theorem reflectPoly_pderiv_saddleJet (V : EKPotential d)
    (hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef)
    (j : ℕ) (i : Fin d) :
    reflectPoly d (pderiv i ((saddleCorrectorData V hS).P (j + 2))) =
      C ((-1 : ℝ) ^ (j + 1)) * pderiv i ((saddleCorrectorData V hS).P (j + 2)) := by
  have hjet : ((saddleCorrectorData V hS).P (j + 2)).IsHomogeneous (j + 2) := by
    change (jet V.U V.isEKPotential.smooth V.z (j + 2)).IsHomogeneous (j + 2)
    unfold jet
    apply IsHomogeneous.sum
    intro f _
    apply IsHomogeneous.C_mul
    simpa using
      (IsHomogeneous.prod Finset.univ (fun k => X (R := ℝ) (f k)) (fun _ => 1)
        (fun k _ => isHomogeneous_X ℝ (f k)))
  have hderiv :
      (pderiv i ((saddleCorrectorData V hS).P (j + 2))).IsHomogeneous (j + 1) :=
    hjet.pderiv
  simpa only [reflectPoly, linearSubst_one, AlgHom.id_apply, smul_eq_C_mul] using
    hderiv.linearSubst_neg 1

private theorem corrector_sign_mul (j k : ℕ) (hj : j ≤ k) :
    (-1 : ℝ) ^ (k + 1) * (-1) ^ (j + 1) = -((-1) ^ (k - j + 1)) := by
  rw [← pow_add, show k + 1 + (j + 1) = (k - j + 1 + 1) + 2 * j by omega,
    TauCeti.neg_one_pow_add_two_mul, pow_succ, mul_neg_one]

/-- Every solution of the saddle corrector recursion has parity `(-1)^(k+1)` at order `k ≥ 1`. -/
theorem saddleCorrectorSeq_parity {d : ℕ} (V : EKPotential d) :
    ∃ hS : 0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef,
      ∀ (p : ℕ → MvPolynomial (Fin d) ℝ) (_hp : IsCorrectorSeq (saddleCorrectorData V hS) p)
        (k : ℕ) (_hk : 1 ≤ k) (ξ : Fin d → ℝ),
        eval (-ξ) (p k) = (-1) ^ (k + 1) * eval ξ (p k) := by
  classical
  obtain ⟨hS, p₀, _, hunique⟩ := existsUnique_correctorSeq V
  refine ⟨hS, ?_⟩
  intro p hp k hk ξ
  let D := saddleCorrectorData V hS
  have hpD : IsCorrectorSeq D p := hp
  let s (n : ℕ) := C ((-1 : ℝ) ^ (n + 1)) (σ := Fin d)
  let q (n : ℕ) := s n * reflectPoly d (p n)
  have hs_sq (n : ℕ) : s n * s n = 1 := by
    simp only [s, ← map_mul, TauCeti.neg_one_pow_mul_neg_one_pow, map_one]
  have hjet (j : ℕ) (i : Fin d) :
      reflectPoly d (pderiv i (D.P (j + 2))) = s j * pderiv i (D.P (j + 2)) :=
    reflectPoly_pderiv_saddleJet V hS j i
  have haxis (j : ℕ) :
      reflectPoly d (∑ i, C (D.e i) * pderiv i (D.P (j + 2))) =
        s j * ∑ i, C (D.e i) * pderiv i (D.P (j + 2)) := by
    simp only [map_sum, map_mul, reflectPoly_C, hjet, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  have hcoordinate :
      reflectPoly d (∑ i, C (D.e i) * X i) = -(∑ i, C (D.e i) * X i) := by
    simp only [map_sum, map_mul, reflectPoly_C, reflectPoly_X, mul_neg, Finset.sum_neg_distrib]
  have hq_deriv (i : Fin d) (m : ℕ) :
      pderiv i (q m) = -s m * reflectPoly d (pderiv i (p m)) := by
    change pderiv i (C ((-1 : ℝ) ^ (m + 1)) * reflectPoly d (p m)) = _
    rw [pderiv_C_mul, pderiv_reflectPoly, mul_neg, neg_mul]
  -- Reflect the recurrence and compare the sign of the forcing and of each summand.
  have hq : IsCorrectorSeq D q := by
    intro n hn
    change ouOperator D.lam D.S (C ((-1 : ℝ) ^ (n + 1)) * reflectPoly d (p n)) = _
    rw [ouOperator_C_mul, ouOperator_reflectPoly, hpD n hn]
    change s n * reflectPoly d _ = _
    simp only [map_sub, map_neg, haxis]
    rw [mul_sub, mul_neg, ← mul_assoc (s n) (s n), hs_sq, one_mul]
    congr 1
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hs : s n * s j = -s (n - j) := by
      simp only [s, ← map_mul, corrector_sign_mul j n (Finset.mem_Ico.mp hj).2.le, map_neg]
    simp only [map_sub, map_mul, reflectPoly_C, haxis, hcoordinate]
    rw [mul_sub]
    congr 1
    · simp only [map_sum, map_mul, hjet, Finset.mul_sum, hq_deriv]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc
        s n * (s j * pderiv i (D.P (j + 2)) * reflectPoly d (pderiv i (p (n - j)))) =
            (s n * s j) * (pderiv i (D.P (j + 2)) * reflectPoly d (pderiv i (p (n - j)))) :=
          by ring
        _ = _ := by rw [hs, mul_left_comm]
    · dsimp only [q]
      calc
        _ = -(s n * s j) * (C D.lam * (∑ i, C (D.e i) * X i) *
            (∑ i, C (D.e i) * pderiv i (D.P (j + 2))) * reflectPoly d (p (n - j))) := by ring
        _ = _ := by rw [hs, neg_neg]; ring
  have hqp : q k = p k := (hunique q hq k hk).trans (hunique p hp k hk).symm
  have heval := congrArg (eval ξ) hqp
  change eval ξ (s k * reflectPoly d (p k)) = eval ξ (p k) at heval
  simp only [s, map_mul, eval_C, reflectPoly, eval_linearSubst, Matrix.neg_mulVec,
    Matrix.one_mulVec] at heval
  rw [← heval, TauCeti.neg_one_pow_mul_neg_one_pow_mul]

end EyringKramer
