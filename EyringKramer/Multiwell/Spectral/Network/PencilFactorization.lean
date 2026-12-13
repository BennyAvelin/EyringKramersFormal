/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilPolynomial
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.LinearAlgebra.Matrix.Diagonal

/-! # Determinant factorization from a generalized eigenbasis -/

public section

open Matrix

namespace EyringKramer.Multiwell.Spectral

/-- A generalized eigenbasis determines the pencil polynomial, including multiplicities. -/
theorem pencil_factorization_of_basis {I : Type*} [Fintype I] [DecidableEq I]
    (C : Matrix I I ℝ) (m : I → ℝ) (hm : ∀ i, 0 < m i)
    (ν : Fin (Fintype.card I) → ℝ)
    (x : Module.Basis (Fin (Fintype.card I)) ℝ (I → ℝ))
    (hx : ∀ j, C *ᵥ x j = ν j • (fun i => m i * x j i)) :
    pencilPolynomial C m =
        Polynomial.C (∏ i, m i) * ∏ j, (Polynomial.C (ν j) - Polynomial.X) ∧
      (∀ t : ℝ, (C - t • Matrix.diagonal m).det =
        (∏ i, m i) * ∏ j, (ν j - t)) ∧
      (pencilPolynomial C m).roots.card = Fintype.card I := by
  classical
  let e : (I → ℝ) ≃ₗ[ℝ] (I → ℝ) :=
    LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℝ ℝ (m i) (hm i).ne'
  let y := x.map e
  let M := (diagonal m).toLin'
  have hM : LinearMap.toMatrix x y M = 1 := by
    rw [← diagonal_one]
    apply (x.toMatrix_eq_diagonal_iff y M (fun _ => 1)).2
    intro j
    ext i
    change (diagonal m *ᵥ x j) i = 1 * (m i * x j i)
    rw [mulVec_diagonal, one_mul]
  have hdiag : LinearMap.toMatrix x y C.toLin' = diagonal ν :=
    (x.toMatrix_eq_diagonal_iff y C.toLin' ν).2 fun j => by
      change C *ᵥ x j = ν j • (fun i => m i * x j i)
      exact hx j
  let P := LinearMap.toMatrix y x (LinearMap.id : (I → ℝ) →ₗ[ℝ] (I → ℝ))
  have hchange (f : (I → ℝ) →ₗ[ℝ] (I → ℝ)) :
      LinearMap.toMatrix x x f = P * LinearMap.toMatrix x y f := by
    simpa only [LinearMap.id_comp] using LinearMap.toMatrix_comp x y x LinearMap.id f
  have hP : P.det = ∏ i, m i := by
    calc
      P.det = (LinearMap.toMatrix x x M).det := by rw [hchange, hM, Matrix.mul_one]
      _ = ∏ i, m i := by
        rw [LinearMap.det_toMatrix, LinearMap.det_toLin', det_diagonal]
  have hdet (t : ℝ) : (C - t • diagonal m).det =
      (∏ i, m i) * ∏ j, (ν j - t) := by
    have hlin : (C - t • diagonal m).toLin' = C.toLin' - t • M := by
      rw [map_sub, map_smul]
    rw [← LinearMap.det_toLin', hlin, ← LinearMap.det_toMatrix x, hchange,
      map_sub, map_smul, hdiag, hM, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub,
      det_mul, hP, det_diagonal]
  have heval (t : ℝ) : (pencilPolynomial C m).eval t = (C - t • diagonal m).det := by
    simp only [pencilPolynomial, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, diagonal_apply, Polynomial.coe_evalRingHom,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    congr 2
    split_ifs <;> simp only [Polynomial.eval_C, Polynomial.eval_zero]
  have hpoly : pencilPolynomial C m =
      Polynomial.C (∏ i, m i) * ∏ j, (Polynomial.C (ν j) - Polynomial.X) := by
    apply Polynomial.funext
    intro t
    rw [heval, hdet]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X]
  refine ⟨hpoly, hdet, ?_⟩
  have hneg (j : Fin (Fintype.card I)) :
      Polynomial.C (ν j) - Polynomial.X = -(Polynomial.X - Polynomial.C (ν j)) := by
    exact (neg_sub _ _).symm
  rw [hpoly, Polynomial.roots_C_mul _
    (Finset.prod_ne_zero_iff.mpr fun i _ => (hm i).ne'), Polynomial.roots_prod]
  · simp only [hneg, Polynomial.roots_neg, Polynomial.roots_X_sub_C,
      Multiset.bind_singleton, Multiset.card_map, Finset.card_val, Finset.card_univ,
      Fintype.card_fin]
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => by
      rw [hneg, neg_ne_zero]
      exact Polynomial.X_sub_C_ne_zero _

end EyringKramer.Multiwell.Spectral
