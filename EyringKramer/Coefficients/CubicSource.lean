/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Coefficients.DerivativeForm
import EyringKramer.Lib.Calculus.SmoothTaylor
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# Directional derivatives of the cubic Taylor jet

The source of the first corrector is half the third derivative evaluated on the
distinguished direction and two copies of the displacement.
-/

public noncomputable section

open MvPolynomial Matrix
open scoped RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

/-- Differentiate the cubic Taylor polynomial in an arbitrary direction. -/
theorem eval_directional_jet_three (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (x ξ e : EuclideanSpace ℝ (Fin d)) :
    eval (WithLp.ofLp ξ) (∑ i, C (e i) * pderiv i (jet U hU x 3)) =
      (1 / 2) * iteratedFDeriv ℝ 3 U x ![e, ξ, ξ] := by
  classical
  let A := iteratedFDeriv ℝ 3 U x
  let w : Fin 3 → EuclideanSpace ℝ (Fin d) := Function.update (fun _ => ξ) 0 e
  have hw : w = ![e, ξ, ξ] := by
    funext k
    fin_cases k <;> simp [w]
  have hslot (j : Fin 3) : A (Function.update (fun _ => ξ) j e) = A w := by
    have hperm : w ∘ Equiv.swap j 0 = Function.update (fun _ => ξ) j e := by
      funext k
      by_cases hk : k = j
      · subst k
        simp only [Function.comp_apply, Equiv.swap_apply_left, Function.update_self, w]
      · have hk' : Equiv.swap j 0 k ≠ 0 := by
          intro h
          apply hk
          exact (Equiv.swap j 0).injective (h.trans (Equiv.swap_apply_left j 0).symm)
        simp only [Function.comp_apply, w, Function.update_of_ne hk, Function.update_of_ne hk']
    rw [← hperm]
    exact hU.contDiffAt.iteratedFDeriv_comp_perm_of_minSmoothness (by simp) w _
  have hdiag : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => A (fun _ => y))
      (∑ j, A.toContinuousLinearMap (fun _ => ξ) j) ξ := by
    simpa only [ContinuousLinearMap.comp_id, id_eq] using
      (HasFDerivAt.multilinear_comp (f := A) fun _ => hasFDerivAt_id ξ)
  have heval : (fun y : EuclideanSpace ℝ (Fin d) => eval (WithLp.ofLp y) (jet U hU x 3)) =
      fun y => (6 : ℝ)⁻¹ * A (fun _ => y) := by
    funext y
    rw [eval_jet]
    norm_num [A, Nat.factorial, div_eq_inv_mul]
  have hder : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) =>
      eval (WithLp.ofLp y) (jet U hU x 3)) ξ e = (1 / 2) * A ![e, ξ, ξ] := by
    rw [heval, (hdiag.const_mul (6 : ℝ)⁻¹).fderiv]
    simp only [smul_apply, smul_eq_mul, sum_apply,
      ContinuousMultilinearMap.toContinuousLinearMap_apply, hslot, hw, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [← hder, MvPolynomial.fderiv_eval_euclidean_apply]
  simp only [map_sum, map_mul, eval_C, mul_comm]

/-- A symmetric quadratic form splits into diagonal and strictly upper triangular parts. -/
theorem sum_symmetric_quadratic (M : Fin d → Fin d → ℝ)
    (hM : ∀ i j, M j i = M i j) (ζ : Fin d → ℝ) :
    (∑ i, ∑ j, M i j * ζ i * ζ j) =
      (∑ i, M i i * ζ i ^ 2) +
        ∑ i, ∑ j, if i < j then 2 * M i j * ζ i * ζ j else 0 := by
  classical
  have hsplit (i j : Fin d) : M i j * ζ i * ζ j =
      (if i = j then M i i * ζ i ^ 2 else 0) +
        (if i < j then M i j * ζ i * ζ j else 0) +
        (if j < i then M i j * ζ i * ζ j else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hij
    · simp [hij, ne_of_lt hij, not_lt_of_ge hij.le]
    · simp [pow_two, mul_assoc]
    · simp [ne_of_gt hij, not_lt_of_ge hij.le, hij]
  have hlower : (∑ i, ∑ j, if j < i then M i j * ζ i * ζ j else 0) =
      ∑ i, ∑ j, if i < j then M i j * ζ i * ζ j else 0 := by
    rw [Finset.sum_comm]
    simp only [hM, mul_comm, mul_left_comm]
  calc
    _ = (∑ i, M i i * ζ i ^ 2) +
        (∑ i, ∑ j, if i < j then M i j * ζ i * ζ j else 0) +
        (∑ i, ∑ j, if j < i then M i j * ζ i * ζ j else 0) := by
      calc
        _ = ∑ i, ∑ j,
            ((if i = j then M i i * ζ i ^ 2 else 0) +
              (if i < j then M i j * ζ i * ζ j else 0) +
              (if j < i then M i j * ζ i * ζ j else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_congr rfl fun j _ => hsplit i j
        _ = _ := by simp only [Finset.sum_add_distrib]; simp
    _ = _ := by
      rw [hlower]
      have hdouble (i j : Fin d) :
          (if i < j then 2 * M i j * ζ i * ζ j else 0) =
            (if i < j then M i j * ζ i * ζ j else 0) +
              (if i < j then M i j * ζ i * ζ j else 0) := by
        split_ifs <;> ring
      simp only [hdouble, Finset.sum_add_distrib]
      ring

/-- Expansion of a bilinear slice of a third derivative in an orthonormal basis. -/
theorem third_derivative_basis_expansion (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x ξ e : EuclideanSpace ℝ (Fin d))
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    iteratedFDeriv ℝ 3 U x ![e, ξ, ξ] =
      ∑ i, ∑ j, ⟪v i, ξ⟫ * ⟪v j, ξ⟫ *
        iteratedFDeriv ℝ 3 U x ![e, v i, v j] := by
  classical
  let B := (iteratedFDeriv ℝ 3 U x).curryLeft e
  have hexpand : B (fun _ => ξ) =
      ∑ f : Fin 2 → Fin d, (∏ k, ⟪v (f k), ξ⟫) * B (fun k => v (f k)) := by
    calc
      _ = B (fun _ => ∑ i, ⟪v i, ξ⟫ • v i) := by rw [v.sum_repr']
      _ = ∑ f : Fin 2 → Fin d, B (fun k => ⟪v (f k), ξ⟫ • v (f k)) :=
        B.map_sum (fun (_ : Fin 2) i => ⟪v i, ξ⟫ • v i)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro f _
        simpa only [smul_eq_mul] using B.map_smul_univ (fun k => ⟪v (f k), ξ⟫)
          (fun k => v (f k))
  simp only [sum_coordinate_lists_succ, Fintype.sum_unique,
    show (default : Fin 0 → Fin d) = ![] from Subsingleton.elim _ _,
    Fin.cons_vecEmpty, Fin.cons_vecCons, Fin.prod_univ_two] at hexpand
  have htuple (i j : Fin d) : (fun k : Fin 2 => v (![i, j] k)) = ![v i, v j] := by
    funext k
    fin_cases k <;> rfl
  have hconst : (fun _ : Fin 2 => ξ) = ![ξ, ξ] := by
    funext k
    fin_cases k <;> rfl
  have hB (a b : EuclideanSpace ℝ (Fin d)) :
      B ![a, b] = iteratedFDeriv ℝ 3 U x ![e, a, b] := rfl
  simpa only [htuple, hconst, hB, Matrix.cons_val_zero, Matrix.cons_val_one] using hexpand

/-- The directional cubic source decomposes into centered square and mixed basis modes. -/
theorem directional_jet_three_decomposition (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (hU : ContDiff ℝ (⊤ : ℕ∞) U) (x e : EuclideanSpace ℝ (Fin d))
    (v : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ) :
    let M : Fin d → Fin d → ℝ := fun i j =>
      (1 / 2) * iteratedFDeriv ℝ 3 U x ![e, v i, v j]
    (∑ i, C (e i) * pderiv i (jet U hU x 3)) =
      C (∑ i, M i i / ν i) +
        ∑ i, C (M i i) * ((∑ k, C (v i k) * X k) ^ 2 - C (ν i)⁻¹) +
        ∑ i, ∑ j, if i < j then
          C (2 * M i j) * (∑ k, C (v i k) * X k) * (∑ k, C (v j k) * X k) else 0 := by
  classical
  dsimp only
  let M := fun i j => (1 / 2 : ℝ) * iteratedFDeriv ℝ 3 U x ![e, v i, v j]
  have hM (i j : Fin d) : M j i = M i j := by
    have h := (hU.contDiffAt (x := x)).iteratedFDeriv_comp_perm_of_minSmoothness (by simp)
      ![e, v i, v j] (Equiv.swap 1 2)
    have heq : (![e, v i, v j] ∘ Equiv.swap 1 2) = ![e, v j, v i] := by
      funext k
      fin_cases k <;> simp [Equiv.swap_apply_def]
    rw [heq] at h
    exact congrArg ((1 / 2 : ℝ) * ·) h
  apply MvPolynomial.funext
  intro y
  let ξ := WithLp.toLp 2 y
  change eval (WithLp.ofLp ξ) _ = eval (WithLp.ofLp ξ) _
  rw [eval_directional_jet_three, third_derivative_basis_expansion U x ξ e v]
  have hcoord (i : Fin d) :
      eval (WithLp.ofLp ξ) (∑ k, C (v i k) * X k) = ⟪v i, ξ⟫ := by
    simp [PiLp.inner_apply, mul_comm]
  simp only [map_add, map_sum, map_mul, map_sub, map_pow, eval_C, apply_ite, map_zero,
    hcoord]
  have hexpand : (1 / 2 : ℝ) *
      (∑ i, ∑ j, ⟪v i, ξ⟫ * ⟪v j, ξ⟫ * iteratedFDeriv ℝ 3 U x ![e, v i, v j]) =
        ∑ i, ∑ j, M i j * ⟪v i, ξ⟫ * ⟪v j, ξ⟫ := by
    simp only [Finset.mul_sum]
    repeat' (apply Finset.sum_congr rfl; intro _ _)
    dsimp only [M]
    ring
  rw [hexpand, sum_symmetric_quadratic M hM]
  change _ = (∑ i, M i i / ν i) +
    (∑ i, M i i * (⟪v i, ξ⟫ ^ 2 - (ν i)⁻¹)) +
    ∑ i, ∑ j, if i < j then 2 * M i j * ⟪v i, ξ⟫ * ⟪v j, ξ⟫ else 0
  simp only [mul_sub, Finset.sum_sub_distrib, div_eq_mul_inv]
  ring

end EyringKramer

end
