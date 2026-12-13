/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Perturbation.OrderedEigenvalue
public import EyringKramer.Multiwell.Spectral.Network.PencilSpectrum
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-! # The symmetric and generalized ordered eigenvalue readers -/

public noncomputable section

open Matrix

namespace EyringKramer.Multiwell.Spectral.Perturbation

/-- Diagonal whitening identifies the increasing symmetric spectrum with the pencil roots. -/
theorem orderedEigenvalue_eq_pencilEigenvalue {I : Type*} [Fintype I] [DecidableEq I]
    (C : Matrix I I ℝ) (m : I → ℝ) (hC : C.IsSymm) (hm : ∀ i, 0 < m i)
    (hroots : (pencilPolynomial C m).roots.card = Fintype.card I) :
    let W := Matrix.diagonal (fun i => (Real.sqrt (m i))⁻¹);
    ∃ hW : (W * C * W).IsSymm, ∀ k : Fin (Fintype.card I),
      Perturbation.orderedEigenvalue (W * C * W) hW k =
        pencilEigenvalue C m hC hm hroots k := by
  classical
  intro W
  have hW : (W * C * W).IsSymm := by
    simpa only [W, Matrix.diagonal_transpose] using hC.mul_mul_transpose W
  refine ⟨hW, ?_⟩
  let A := W * C * W
  have hM : W * diagonal m * W = 1 := by
    dsimp only [W]
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    ext i
    change (Real.sqrt (m i))⁻¹ * m i * (Real.sqrt (m i))⁻¹ = 1
    conv_lhs =>
      arg 1
      arg 2
      rw [← Real.sq_sqrt (hm i).le]
    field_simp [(Real.sqrt_pos.mpr (hm i)).ne']
  have hd : W.det ≠ 0 := by
    dsimp only [W]
    rw [det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (Real.sqrt_pos.mpr (hm i)).ne'
  let a := W.det ^ 2 * (-1 : ℝ) ^ Fintype.card I
  have ha : a ≠ 0 := mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ (by norm_num))
  have hpoly : A.charpoly = Polynomial.C a * pencilPolynomial C m := by
    apply Polynomial.funext
    intro t
    rw [Matrix.eval_charpoly, Polynomial.eval_mul, Polynomial.eval_C]
    have he : (pencilPolynomial C m).eval t = (C - t • diagonal m).det := by
      obtain ⟨_, _, _, _, _, hfactor, hdet, _⟩ :=
        pencil_determinant_factorization C m hC hm
      rw [hfactor, hdet]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod,
        Polynomial.eval_sub, Polynomial.eval_X]
    rw [he]
    have ht : Matrix.scalar I t - A = -(W * (C - t • diagonal m) * W) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hM, neg_sub,
        Matrix.smul_one_eq_diagonal]
      rfl
    rw [ht, Matrix.det_neg, Matrix.det_mul, Matrix.det_mul]
    dsimp only [a]
    ring
  have hroots' : (pencilPolynomial C m).roots = A.charpoly.roots := by
    rw [hpoly, Polynomial.roots_C_mul _ ha]
  let ν : Fin (Fintype.card I) → ℝ := orderedEigenvalue A hW
  have hν : Monotone ν := fun j k hjk =>
    (Matrix.isHermitian_iff_isSymm.mpr hW).eigenvalues₀_antitone (Fin.rev_le_rev.mpr hjk)
  have hr : A.charpoly.roots = Finset.univ.val.map ν := by
    rw [(Matrix.isHermitian_iff_isSymm.mpr hW).roots_charpoly_eq_eigenvalues₀]
    let f := (Matrix.isHermitian_iff_isSymm.mpr hW).eigenvalues₀
    simpa only [ν, orderedEigenvalue, f, Function.comp_def, RCLike.ofReal_real_eq_id, id_eq,
      Multiset.map_map, Fin.revPerm_apply] using
      congrArg (Multiset.map f) (Multiset.map_univ_val_equiv Fin.revPerm).symm
  have hsort : (pencilPolynomial C m).roots.sort (· ≤ ·) = List.ofFn ν := by
    rw [hroots', hr, Fin.univ_val_map, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hν.sortedLE_ofFn.pairwise
  intro k
  simp only [pencilEigenvalue, hsort, List.get_eq_getElem, List.getElem_ofFn, ν]
  rfl

end EyringKramer.Multiwell.Spectral.Perturbation
