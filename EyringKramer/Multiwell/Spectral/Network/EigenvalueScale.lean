/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilEigenvalue
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.Polynomial.Roots
import TauCeti.LinearAlgebra.Matrix.Determinant.Pencil

/-! # The polynomial change of variable for network normalization -/

public noncomputable section

open Matrix

namespace EyringKramer.Multiwell.Spectral

/-- Different numerator and mass scales induce a linear polynomial change of variable. -/
theorem network_pencil_rescale {I : Type*} [Fintype I]
    (C : Matrix I I ℝ) (m : I → ℝ) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    pencilPolynomial (a⁻¹ • C) (b⁻¹ • m) =
      Polynomial.C (a⁻¹ ^ Fintype.card I) *
        (pencilPolynomial C m).comp (Polynomial.C (a / b) * Polynomial.X) := by
  classical
  have heval (B : Matrix I I ℝ) (w : I → ℝ) (t : ℝ) :
      (pencilPolynomial B w).eval t = (B - t • diagonal w).det := by
    have hmap : (-diagonal w).map (Polynomial.C (R := ℝ)) =
        -diagonal (fun i => Polynomial.C (w i)) := by
      rw [Matrix.map_neg _ (map_neg Polynomial.C), Matrix.diagonal_map Polynomial.C_0]
    simpa only [pencilPolynomial, hmap, smul_neg, sub_eq_add_neg, add_comm] using
      Polynomial.eval_det_X_add_C (-diagonal w) B t
  apply Polynomial.funext
  intro t
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, heval, heval]
  have hmatrix : a⁻¹ • C - t • diagonal (b⁻¹ • m) =
      a⁻¹ • (C - (a / b * t) • diagonal m) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, diagonal_apply,
      Pi.smul_apply]
    split_ifs with hij
    · field_simp
    · simp only [mul_zero, sub_zero]
  rw [hmatrix, det_smul]

/-- The positive change of variable preserves multiplicities and increasing order. -/
theorem network_pencil_rescale_spectrum {I : Type*} [Fintype I]
    (C : Matrix I I ℝ) (m : I → ℝ) (hC : C.IsSymm) (hm : ∀ i, 0 < m i)
    (hrx : (pencilPolynomial C m).roots.card = Fintype.card I)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ hrn : (pencilPolynomial (a⁻¹ • C) (b⁻¹ • m)).roots.card = Fintype.card I,
      (∀ k, pencilEigenvalue C m hC hm hrx k = a / b *
        pencilEigenvalue (a⁻¹ • C) (b⁻¹ • m) (hC.smul a⁻¹)
          (fun i => mul_pos (inv_pos.mpr hb) (hm i)) hrn k) ∧
      ∀ (ν : ℝ) (c : I → ℝ),
        ((a⁻¹ • C) *ᵥ c = ν • (fun i => (b⁻¹ • m) i * c i)) ↔
          C *ᵥ c = (a / b * ν) • (fun i => m i * c i) := by
  classical
  have hroots : (pencilPolynomial C m).roots =
      (pencilPolynomial (a⁻¹ • C) (b⁻¹ • m)).roots.map (fun t => (a / b) * t) := by
    rw [network_pencil_rescale C m a b ha.ne' hb.ne',
      Polynomial.roots_C_mul _ (pow_ne_zero _ (inv_ne_zero ha.ne'))]
    simpa only [add_zero, Polynomial.C_0] using
      ((pencilPolynomial C m).map_roots_comp_C_mul_X_add_C (a / b) 0
        (isUnit_iff_ne_zero.mpr (div_ne_zero ha.ne' hb.ne'))).symm
  have hrn : (pencilPolynomial (a⁻¹ • C) (b⁻¹ • m)).roots.card = Fintype.card I := by
    rw [hroots, Multiset.card_map] at hrx
    exact hrx
  refine ⟨hrn, ?_, ?_⟩
  · intro k
    have hsort := Multiset.map_sort
      (s := (pencilPolynomial (a⁻¹ • C) (b⁻¹ • m)).roots)
      (r := (· ≤ ·)) (r' := (· ≤ ·)) (f := fun t => (a / b) * t)
      (fun x _ y _ => (mul_le_mul_iff_right₀ (div_pos ha hb)).symm)
    simp only [pencilEigenvalue, hroots, ← hsort, List.get_eq_getElem, List.getElem_map]
  · intro ν c
    rw [smul_mulVec]
    have hright : (a / b * ν) • (fun i => m i * c i) =
        a • (ν • (fun i => (b⁻¹ • m) i * c i)) := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    rw [hright, ← smul_right_inj ha.ne', smul_smul, mul_inv_cancel₀ ha.ne', one_smul]

end EyringKramer.Multiwell.Spectral

end
