/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilEigenvalue
public import Mathlib.LinearAlgebra.Matrix.ToLin
import EyringKramer.Multiwell.Spectral.Network.PencilFactorization
import Mathlib.Data.List.Sort

/-! # Ordered pencil roots from an increasing generalized eigenbasis -/

public section

open Matrix

namespace EyringKramer.Multiwell.Spectral

/-- The increasing generalized eigenvalues are exactly the ordered roots of the determinant,
with one root per basis vector counted with multiplicity. -/
theorem pencil_eigenvalue_eq_of_basis {I : Type*} [Fintype I]
    (C : Matrix I I ℝ) (m : I → ℝ) (hC : C.IsSymm) (hm : ∀ i, 0 < m i)
    (ν : Fin (Fintype.card I) → ℝ)
    (x : Module.Basis (Fin (Fintype.card I)) ℝ (I → ℝ))
    (hν : Monotone ν)
    (heig : ∀ j, C *ᵥ x j = ν j • (fun i => m i * x j i)) :
    ∃ hroots : (pencilPolynomial C m).roots.card = Fintype.card I,
      ∀ k, pencilEigenvalue C m hC hm hroots k = ν k := by
  classical
  have hpoly := (pencil_factorization_of_basis C m hm ν x heig).1
  have hneg (j : Fin (Fintype.card I)) :
      Polynomial.C (ν j) - Polynomial.X = -(Polynomial.X - Polynomial.C (ν j)) :=
    (neg_sub _ _).symm
  have hr : (pencilPolynomial C m).roots = Finset.univ.val.map ν := by
    rw [hpoly, Polynomial.roots_C_mul _
      (Finset.prod_ne_zero_iff.mpr fun i _ => (hm i).ne'), Polynomial.roots_prod]
    · simp only [hneg, Polynomial.roots_neg, Polynomial.roots_X_sub_C,
        Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr fun j _ => by
        rw [hneg, neg_ne_zero]
        exact Polynomial.X_sub_C_ne_zero _
  have hsort : (pencilPolynomial C m).roots.sort (· ≤ ·) = List.ofFn ν := by
    rw [hr, Fin.univ_val_map, Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hν.sortedLE_ofFn.pairwise
  have hroots : (pencilPolynomial C m).roots.card = Fintype.card I := by
    rw [hr]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
  refine ⟨hroots, fun k => ?_⟩
  simp only [pencilEigenvalue, hsort, List.get_eq_getElem, List.getElem_ofFn]

end EyringKramer.Multiwell.Spectral
