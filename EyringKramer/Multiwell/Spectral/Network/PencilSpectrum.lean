/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Spectral.Network.GeneralizedMinmax
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilEigenvalue
import EyringKramer.Multiwell.Spectral.Network.PencilFactorization
import EyringKramer.Multiwell.Spectral.Network.PencilRoots
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis

/-! # Finite pencil spectrum -/

public section

open Matrix

namespace EyringKramer.Multiwell.Spectral

/-- There is a mass-orthonormal generalized eigenbasis with nondecreasing eigenvalues.
Those eigenvalues factor the pencil determinant polynomial and its real evaluations,
and the root count with multiplicity equals the dimension. -/
theorem pencil_determinant_factorization {I : Type*} [Fintype I] [DecidableEq I]
    (C : Matrix I I ℝ) (m : I → ℝ) (hC : C.IsSymm) (hm : ∀ i, 0 < m i) :
    ∃ (ν : Fin (Fintype.card I) → ℝ)
      (x : Module.Basis (Fin (Fintype.card I)) ℝ (I → ℝ)),
      Monotone ν ∧ (∀ j, C *ᵥ x j = ν j • (fun i => m i * x j i)) ∧
      (∀ j k, (∑ i, m i * x j i * x k i) = if j = k then 1 else 0) ∧
      pencilPolynomial C m =
        Polynomial.C (∏ i, m i) * ∏ j, (Polynomial.C (ν j) - Polynomial.X) ∧
      (∀ t : ℝ, (C - t • Matrix.diagonal m).det =
        (∏ i, m i) * ∏ j, (ν j - t)) ∧
      (pencilPolynomial C m).roots.card = Fintype.card I := by
  obtain ⟨ν, x, hν, hx, horth, _⟩ := generalized_spectral_basis C m hC hm
  exact ⟨ν, x, hν, hx, horth, pencil_factorization_of_basis C m hm ν x hx⟩

set_option linter.unusedDecidableInType false in
set_option linter.unusedVariables false in
/-- Any increasing generalized eigenbasis reads the ordered roots of the pencil. -/
theorem ordered_root_identification {I : Type*} [Fintype I] [DecidableEq I]
    (C : Matrix I I ℝ) (m : I → ℝ) (hC : C.IsSymm) (hm : ∀ i, 0 < m i)
    (hroots : (pencilPolynomial C m).roots.card = Fintype.card I)
    (ν : Fin (Fintype.card I) → ℝ)
    (x : Module.Basis (Fin (Fintype.card I)) ℝ (I → ℝ))
    (hν : Monotone ν)
    (heig : ∀ j, C *ᵥ x j = ν j • (fun i => m i * x j i))
    (horth : ∀ j k, (∑ i, m i * x j i * x k i) = if j = k then 1 else 0) :
    ∀ k, pencilEigenvalue C m hC hm hroots k = ν k := by
  obtain ⟨_, hread⟩ := pencil_eigenvalue_eq_of_basis C m hC hm ν x hν heig
  exact hread

/-- A simple ordered pencil root is exactly a one-dimensional generalized eigenspace. -/
theorem pencil_simple_index {I : Type*} [Fintype I] [DecidableEq I]
    (C : Matrix I I ℝ) (m : I → ℝ) (hC : C.IsSymm) (hm : ∀ i, 0 < m i)
    (hroots : (pencilPolynomial C m).roots.card = Fintype.card I)
    (k : Fin (Fintype.card I)) :
    ((∀ j, pencilEigenvalue C m hC hm hroots j =
        pencilEigenvalue C m hC hm hroots k → j = k) ↔
      (pencilPolynomial C m).rootMultiplicity (pencilEigenvalue C m hC hm hroots k) = 1) ∧
    ((pencilPolynomial C m).rootMultiplicity (pencilEigenvalue C m hC hm hroots k) = 1 ↔
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin'
        (C - (pencilEigenvalue C m hC hm hroots k) • Matrix.diagonal m))) = 1) := by
  classical
  obtain ⟨ν, x, hν, hx, horth, _⟩ := generalized_spectral_basis C m hC hm
  have hread := ordered_root_identification C m hC hm hroots ν x hν hx horth
  simp_rw [hread]
  rw [hread k]
  have hsort : (pencilPolynomial C m).roots.sort (· ≤ ·) = List.ofFn ν := by
    apply List.ext_get
    · rw [Multiset.length_sort, List.length_ofFn, hroots]
    · intro j hj hj'
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      exact hread ⟨j, by simpa only [List.length_ofFn] using hj'⟩
  have hcount : (pencilPolynomial C m).rootMultiplicity (ν k) =
      (Finset.univ.filter fun j => ν j = ν k).card := by
    rw [← Polynomial.count_roots, ← Multiset.sort_eq (pencilPolynomial C m).roots (· ≤ ·),
      hsort, Multiset.coe_count, List.count_ofFn]
  let mass : (I → ℝ) ≃ₗ[ℝ] (I → ℝ) :=
    LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℝ ℝ (m i) (hm i).ne'
  let T : Module.End ℝ (I → ℝ) := mass.symm.toLinearMap.comp C.toLin'
  have hmass (v : I → ℝ) : mass v = (fun i => m i * v i) := rfl
  have happly (v : I → ℝ) (a : ℝ) :
      T v = a • v ↔ C *ᵥ v = a • (fun i => m i * v i) := by
    change mass.symm (C *ᵥ v) = a • v ↔ _
    rw [LinearEquiv.symm_apply_eq, map_smul, hmass]
  have hTx (j : Fin (Fintype.card I)) : T (x j) = ν j • x j :=
    (happly _ _).2 (hx j)
  have hker : LinearMap.ker (C - ν k • diagonal m).toLin' = T.eigenspace (ν k) := by
    ext v
    rw [LinearMap.mem_ker, Module.End.mem_eigenspace_iff, happly]
    change (C - ν k • diagonal m) *ᵥ v = 0 ↔ _
    have hdiag : diagonal m *ᵥ v = (fun i => m i * v i) := by
      ext i
      exact mulVec_diagonal _ _ _
    rw [sub_mulVec, smul_mulVec, sub_eq_zero, hdiag]
  have hdim : Module.finrank ℝ (LinearMap.ker (C - ν k • diagonal m).toLin') =
      (Finset.univ.filter fun j => ν j = ν k).card := by
    rw [hker, x.finrank_eigenspace_eq_card hTx, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [hcount, hdim]
  refine ⟨?_, Iff.rfl⟩
  constructor
  · intro h
    have hs : (Finset.univ.filter fun j => ν j = ν k) = {k} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨h j, fun hj => by rw [hj]⟩
    rw [hs, Finset.card_singleton]
  · intro h j hj
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    have hk : k ∈ (Finset.univ.filter fun j => ν j = ν k) := by simp only
      [Finset.mem_filter, Finset.mem_univ, true_and]
    have hj' : j ∈ (Finset.univ.filter fun j => ν j = ν k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    rw [ha, Finset.mem_singleton] at hk hj'
    exact hj'.trans hk.symm

end EyringKramer.Multiwell.Spectral
