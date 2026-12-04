/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib

/-! # Spectral decomposition of real symmetric matrices

For a real symmetric matrix `M`, the spectral theorem gives an orthogonal matrix `O` and
eigenvalues `ν` with `M = O * diagonal ν * Oᵀ`. It also describes the characteristic roots,
geometric multiplicities, functional calculus and spectral projections in that frame.

The proof assembles `Matrix.IsHermitian.spectral_theorem`, `Matrix.IsHermitian.cfc_eq`,
`Matrix.IsHermitian.roots_charpoly_eq_eigenvalues` and
`LinearMap.IsSymmetric.card_filter_eigenvalues_eq` from Mathlib.
-/

public section

namespace EyringKramer

open Matrix

private lemma star_eq_transpose {d : ℕ} (O : Matrix (Fin d) (Fin d) ℝ) : star O = Oᵀ := by
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]

/-- The finrank of an eigenspace of `M.toLin'` equals the number of indices with that
eigenvalue. -/
private lemma finrank_eigenspace_toLin' {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) (t : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace M.toLin' t) =
      Finset.card {i | hM.eigenvalues i = t} := by
  have hS := isSymmetric_toEuclideanLin_iff.mpr hM
  have hcard := hS.card_filter_eigenvalues_eq finrank_euclideanSpace t
  have heq : Module.End.eigenspace (toEuclideanLin M) t =
      (Module.End.eigenspace M.toLin' t).comap
        (WithLp.linearEquiv 2 ℝ (Fin d → ℝ) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] Fin d → ℝ) := by
    ext x
    simp only [Module.End.mem_eigenspace_iff, Submodule.mem_comap]
    rw [toLpLin_apply, ← WithLp.toLp_smul, ← Matrix.toLin'_apply]
    constructor
    · intro h; simpa using congrArg WithLp.ofLp h
    · intro h; exact congrArg (WithLp.toLp 2) h
  have hfr : Module.finrank ℝ (Module.End.eigenspace (toEuclideanLin M) t) =
      Module.finrank ℝ (Module.End.eigenspace M.toLin' t) := by
    rw [heq, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]
  rw [← hfr, ← hcard]
  refine Finset.card_equiv (Fintype.equivOfCardEq (Fintype.card_fin _)) (fun i => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change hM.eigenvalues₀ _ = t ↔ _
  simp [IsHermitian.eigenvalues]

/-- A real symmetric matrix `M` has an orthogonal decomposition `O * diagonal ν * Oᵀ`.
The functional calculus acts on the eigenvalues `ν`, which give the characteristic
roots with multiplicity. The geometric and algebraic multiplicities agree. The indicator
of any set `A` gives the orthogonal projection onto the span of the columns of `O`
with eigenvalues in `A`. -/
theorem symmetric_matrix_spectral_decomposition {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.IsHermitian) :
    ∃ O : Matrix (Fin d) (Fin d) ℝ, ∃ ν : Fin d → ℝ, O.transpose * O = 1 ∧
      O * O.transpose = 1 ∧ M = O * Matrix.diagonal ν * O.transpose ∧
      (∀ f : ℝ → ℝ, cfc f M = O * Matrix.diagonal (f ∘ ν) * O.transpose) ∧
      M.charpoly.roots = Finset.univ.val.map ν ∧
      (∀ t : ℝ, Module.finrank ℝ (Module.End.eigenspace M.toLin' t) =
        M.charpoly.roots.count t) ∧
      ∀ A : Set ℝ, (fun P : Matrix (Fin d) (Fin d) ℝ => P.transpose = P ∧ P * P = P ∧
        LinearMap.range P.toLin' =
          Submodule.span ℝ {v | ∃ i : Fin d, ν i ∈ A ∧ v = fun j => O j i})
        (cfc (A.indicator (fun _ => (1 : ℝ))) M) := by
  set O : Matrix (Fin d) (Fin d) ℝ := (hM.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  set ν := hM.eigenvalues with hνdef
  have hOtO : O.transpose * O = 1 := by
    rw [← star_eq_transpose]
    exact (Matrix.mem_unitaryGroup_iff').mp hM.eigenvectorUnitary.prop
  have hOOt : O * O.transpose = 1 := by
    rw [← star_eq_transpose]
    exact (Matrix.mem_unitaryGroup_iff).mp hM.eigenvectorUnitary.prop
  have hcfc : ∀ f : ℝ → ℝ, cfc f M = O * Matrix.diagonal (f ∘ ν) * O.transpose := by
    intro f
    rw [hM.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Function.id_comp, ← star_eq_transpose]
  have hroots : M.charpoly.roots = Finset.univ.val.map ν := by
    rw [hM.roots_charpoly_eq_eigenvalues, RCLike.ofReal_real_eq_id, Function.id_comp]
  refine ⟨O, ν, hOtO, hOOt, ?_, hcfc, hroots, ?_, ?_⟩
  · have h := hcfc id
    rw [cfc_id ℝ M hM.isSelfAdjoint, Function.id_comp] at h
    exact h
  · intro t
    rw [finrank_eigenspace_toLin' hM t, hroots, Multiset.count_map]
    simp only [Finset.filter_val, Finset.card, eq_comm, hνdef]
  · intro A
    set g : ℝ → ℝ := A.indicator (fun _ => (1 : ℝ)) with hgdef
    set D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (g ∘ ν) with hDdef
    have hDt : D.transpose = D := Matrix.diagonal_transpose _
    have hDD : D * D = D := by
      rw [hDdef, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      by_cases hi : ν i ∈ A <;> simp [hgdef, Set.indicator, hi]
    have hP : cfc g M = O * D * O.transpose := hcfc g
    refine ⟨?_, ?_, ?_⟩
    · rw [hP, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hDt,
        Matrix.mul_assoc]
    · rw [hP]
      calc O * D * O.transpose * (O * D * O.transpose)
          = O * D * (O.transpose * O) * D * O.transpose := by
            simp only [Matrix.mul_assoc]
        _ = O * D * O.transpose := by
            rw [hOtO, Matrix.mul_one, Matrix.mul_assoc O D D, hDD]
    · apply le_antisymm
      · rw [hP, Matrix.toLin'_mul]
        refine (LinearMap.range_comp_le_range _ _).trans ?_
        rw [Matrix.range_toLin', Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        by_cases hi : ν i ∈ A
        · have hcol : (O * D).col i = fun j => O j i := by
            funext j
            simp [hDdef, hgdef, Set.indicator, hi]
          rw [hcol]
          exact Submodule.subset_span ⟨i, hi, rfl⟩
        · have hcol : (O * D).col i = 0 := by
            funext j
            simp [hDdef, hgdef, Set.indicator, hi]
          rw [hcol]
          exact Submodule.zero_mem _
      · rw [Submodule.span_le]
        rintro _ ⟨i, hi, rfl⟩
        refine ⟨O *ᵥ Pi.single i 1, ?_⟩
        have hPO : cfc g M * O = O * D := by
          rw [hP, Matrix.mul_assoc, hOtO, Matrix.mul_one]
        rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, hPO, ← Matrix.mulVec_mulVec, hDdef,
          Matrix.diagonal_mulVec_single, Matrix.mulVec_single]
        funext j
        simp [hgdef, Set.indicator, hi]

end EyringKramer
