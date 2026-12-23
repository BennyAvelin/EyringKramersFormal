module

public import EyringKramer.Multiwell.Hierarchy.Perturbation.JetCalculus
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import TauCeti.Analysis.Matrix.Spectrum

/-! # Leading spectral blocks of a symmetric matrix family -/

set_option autoImplicit false

public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace EyringKramer.Multiwell.Hierarchy

private theorem map_noiseExpansion_zero {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : Spectral.Noise → X} {g : ℕ → X} (h : HasNoiseExpansion G g 0) (L : X →L[ℝ] Y) :
    HasNoiseExpansion (fun t => L (G t)) (fun _ => L (g 0)) 0 := by
  obtain ⟨f, hf, C, δ, hC, hδ, hδ₁, hbound⟩ := h
  refine ⟨fun t => L (f t), fun t => congrArg L (hf t), ?_⟩
  refine ⟨max ‖L‖ 1 * C, δ, mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hC,
    hδ, hδ₁, fun t ht htδ => ?_⟩
  simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul,
    pow_one] at hbound ⊢
  rw [← map_sub]
  calc
    ‖L (f t - g 0)‖ ≤ ‖L‖ * ‖f t - g 0‖ := L.le_opNorm _
    _ ≤ max ‖L‖ 1 * (C * t) :=
      mul_le_mul (le_max_left _ _) (hbound t ht htδ) (norm_nonneg _)
        (zero_le_one.trans (le_max_right _ _))
    _ = max ‖L‖ 1 * C * t := (mul_assoc _ _ _).symm

-- Symmetry of the leading matrix suffices for the block decomposition.
open Classical in
set_option linter.unusedVariables false in
/-- An orthonormal splitting at a leading eigenvalue, with order-zero block expansions. -/
theorem leading_eigenspace_blocks {I : Type*} [Fintype I] [DecidableEq I]
    (G : Spectral.Noise → Matrix I I ℝ) (g : ℕ → Matrix I I ℝ)
    (hG : ∀ t, (G t).IsSymm) (hg : (g 0).IsSymm) (μ : ℝ)
    (hμ : μ ∈ (g 0).charpoly.roots) (he : HasNoiseExpansion G g 0) :
    let E := Fin ((g 0).charpoly.roots.count μ)
    let F := Fin (Fintype.card I - (g 0).charpoly.roots.count μ)
    ∃ V : Matrix I (E ⊕ F) ℝ, Vᵀ * V = 1 ∧ V * Vᵀ = 1 ∧
      IsPencilEigenbasis (g 0) (fun _ => 1) μ (Matrix.of fun i j => V i (Sum.inl j)) ∧
      let B₀ := Vᵀ * g 0 * V
      let B := fun t => Vᵀ * G t * V
      B₀.toBlocks₁₁ = μ • 1 ∧ B₀.toBlocks₂₁ = 0 ∧ B₀.toBlocks₁₂ = 0 ∧
        (Nonempty F → IsUnit (B₀.toBlocks₂₂ - μ • 1).det) ∧
        HasNoiseExpansion (fun t => (B t).toBlocks₁₁) (fun _ => μ • 1) 0 ∧
        HasNoiseExpansion (fun t => (B t).toBlocks₂₁) (fun _ => 0) 0 ∧
        HasNoiseExpansion (fun t => (B t).toBlocks₂₂) (fun _ => B₀.toBlocks₂₂) 0 := by
  intro E F
  have hA := Matrix.isHermitian_iff_isSymm.mpr hg
  let d := hA.eigenvalues
  -- The root count includes every eigenvalue index in this fiber.
  let p : I → Prop := fun i => d i = μ
  have hcard : Fintype.card {i // p i} = (g 0).charpoly.roots.count μ := by
    rw [Fintype.card_subtype, hA.roots_charpoly_eq_eigenvalues,
      Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
    simp only [Finset.card, Finset.filter_val, RCLike.ofReal_real_eq_id, Function.id_comp,
      Function.comp_apply, eq_comm, p, d]
  have hcardCompl : Fintype.card {i // ¬p i} =
      Fintype.card I - (g 0).charpoly.roots.count μ := by
    rw [Fintype.card_subtype_compl, hcard]
  let eE : E ≃ {i // p i} := (Fintype.equivFinOfCardEq hcard).symm
  let eF : F ≃ {i // ¬p i} := (Fintype.equivFinOfCardEq hcardCompl).symm
  let e : E ⊕ F ≃ I := (Equiv.sumCongr eE eF).trans (Equiv.sumCompl p)
  have hleft (j : E) : d (e (Sum.inl j)) = μ := (eE j).property
  have hright (j : F) : d (e (Sum.inr j)) ≠ μ := (eF j).property
  let U : Matrix I I ℝ := hA.eigenvectorUnitary
  have hstar : star U = Uᵀ := Matrix.conjTranspose_eq_transpose_of_trivial U
  have hU₁ : Uᵀ * U = 1 := hstar ▸ Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hU₂ : U * Uᵀ = 1 := hstar ▸ Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hUdiag : Uᵀ * g 0 * U = diagonal d := by
    rw [← hstar]
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using
      hA.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary
  let V : Matrix I (E ⊕ F) ℝ := U.submatrix id e
  have hV₁ : Vᵀ * V = 1 := by
    change Uᵀ.submatrix e (Equiv.refl I) * U.submatrix (Equiv.refl I) e = 1
    rw [submatrix_mul_equiv, hU₁, submatrix_one_equiv]
  have hV₂ : V * Vᵀ = 1 := by
    change U.submatrix id e * Uᵀ.submatrix e id = 1
    rw [submatrix_mul_equiv, hU₂, submatrix_id_id]
  have hdiag : Vᵀ * g 0 * V = diagonal (d ∘ e) := by
    change Uᵀ.submatrix e (Equiv.refl I) * (g 0).submatrix (Equiv.refl I) (Equiv.refl I) *
      U.submatrix (Equiv.refl I) e = _
    rw [submatrix_mul_equiv, submatrix_mul_equiv, hUdiag,
      submatrix_diagonal_equiv]
  have hJ : (Vᵀ * g 0 * V).toBlocks₁₁ = μ • 1 := by
    rw [hdiag, toBlocks₁₁_diagonal, smul_one_eq_diagonal]
    exact congrArg diagonal (funext hleft)
  have hK : (Vᵀ * g 0 * V).toBlocks₂₁ = 0 := by
    rw [hdiag, toBlocks₂₁_diagonal]
  refine ⟨V, hV₁, hV₂, ?_, hJ, hK, by rw [hdiag, toBlocks₁₂_diagonal], ?_, ?_⟩
  · let W : Matrix I E ℝ := Matrix.of fun i j => V i (Sum.inl j)
    change IsPencilEigenbasis (g 0) (fun _ => 1) μ W
    unfold IsPencilEigenbasis
    simp only [diagonal_one, one_mulVec]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.mul_one]
      change (Vᵀ * V).toBlocks₁₁ = 1
      rw [hV₁, ← diagonal_one, toBlocks₁₁_diagonal, diagonal_one]
    · intro j
      have hcol : (fun i => W i j) = (hA.eigenvectorBasis (e (Sum.inl j))).ofLp :=
        funext fun i => hA.eigenvectorUnitary_apply i (e (Sum.inl j))
      rw [hcol]
      exact (hA.mulVec_eigenvectorBasis _).trans
        (congrArg (fun a : ℝ => a • (hA.eigenvectorBasis (e (Sum.inl j))).ofLp) (hleft j))
    · intro x hx
      -- Only the leading coordinates contribute to an eigenvector at μ.
      have hzero (j : F) : (Vᵀ *ᵥ x) (Sum.inr j) = 0 := by
        change (Uᵀ.submatrix e (Equiv.refl I) *ᵥ x) (Sum.inr j) = 0
        rw [submatrix_mulVec_equiv]
        exact hstar ▸ hA.star_eigenvectorUnitary_mulVec_apply_eq_zero hx (hright j)
      have hxV : V *ᵥ (Vᵀ *ᵥ x) = x := by rw [mulVec_mulVec, hV₂, one_mulVec]
      rw [← hxV, mulVec_eq_sum, Fintype.sum_sum_type]
      simp only [op_smul_eq_smul, hzero, zero_smul, Finset.sum_const_zero, add_zero]
      refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span (Set.mem_range_self j)
  · intro _
    rw [hdiag, toBlocks₂₂_diagonal, smul_one_eq_diagonal, diagonal_sub, det_diagonal]
    exact isUnit_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun j _ => sub_ne_zero.mpr (hright j))
  · let conjugate := (mulRightLinearMap (E ⊕ F) ℝ V).comp (mulLeftLinearMap I ℝ Vᵀ)
    let block {K L : Type} (r : K → E ⊕ F) (c : L → E ⊕ F)
        [Fintype K] [Fintype L] : Matrix I I ℝ →L[ℝ] Matrix K L ℝ :=
      let restrict : Matrix (E ⊕ F) (E ⊕ F) ℝ →ₗ[ℝ] Matrix K L ℝ :=
        LinearMap.pi fun i => (LinearMap.funLeft ℝ ℝ c).comp (LinearMap.proj (r i))
      (restrict.comp conjugate).toContinuousLinearMap
    refine ⟨?_, ?_, ?_⟩
    · rw [← hJ]
      exact map_noiseExpansion_zero he (block Sum.inl Sum.inl)
    · rw [← hK]
      exact map_noiseExpansion_zero he (block Sum.inr Sum.inl)
    · exact map_noiseExpansion_zero he (block Sum.inr Sum.inr)

-- The interval count still holds when the center has zero multiplicity.
open Classical in
set_option linter.unusedVariables false in
/-- A small perturbation preserves the full multiplicity in a leading isolating interval. -/
theorem ordered_spectrum_isolating_interval {I : Type*} [Fintype I] [DecidableEq I]
    (G : Spectral.Noise → Matrix I I ℝ) (G₀ : Matrix I I ℝ)
    (hG : ∀ t, (G t).IsSymm) (h₀ : G₀.IsSymm)
    (he : HasNoiseExpansion G (fun _ => G₀) 0) (μ r : ℝ)
    (hμ : μ ∈ G₀.charpoly.roots) (hr : 0 < r)
    (hgap : ∀ l ∈ G₀.charpoly.roots, l ≠ μ → 3 * r < |l - μ|) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ t : Spectral.Noise, t.val ≤ δ →
      ((G t).charpoly.roots.filter fun l => |l - μ| < r).card =
        G₀.charpoly.roots.count μ := by
  obtain ⟨f, hf, C, δ₀, hC, hδ₀, hδ₀₁, hbound⟩ := he
  refine ⟨min δ₀ (r / (2 * C)), lt_min hδ₀ (div_pos hr (mul_pos (by norm_num) hC)),
    (min_le_left _ _).trans hδ₀₁, ?_⟩
  intro t ht
  have hnorm : ‖G t - G₀‖ < r := by
    have hb := hbound t.val t.property.1 (ht.trans (min_le_left _ _))
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, one_smul,
      pow_one, hf] at hb
    have hsmall : C * t.val ≤ r / 2 := by
      have h := (le_div_iff₀ (mul_pos (by norm_num) hC)).mp
        (ht.trans (min_le_right _ _))
      linarith only [h]
    exact hb.trans_lt (hsmall.trans_lt (by linarith only [hr]))
  let a := (Matrix.isHermitian_iff_isSymm.mpr (hG t)).eigenvalues₀
  let b := (Matrix.isHermitian_iff_isSymm.mpr h₀).eigenvalues₀
  have haRoots : (G t).charpoly.roots = Finset.univ.val.map a := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using
      (Matrix.isHermitian_iff_isSymm.mpr (hG t)).roots_charpoly_eq_eigenvalues₀
  have hbRoots : G₀.charpoly.roots = Finset.univ.val.map b := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using
      (Matrix.isHermitian_iff_isSymm.mpr h₀).roots_charpoly_eq_eigenvalues₀
  have hnear (k : Fin (Fintype.card I)) : |a k - b k| < r := by
    have h := ordered_eigenvalue_norm_bound (G t) G₀ (hG t) h₀ k.rev
    simp only [Spectral.Perturbation.orderedEigenvalue, Fin.rev_rev] at h
    exact h.trans_lt hnorm
  have hslots (k : Fin (Fintype.card I)) : |a k - μ| < r ↔ μ = b k := by
    constructor
    · intro hk
      by_contra hne
      have hmem : b k ∈ G₀.charpoly.roots := by
        rw [hbRoots]
        exact Multiset.mem_map.mpr ⟨k, Finset.mem_val.mpr (Finset.mem_univ k), rfl⟩
      have hsep := hgap (b k) hmem (Ne.symm hne)
      have htri : |b k - μ| ≤ |b k - a k| + |a k - μ| := abs_sub_le _ _ _
      rw [abs_sub_comm (b k) (a k)] at htri
      have hknear := hnear k
      linarith only [hsep, htri, hknear, hk, hr]
    · intro hk
      rw [hk]
      exact hnear k
  rw [haRoots, hbRoots, Multiset.filter_map, Multiset.card_map, Multiset.count_map]
  exact congrArg Multiset.card (Multiset.filter_congr fun k _ => hslots k)

end EyringKramer.Multiwell.Hierarchy

end
