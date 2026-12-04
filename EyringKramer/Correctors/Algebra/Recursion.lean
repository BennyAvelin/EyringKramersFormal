/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Correctors.Algebra.OuTriangular
public import EyringKramer.Frozen.Defs.IsCorrectorSeq
import TauCeti.RingTheory.MvPolynomial.LinearSubst
import EyringKramer.Lib.LinearAlgebra.Spectral

/-!
# Polynomial solvability of the corrector recursion

The drift is diagonal in an orthonormal eigenbasis and the Laplacian lowers total degree.
Induction on degree gives surjectivity on each bounded-degree polynomial space.
Finite dimensionality then gives injectivity. Applying the polynomial inverse constructs
a corrector sequence that is unique at every positive index.
-/

@[expose] public noncomputable section

open Matrix MvPolynomial
open scoped BigOperators RealInnerProductSpace

namespace EyringKramer

variable {d : ℕ}

private abbrev Poly (d : ℕ) := MvPolynomial (Fin d) ℝ

private theorem basis_columns (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)))
    (j k : Fin d) : ∑ i, b i j * b i k = if j = k then 1 else 0 := by
  have h := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x k)
    (b.sum_repr' (EuclideanSpace.single j (1 : ℝ)))
  simpa [EuclideanSpace.inner_single_right, Pi.single_apply, eq_comm] using h

private def basisSubst (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    Poly d ≃ₐ[ℝ] Poly d :=
  AlgEquiv.ofAlgHom (linearSubst (Matrix.of fun i j => b i j))
    (linearSubst (Matrix.of fun i j => b j i))
    (by
      rw [← linearSubst_mul]
      have hm : (Matrix.of fun i j => b j i) * (Matrix.of fun i j => b i j) = 1 := by
        ext i j
        simpa only [Matrix.mul_apply, of_apply, Matrix.one_apply] using basis_columns b i j
      rw [hm, linearSubst_one])
    (by
      rw [← linearSubst_mul]
      have hm : (Matrix.of fun i j => b i j) * (Matrix.of fun i j => b j i) = 1 := by
        ext i j
        have h := b.inner_eq_ite i j
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm,
          Matrix.mul_apply, Matrix.one_apply] using h
      rw [hm, linearSubst_one])

private theorem basisSubst_monomial
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (α : Fin d →₀ ℕ) :
    basisSubst b (monomial α 1) = basisMonomial b α := by
  classical
  simp [basisSubst, linearSubst_eq_aeval, monomial_eq, basisMonomial, Finsupp.prod_fintype]

private theorem basisSubst_C
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    basisSubst b (C r) = C r := by
  simp [basisSubst, linearSubst_eq_aeval]

private theorem multiDegree_sum (α : Fin d →₀ ℕ) :
    α.sum (fun _ n => n) = ∑ i, α i :=
  Finsupp.sum_fintype _ _ (fun _ => rfl)

private theorem pderiv_degree_zero (i : Fin d) (p : Poly d) (hp : p.totalDegree = 0) :
    pderiv i p = 0 := by
  rw [(totalDegree_eq_zero_iff_eq_C.mp hp), pderiv_C]

private def laplacePoly : Poly d →ₗ[ℝ] Poly d :=
  ∑ i, (pderiv i).toLinearMap.comp (pderiv i).toLinearMap

private theorem laplacePoly_apply (p : Poly d) :
    laplacePoly p = ∑ i, pderiv i (pderiv i p) := by
  simp [laplacePoly]

private theorem laplacePoly_degree (p : Poly d) :
    (laplacePoly p).totalDegree ≤ p.totalDegree := by
  rw [laplacePoly_apply]
  exact totalDegree_finsetSum_le fun i _ =>
    ((totalDegree_pderiv_le i _).trans (Nat.sub_le _ _)).trans
      ((totalDegree_pderiv_le i p).trans (Nat.sub_le _ _))

private theorem laplacePoly_degree_step (p : Poly d) (N : ℕ)
    (hp : p.totalDegree ≤ N + 1) : (laplacePoly p).totalDegree ≤ N := by
  rw [laplacePoly_apply]
  apply totalDegree_finsetSum_le
  intro i _
  have hfirst : (pderiv i p).totalDegree ≤ N :=
    (totalDegree_pderiv_le i p).trans
      (by simpa only [Nat.add_sub_cancel] using Nat.sub_le_sub_right hp 1)
  exact (totalDegree_pderiv_le i _).trans ((Nat.sub_le _ _).trans hfirst)

private def drift (S : Matrix (Fin d) (Fin d) ℝ) : Derivation ℝ (Poly d) (Poly d) :=
  ∑ i, (∑ j, C (S i j) * X j) • pderiv i

private theorem drift_apply (S : Matrix (Fin d) (Fin d) ℝ) (p : Poly d) :
    drift S p = ∑ i, ∑ j, C (S i j) * X j * pderiv i p := by
  simp only [drift, sum_apply, smul_apply, smul_eq_mul, Finset.sum_mul]

private theorem drift_X (S : Matrix (Fin d) (Fin d) ℝ) (i : Fin d) :
    drift S (X i) = ∑ j, C (S i j) * X j := by
  simp [drift, pderiv_X, Pi.single_apply, smul_eq_mul]

/-- The shifted polynomial Ornstein–Uhlenbeck operator as a real linear map. -/
@[no_expose] def ouLinear (lam : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) :
    MvPolynomial (Fin d) ℝ →ₗ[ℝ] MvPolynomial (Fin d) ℝ :=
  lam • LinearMap.id - laplacePoly + (drift S).toLinearMap

/-- Applying the linear map gives the shifted polynomial Ornstein–Uhlenbeck operator. -/
theorem ouLinear_apply (lam : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (p : MvPolynomial (Fin d) ℝ) :
    ouLinear lam S p = ouOperator lam S p := by
  simp only [ouLinear, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, laplacePoly_apply, Derivation.coeFn_coe, drift_apply,
    ouOperator, smul_eq_C_mul]
  abel

/-- If the shifted operator is bijective on the polynomials of total degree at most `N` for
every `N`, then its linear map on all polynomials is injective. -/
theorem ouLinear_injective_of_bijOn (lam : ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (hN : ∀ N : ℕ, Set.BijOn (ouOperator lam S) (restrictTotalDegree (Fin d) ℝ N)
      (restrictTotalDegree (Fin d) ℝ N)) :
    Function.Injective (ouLinear lam S) := by
  intro p q hpq
  let N := max p.totalDegree q.totalDegree
  apply (hN N).injOn
  · exact (mem_restrictTotalDegree _ _ _).mpr (le_max_left _ _)
  · exact (mem_restrictTotalDegree _ _ _).mpr (le_max_right _ _)
  · simpa only [ouLinear_apply] using hpq

/-- If the shifted Ornstein–Uhlenbeck map is injective, any two solutions of the same
corrector recursion agree at each positive index. -/
theorem IsCorrectorSeq.eq_of_ouLinear_injective {D : CorrectorData d}
    {p q : ℕ → MvPolynomial (Fin d) ℝ} (hp : IsCorrectorSeq D p) (hq : IsCorrectorSeq D q)
    (hinj : Function.Injective (ouLinear D.lam D.S)) : ∀ k, 1 ≤ k → q k = p k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    apply hinj
    simp only [ouLinear_apply]
    rw [hq k hk, hp k hk]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    rw [ih (k - j) (by omega) (by omega)]

private theorem drift_subst (S T A : Matrix (Fin d) (Fin d) ℝ)
    (hgen : ∀ i, drift S (linearSubst A (X i)) = linearSubst A (drift T (X i))) (p : Poly d) :
    drift S (linearSubst A p) = linearSubst A (drift T p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp only [linearSubst_eq_aeval, algHom_C, algebraMap_eq, derivation_C, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hgen]

private theorem drift_basis_coord (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.IsHermitian)
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (heig : ∀ i, S *ᵥ WithLp.ofLp (b i) = ν i • WithLp.ofLp (b i)) (k : Fin d) :
    drift S (∑ j, C (b k j) * X j) = C (ν k) * ∑ j, C (b k j) * X j := by
  have hs : ∀ i j, S i j = S j i := by
    intro i j
    simpa only [star_trivial] using hS.apply j i
  simp only [map_sum, Derivation.leibniz, derivation_C, add_zero,
    smul_eq_mul, mul_zero, drift_X, Finset.mul_sum]
  simp only [← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul]
  congr 1
  simp only [← map_mul]
  rw [← map_sum]
  have h := congrFun (heig k) j
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hs i j, mul_comm]

private theorem drift_basis_monomial (S : Matrix (Fin d) (Fin d) ℝ)
    (hS : S.IsHermitian)
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (heig : ∀ i, S *ᵥ WithLp.ofLp (b i) = ν i • WithLp.ofLp (b i))
    (α : Fin d →₀ ℕ) :
    drift S (basisMonomial b α) = C (∑ i, ν i * α i) * basisMonomial b α := by
  have hgen : ∀ i, drift S (linearSubst (Matrix.of fun i j => b i j) (X i)) =
      linearSubst (Matrix.of fun i j => b i j) (drift (Matrix.diagonal ν) (X i)) := by
    intro i
    simpa [linearSubst_eq_aeval, drift_X, Matrix.diagonal_apply, apply_ite] using
      drift_basis_coord S hS b ν heig i
  have h := drift_subst S (Matrix.diagonal ν) (Matrix.of fun i j => b i j) hgen
    (monomial α 1)
  have hd : drift (Matrix.diagonal ν) (monomial α 1) =
      C (∑ i, ν i * α i) * monomial α 1 := by
    rw [drift_apply]
    simp only [Matrix.diagonal_apply, apply_ite, C_0]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp only [mul_assoc, X_mul_pderiv_monomial, nsmul_eq_mul]
    simp only [← C_eq_natCast, ← mul_assoc, ← map_mul]
    rw [← Finset.sum_mul, ← map_sum]
  change drift S (basisSubst b (monomial α 1)) =
    basisSubst b (drift (Matrix.diagonal ν) (monomial α 1)) at h
  rw [basisSubst_monomial, hd, map_mul, basisSubst_monomial] at h
  simpa only [basisSubst_C] using h

/-- Every eigenvalue in an orthonormal eigenbasis of the corrector precision is positive. -/
theorem CorrectorData.eigenvalues_pos (D : CorrectorData d)
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (heig : ∀ i, D.S *ᵥ WithLp.ofLp (b i) = ν i • WithLp.ofLp (b i)) :
    ∀ i, 0 < ν i := by
  intro i
  have hb : WithLp.ofLp (b i) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.mpr (b.orthonormal.ne_zero i)
  have h := D.posDef.dotProduct_mulVec_pos hb
  rw [heig i, dotProduct_smul] at h
  have hn : WithLp.ofLp (b i) ⬝ᵥ WithLp.ofLp (b i) = 1 := by
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] using b.inner_eq_one i
  simpa only [gt_iff_lt, star_trivial, hn, smul_eq_mul, mul_one] using h

/-- For a positive shift `λ` and positive eigenvalues `ν_i`, the diagonal entry
`λ + ∑_i ν_i α_i` is positive for every monomial exponent `α`. -/
theorem ou_diagonal_pos {lam : ℝ} (hlam : 0 < lam) {ν : Fin d → ℝ}
    (hν : ∀ i, 0 < ν i) (α : Fin d →₀ ℕ) : 0 < lam + ∑ i, ν i * α i :=
  add_pos_of_pos_of_nonneg hlam
    (Finset.sum_nonneg fun i _ => mul_nonneg (hν i).le (Nat.cast_nonneg _))

private theorem basisSubst_degree
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (p : Poly d) :
    (basisSubst b p).totalDegree ≤ p.totalDegree :=
  totalDegree_linearSubst_le _ p

private theorem basisSubst_symm_degree
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (p : Poly d) :
    ((basisSubst b).symm p).totalDegree ≤ p.totalDegree :=
  totalDegree_linearSubst_le _ p

private theorem basisMonomial_degree
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (α : Fin d →₀ ℕ) :
    (basisMonomial b α).totalDegree ≤ ∑ i, α i := by
  rw [← basisSubst_monomial]
  exact (basisSubst_degree b _).trans ((totalDegree_monomial_le α 1).trans_eq
    (multiDegree_sum α))

private theorem basisSubst_expand
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (p : Poly d) :
    basisSubst b p = p.coeff.sum (fun α a => C a * basisMonomial b α) := by
  classical
  conv_lhs => rw [p.as_sum]
  simp only [map_sum, MvPolynomial.sum_def]
  apply Finset.sum_congr rfl
  intro α _
  rw [← mul_one (p.coeff α), ← C_mul_monomial, map_mul, basisSubst_monomial,
    basisSubst_C]
  simp only [mul_one]

private def eigenExpansion
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (p : Poly d) :
    (Fin d →₀ ℕ) →₀ ℝ := ((basisSubst b).symm p).coeff

private theorem eigenExpansion_sum
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (p : Poly d) :
    (eigenExpansion b p).sum (fun α a => C a * basisMonomial b α) = p := by
  rw [eigenExpansion, ← basisSubst_expand, AlgEquiv.apply_symm_apply]

private theorem eigenExpansion_degree
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (p : Poly d)
    (α : Fin d →₀ ℕ) (hα : α ∈ (eigenExpansion b p).support) :
    ∑ i, α i ≤ p.totalDegree := by
  rw [← multiDegree_sum]
  exact (le_totalDegree hα).trans (basisSubst_symm_degree b p)

private theorem ou_basis_monomial (D : CorrectorData d)
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (heig : ∀ i, D.S *ᵥ WithLp.ofLp (b i) = ν i • WithLp.ofLp (b i))
    (α : Fin d →₀ ℕ) :
    ouLinear D.lam D.S (basisMonomial b α) =
      C (D.lam + ∑ i, ν i * α i) * basisMonomial b α - laplacePoly (basisMonomial b α) := by
  change D.lam • basisMonomial b α - laplacePoly (basisMonomial b α) +
    drift D.S (basisMonomial b α) = _
  rw [drift_basis_monomial D.S D.posDef.isHermitian b ν heig, smul_eq_C_mul, map_add]
  ring

private theorem ou_triangular (D : CorrectorData d)
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (heig : ∀ i, D.S *ᵥ WithLp.ofLp (b i) = ν i • WithLp.ofLp (b i)) :
    IsOuTriangular D.lam D.S b ν := by
  classical
  intro α
  by_cases hz : ∑ i, α i = 0
  · have ha : α = 0 := by
      ext i
      have := Finset.sum_eq_zero_iff.mp hz i (Finset.mem_univ i)
      exact this
    subst α
    refine ⟨0, by simp, ?_⟩
    simp [basisMonomial, ouOperator]
  · refine ⟨eigenExpansion b (-laplacePoly (basisMonomial b α)), ?_, ?_⟩
    · intro β hβ
      have h := eigenExpansion_degree b (-laplacePoly (basisMonomial b α)) β hβ
      rw [totalDegree_neg] at h
      have hl := laplacePoly_degree_step (basisMonomial b α) ((∑ i, α i) - 1)
        (by have := basisMonomial_degree b α; omega)
      exact lt_of_le_of_lt (h.trans hl) (by omega)
    · rw [← ouLinear_apply, ou_basis_monomial D b ν heig, eigenExpansion_sum]
      exact sub_eq_add_neg _ _

private theorem drift_degree (S : Matrix (Fin d) (Fin d) ℝ) (p : Poly d) :
    (drift S p).totalDegree ≤ p.totalDegree := by
  rw [drift_apply]
  apply totalDegree_finsetSum_le
  intro i _
  apply totalDegree_finsetSum_le
  intro j _
  cases hn : p.totalDegree with
  | zero => simp only [pderiv_degree_zero i p hn, mul_zero, totalDegree_zero, Std.le_refl]
  | succ N =>
    have hp := totalDegree_pderiv_le i p
    simp only [hn, Nat.add_sub_cancel] at hp
    apply (totalDegree_mul _ _).trans
    have hl : (C (S i j) * (X j : Poly d)).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by simp)
    omega

private theorem ouLinear_degree (lam : ℝ) (S : Matrix (Fin d) (Fin d) ℝ) (p : Poly d) :
    (ouLinear lam S p).totalDegree ≤ p.totalDegree := by
  change (lam • p - laplacePoly p + drift S p).totalDegree ≤ _
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_sub _ _).trans
    exact max_le (totalDegree_smul_le _ _) (laplacePoly_degree p)
  · exact drift_degree S p

private theorem ou_bijOn (D : CorrectorData d)
    (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ)
    (heig : ∀ i, D.S *ᵥ WithLp.ofLp (b i) = ν i • WithLp.ofLp (b i)) (N : ℕ) :
    Set.BijOn (ouOperator D.lam D.S) (restrictTotalDegree (Fin d) ℝ N)
      (restrictTotalDegree (Fin d) ℝ N) := by
  classical
  let V := restrictTotalDegree (Fin d) ℝ N
  let A := ouLinear D.lam D.S
  let W := V.map A
  have hpos : ∀ α : Fin d →₀ ℕ, 0 < D.lam + ∑ i, ν i * α i := by
    exact ou_diagonal_pos D.lam_pos (D.eigenvalues_pos b ν heig)
  have hmon : ∀ n : ℕ, ∀ α : Fin d →₀ ℕ, (∑ i, α i) = n → n ≤ N →
      basisMonomial b α ∈ W := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro α hn hN
      have hm : basisMonomial b α ∈ V :=
        (mem_restrictTotalDegree _ _ _).mpr ((basisMonomial_degree b α).trans (hn ▸ hN))
      obtain ⟨c, hc, heq⟩ := ou_triangular D b ν heig α
      have hlower : c.sum (fun β a => C a * basisMonomial b β) ∈ W := by
        change ∑ β ∈ c.support, C (c β) * basisMonomial b β ∈ W
        apply Submodule.sum_mem
        intro β hβ
        rw [C_mul']
        exact W.smul_mem _ (ih (∑ i, β i) (hn ▸ hc β hβ) β rfl
          ((hc β hβ).le.trans (hn ▸ hN)))
      have hA : ouOperator D.lam D.S (basisMonomial b α) ∈ W := by
        rw [← ouLinear_apply]
        exact Submodule.mem_map.mpr ⟨_, hm, rfl⟩
      rw [heq] at hA
      have hdiag := W.sub_mem hA hlower
      simp only [add_sub_cancel_right] at hdiag
      have h := W.smul_mem (D.lam + ∑ i, ν i * α i)⁻¹ hdiag
      simpa only [smul_eq_C_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hpos α).ne',
        C_1, one_mul] using h
  have hsurj : V ≤ W := by
    intro p hp
    rw [← eigenExpansion_sum b p]
    change ∑ α ∈ (eigenExpansion b p).support,
      C ((eigenExpansion b p) α) * basisMonomial b α ∈ W
    apply Submodule.sum_mem
    intro α hα
    rw [C_mul']
    apply W.smul_mem
    exact hmon (∑ i, α i) α rfl ((eigenExpansion_degree b p α hα).trans
      ((mem_restrictTotalDegree _ _ _).mp hp))
  have hmap : ∀ p ∈ V, A p ∈ V := by
    intro p hp
    exact (mem_restrictTotalDegree _ _ _).mpr ((ouLinear_degree _ _ p).trans
      ((mem_restrictTotalDegree _ _ _).mp hp))
  let f : V →ₗ[ℝ] V := A.restrict hmap
  have hf : Function.Surjective f := by
    intro p
    obtain ⟨q, hq, heq⟩ := Submodule.mem_map.mp (hsurj p.property)
    exact ⟨⟨q, hq⟩, Subtype.ext heq⟩
  have hinj : Function.Injective f := LinearMap.injective_iff_surjective.mpr hf
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    rw [← ouLinear_apply]
    exact hmap p hp
  · intro p hp q hq heq
    have h : f ⟨p, hp⟩ = f ⟨q, hq⟩ := by
      apply Subtype.ext
      change ouLinear D.lam D.S p = ouLinear D.lam D.S q
      simpa only [ouLinear_apply] using heq
    exact congrArg Subtype.val (hinj h)
  · intro p hp
    obtain ⟨q, hq⟩ := hf ⟨p, hp⟩
    have hq' := congrArg Subtype.val hq
    change ouLinear D.lam D.S q.val = p at hq'
    exact ⟨q.val, q.property, by simpa only [ouLinear_apply] using hq'⟩

private def solvedSeq (D : CorrectorData d) (I : Poly d ≃ₗ[ℝ] Poly d) (k : ℕ) :
    Poly d :=
  I (-(∑ i, C (D.e i) * pderiv i (D.P (k + 2))) -
    ∑ j : Finset.Ico 1 k,
      (∑ i, pderiv i (D.P (j.val + 2)) * pderiv i (solvedSeq D I (k - j.val)) -
        C D.lam * (∑ i, C (D.e i) * X i) *
          (∑ i, C (D.e i) * pderiv i (D.P (j.val + 2))) * solvedSeq D I (k - j.val)))
termination_by k
decreasing_by
  all_goals
    have hj := Finset.mem_Ico.mp j.property
    omega

/-- For any `CorrectorData`, the shifted operator is triangular with positive diagonal
in every orthonormal eigenbasis of the precision. It is bijective on polynomials of each
bounded total degree. Its inverse constructs a solution of the corrector recursion
that is unique at every positive index. -/
theorem ouOperator_triangular_existsUnique_correctorSeq {d : ℕ} (D : CorrectorData d) :
    (∀ (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (ν : Fin d → ℝ),
      (∀ i, D.S *ᵥ WithLp.ofLp (b i) = ν i • WithLp.ofLp (b i)) →
        (∀ α : Fin d →₀ ℕ, 0 < D.lam + ∑ i, ν i * α i) ∧
          IsOuTriangular D.lam D.S b ν) ∧
      (∀ N : ℕ, Set.BijOn (ouOperator D.lam D.S) (restrictTotalDegree (Fin d) ℝ N)
        (restrictTotalDegree (Fin d) ℝ N)) ∧
      ∃ p, IsCorrectorSeq D p ∧
        ∀ q, IsCorrectorSeq D q → ∀ k, 1 ≤ k → q k = p k := by
  classical
  constructor
  · intro b ν heig
    refine ⟨?_, ou_triangular D b ν heig⟩
    exact ou_diagonal_pos D.lam_pos (D.eigenvalues_pos b ν heig)
  · obtain ⟨O, ν, hOtO, _, hdiag, _⟩ :=
      symmetric_matrix_spectral_decomposition D.S D.posDef.isHermitian
    have hon : Orthonormal ℝ (fun i => WithLp.toLp 2 (O.col i)) := by
      rw [orthonormal_iff_ite]
      intro i j
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j i) hOtO
      simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Matrix.mul_apply, Matrix.one_apply, eq_comm] using h
    have hspan := hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)
    let b := OrthonormalBasis.mk hon hspan.ge
    have hb (i : Fin d) : WithLp.ofLp (b i) = O.col i := by
      simp only [OrthonormalBasis.coe_mk, b]
    have hSO : D.S * O = O * Matrix.diagonal ν := by
      calc
        D.S * O = O * Matrix.diagonal ν * (O.transpose * O) := by
          rw [hdiag]
          simp only [Matrix.mul_assoc]
        _ = O * Matrix.diagonal ν := by rw [hOtO, Matrix.mul_one]
    have heig : ∀ i, D.S *ᵥ WithLp.ofLp (b i) = ν i • WithLp.ofLp (b i) := by
      intro i
      rw [hb]
      ext j
      have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j i) hSO
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
        mul_comm] using h
    have hN := ou_bijOn D b ν heig
    refine ⟨hN, ?_⟩
    have hbij : Function.Bijective (ouLinear D.lam D.S) := by
      constructor
      · exact ouLinear_injective_of_bijOn D.lam D.S hN
      · intro p
        obtain ⟨q, _, hq⟩ := (hN p.totalDegree).surjOn
          ((mem_restrictTotalDegree _ _ _).mpr le_rfl)
        exact ⟨q, by simpa only [ouLinear_apply] using hq⟩
    let E := LinearEquiv.ofBijective (ouLinear D.lam D.S) hbij
    have hp : IsCorrectorSeq D (solvedSeq D E.symm) := by
      intro k _
      rw [← ouLinear_apply]
      change E (solvedSeq D E.symm k) = _
      rw [solvedSeq, LinearEquiv.apply_symm_apply]
      congr 1
      exact Finset.sum_coe_sort (Finset.Ico 1 k) (fun j : ℕ =>
        (∑ i, pderiv i (D.P (j + 2)) * pderiv i (solvedSeq D E.symm (k - j))) -
          C D.lam * (∑ i, C (D.e i) * X i) *
            (∑ i, C (D.e i) * pderiv i (D.P (j + 2))) * solvedSeq D E.symm (k - j))
    refine ⟨solvedSeq D E.symm, hp, ?_⟩
    intro q hq
    exact hp.eq_of_ouLinear_injective hq hbij.1

end EyringKramer

end
