/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleGeometry
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers

import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels
import EyringKramer.Setting.HessianTests
import EyringKramer.Lib.LinearAlgebra.Spectral

/-! # The negative spectral projector and canonical axis at an index-one point

The root count selects one column of a real orthogonal spectral decomposition. The
functional calculus projector is its outer product. The projector and axis proofs adapt
the height-saddle arguments in `EyringKramer/Multiwell/Geometry/SaddleSpectrum.lean`,
under the project's Apache 2.0 license.
-/

public section

namespace EyringKramer.Multiwell.Hierarchy

open Matrix

/-- A single negative spectral column describes the Hessian and its rank-one projector. -/
theorem negative_spectral_projector_spec {d : ℕ} {U : MorsePotential d}
    (z : IndexOnePoint U) :
    let H := hessianMatrix U.U U.smooth z.val
    let P := cfc (fun x : ℝ => if x < 0 then (1 : ℝ) else 0) H
    ∃ (O : Matrix (Fin d) (Fin d) ℝ) (ν : Fin d → ℝ) (k : Fin d),
      O.transpose * O = 1 ∧ O * O.transpose = 1 ∧
      H = O * Matrix.diagonal ν * O.transpose ∧
      H.charpoly.roots = Finset.univ.val.map ν ∧ ν k < 0 ∧
      (∀ i ≠ k, 0 < ν i) ∧
      P = Matrix.vecMulVec (fun i => O i k) (fun i => O i k) ∧
      P.transpose = P ∧ P * P = P ∧
      Module.finrank ℝ (LinearMap.range P.toLin') = 1 ∧
      P.trace = 1 ∧ ∀ i, 0 ≤ P i i := by
  classical
  intro H P
  have hH : H.IsHermitian := isHermitian_hessianMatrix U.U U.smooth z.val
  obtain ⟨O, ν, hOtO, hOOt, hdiag, hcfc, hroots, _, _⟩ :=
    symmetric_matrix_spectral_decomposition H hH
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp z.property.2
  change H.charpoly.roots.filter (fun r => r < 0) = {a} at ha
  have haneg : a < 0 := by
    have hamem : a ∈ H.charpoly.roots.filter (fun r => r < 0) := by
      rw [ha]
      exact Multiset.mem_singleton_self a
    exact (Multiset.mem_filter.mp hamem).2
  have hindices := ha
  rw [hroots, Multiset.filter_map] at hindices
  obtain ⟨k, hk, hνk⟩ := Multiset.map_eq_singleton.mp hindices
  change Finset.univ.val.filter (fun i => ν i < 0) = {k} at hk
  have hnegative (i : Fin d) : ν i < 0 ↔ i = k := by
    have hi := Multiset.mem_filter (a := i) (p := fun i => ν i < 0)
      (s := (Finset.univ : Finset (Fin d)).val)
    rw [hk, Multiset.mem_singleton] at hi
    simpa only [Finset.mem_val, Finset.mem_univ, true_and] using hi.symm
  have hpositive (i : Fin d) (hi : i ≠ k) : 0 < ν i := by
    have hnonneg : 0 ≤ ν i := le_of_not_gt (fun h => hi ((hnegative i).mp h))
    have hzero : ν i ≠ 0 := by
      intro hz
      have hmem : ν i ∈ H.charpoly.roots := by
        rw [hroots]
        exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩
      have hroot := (Polynomial.mem_roots H.charpoly_monic.ne_zero).mp hmem
      have hdet := (standing_potential_and_noise U).2.2.1 z.val z.property.1
      apply hdet
      rw [Matrix.det_eq_sign_charpoly_coeff, Polynomial.coeff_zero_eq_eval_zero]
      rw [hz] at hroot
      rw [hroot.eq_zero, mul_zero]
    exact lt_of_le_of_ne hnonneg (Ne.symm hzero)
  have hindicator : (fun r : ℝ => if r < 0 then (1 : ℝ) else 0) ∘ ν =
      Pi.single k 1 := by
    funext i
    simp only [Function.comp_apply, hnegative i, Pi.single_apply]
  let e : Fin d → ℝ := fun i => O i k
  have hproj : P = vecMulVec e e := by
    change cfc (fun r : ℝ => if r < 0 then (1 : ℝ) else 0) H = _
    rw [hcfc, hindicator, Matrix.diagonal_single, Matrix.single_eq_single_vecMulVec_single,
      Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose,
      Matrix.mulVec_single_one]
    rfl
  have hdot : e ⬝ᵥ e = 1 := by
    have h := congrFun (congrFun hOtO k) k
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, dotProduct,
      e] using h
  have he : e ≠ 0 := by
    intro hezero
    rw [hezero, dotProduct_zero] at hdot
    exact zero_ne_one hdot
  have hrange : LinearMap.range P.toLin' = Submodule.span ℝ {e} := by
    rw [hproj]
    ext x
    simp only [LinearMap.mem_range, Matrix.toLin'_apply, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨_, hy⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b • e, by rw [dotProduct_smul, hdot, smul_eq_mul, mul_one]⟩
  refine ⟨O, ν, k, hOtO, hOOt, hdiag, hroots, hνk ▸ haneg, hpositive,
    hproj, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hproj, Matrix.transpose_vecMulVec]
  · rw [hproj, Matrix.vecMulVec_mul_vecMulVec, hdot, one_smul]
  · rw [hrange, finrank_span_singleton he]
  · rw [hproj, Matrix.trace_vecMulVec, hdot]
  · intro i
    rw [hproj, Matrix.vecMulVec_apply]
    exact mul_self_nonneg (e i)

/-- The least index with maximal projector diagonal selects the signed unit negative axis. -/
theorem saddle_axis_normalization {d : ℕ} {U : MorsePotential d} (z : IndexOnePoint U) :
    let H := hessianMatrix U.U U.smooth z.val
    let P := cfc (fun x : ℝ => if x < 0 then (1 : ℝ) else 0) H
    let e := (saddleGeometry z).1
    let lam := (saddleGeometry z).2.1
    ∃ k : Fin d, (∀ i, P i i ≤ P k k) ∧ (∀ i < k, P i i < P k k) ∧ 0 < P k k ∧
      ‖(WithLp.toLp 2 (P *ᵥ Pi.single k 1) : Spectral.Point d)‖ ^ 2 = P k k ∧
      e = (Real.sqrt (P k k))⁻¹ • WithLp.toLp 2 (P *ᵥ Pi.single k 1) ∧
      ‖e‖ = 1 ∧ 0 < e k ∧ 0 < lam ∧ H *ᵥ WithLp.ofLp e = (-lam) • WithLp.ofLp e := by
  classical
  intro H P e lam
  obtain ⟨O, ν, j, hOtO, _, hdiag, _, hjneg, _, hproj, htrans, hidem, _, htrace, _⟩ :=
    negative_spectral_projector_spec z
  change H = O * Matrix.diagonal ν * O.transpose at hdiag
  change P = Matrix.vecMulVec (O.col j) (O.col j) at hproj
  let diagonalEntry : Fin d → ℝ := fun i => P i i
  have hd : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, U.dim_pos⟩, Finset.mem_univ _⟩
  let maxEntry := Finset.univ.sup' hd diagonalEntry
  let maximizers := Finset.univ.filter fun i => diagonalEntry i = maxEntry
  have hnonempty : maximizers.Nonempty := by
    obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup' hd diagonalEntry
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, hmax.symm⟩⟩
  let k := maximizers.min' hnonempty
  have hk : diagonalEntry k = maxEntry :=
    (Finset.mem_filter.mp (Finset.min'_mem maximizers hnonempty)).2
  have hmax (i : Fin d) : P i i ≤ P k k := by
    change diagonalEntry i ≤ diagonalEntry k
    rw [hk]
    exact Finset.le_sup' diagonalEntry (Finset.mem_univ i)
  have hfirst (i : Fin d) (hi : i < k) : P i i < P k k := by
    refine (hmax i).lt_of_ne fun heq => ?_
    have himem : i ∈ maximizers := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq.trans hk⟩
    exact (not_le_of_gt hi) (Finset.min'_le maximizers i himem)
  have hkpos : 0 < P k k := by
    by_contra! h
    have hnonpos : P.trace ≤ 0 := Finset.sum_nonpos fun i _ => (hmax i).trans h
    rw [htrace] at hnonpos
    exact (not_le_of_gt zero_lt_one) hnonpos
  let b : Fin d → ℝ := Pi.single k 1
  have hcol : (P *ᵥ b) k = P k k := by
    simp only [b, Matrix.mulVec_single_one, Matrix.col_apply]
  have hnormSq : ‖(WithLp.toLp 2 (P *ᵥ b) : Spectral.Point d)‖ ^ 2 = P k k := by
    calc
      _ = (P *ᵥ b) ⬝ᵥ (P *ᵥ b) := by
        rw [EuclideanSpace.real_norm_sq_eq, WithLp.ofLp_toLp]
        simp only [dotProduct, sq]
      _ = b ⬝ᵥ P.transpose *ᵥ (P *ᵥ b) := (Matrix.dotProduct_transpose_mulVec P b _).symm
      _ = P k k := by
        rw [htrans, Matrix.mulVec_mulVec, hidem]
        change Pi.single k 1 ⬝ᵥ (P *ᵥ b) = _
        rw [single_one_dotProduct, hcol]
  have he : e = (Real.sqrt (P k k))⁻¹ • WithLp.toLp 2 (P *ᵥ b) := rfl
  have hsqrt : 0 < Real.sqrt (P k k) := Real.sqrt_pos.mpr hkpos
  have hn : ‖e‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg e) zero_le_one, one_pow, he, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hsqrt), mul_pow, hnormSq, inv_pow, Real.sq_sqrt hkpos.le,
      inv_mul_cancel₀ hkpos.ne']
  have hepos : 0 < e k := by
    rw [he]
    change 0 < (Real.sqrt (P k k))⁻¹ * (P *ᵥ b) k
    rw [hcol]
    exact mul_pos (inv_pos.mpr hsqrt) hkpos
  let u : Fin d → ℝ := O *ᵥ Pi.single j 1
  have hu : H *ᵥ u = ν j • u := by
    have hHO : H * O = O * Matrix.diagonal ν := by rw [hdiag, Matrix.mul_assoc, hOtO, mul_one]
    change H *ᵥ (O *ᵥ Pi.single j 1) = ν j • (O *ᵥ Pi.single j 1)
    rw [Matrix.mulVec_mulVec, hHO, ← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single]
    change O *ᵥ Pi.single j (ν j • (1 : ℝ)) = _
    rw [Pi.single_smul', Matrix.mulVec_smul]
  have hP : P = Matrix.vecMulVec u u := by
    simpa only [u, Matrix.mulVec_single_one] using hproj
  have hHP : H * P = ν j • P := by
    rw [hP, Matrix.mul_vecMulVec, hu, Matrix.smul_vecMulVec]
  have heig : H *ᵥ WithLp.ofLp e = ν j • WithLp.ofLp e := by
    rw [he, WithLp.ofLp_smul, WithLp.ofLp_toLp, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
      hHP, Matrix.smul_mulVec, smul_comm (Real.sqrt (P k k))⁻¹ (ν j)]
  have hdot : WithLp.ofLp e ⬝ᵥ WithLp.ofLp e = 1 := by
    simpa only [dotProduct, sq, hn, one_mul] using (EuclideanSpace.real_norm_sq_eq e).symm
  have hlam : lam = -ν j := by
    change -(WithLp.ofLp e ⬝ᵥ H *ᵥ WithLp.ofLp e) = _
    rw [heig, dotProduct_smul, hdot, smul_eq_mul, mul_one]
  refine ⟨k, hmax, hfirst, hkpos, hnormSq, he, hn, hepos, ?_, ?_⟩
  · rw [hlam]
    exact neg_pos.mpr hjneg
  · rw [hlam, neg_neg]
    exact heig

open scoped MatrixOrder in
/-- The canonical unit unstable axis and reflected Hessian at any index-one point. -/
theorem saddle_geometry_spec {d : ℕ} {U : MorsePotential d} (z : IndexOnePoint U) :
    let H := hessianMatrix U.U U.smooth z.val
    let e := (saddleGeometry z).1
    let lam := (saddleGeometry z).2.1
    let B := (saddleGeometry z).2.2
    ‖e‖ = 1 ∧ 0 < lam ∧ H *ᵥ WithLp.ofLp e = (-lam) • WithLp.ofLp e ∧
      B *ᵥ WithLp.ofLp e = lam • WithLp.ofLp e ∧
      (∀ v : Spectral.Point d, inner ℝ e v = 0 →
        B *ᵥ WithLp.ofLp v = H *ᵥ WithLp.ofLp v) ∧
      B.PosDef ∧ B = cfc (fun x : ℝ => |x|) H := by
  classical
  intro H e lam B
  let P := cfc (fun x : ℝ => if x < 0 then (1 : ℝ) else 0) H
  obtain ⟨k, _, _, _, _, he, hn, _, hlam, heig⟩ := saddle_axis_normalization z
  change e = (Real.sqrt (P k k))⁻¹ • WithLp.toLp 2 (P *ᵥ Pi.single k 1) at he
  change ‖e‖ = 1 at hn
  have hee : WithLp.ofLp e ⬝ᵥ WithLp.ofLp e = 1 := by
    simpa only [dotProduct, sq, hn, one_mul] using (EuclideanSpace.real_norm_sq_eq e).symm
  obtain ⟨O, ν, j, hOtO, _, _, hroots, hjneg, hpositive, hproj, _, _, _, _, _⟩ :=
    negative_spectral_projector_spec z
  let u : Fin d → ℝ := fun i => O i j
  change P = vecMulVec u u at hproj
  have huu : u ⬝ᵥ u = 1 := by
    have h := congrFun (congrFun hOtO j) j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, dotProduct,
      u] using h
  let c : ℝ := (Real.sqrt (P k k))⁻¹ * u k
  have hscale : WithLp.ofLp e = c • u := by
    rw [he, WithLp.ofLp_smul, WithLp.ofLp_toLp, hproj, Matrix.vecMulVec_mulVec]
    simp only [op_smul_eq_smul, dotProduct_single, mul_one, smul_smul, c]
    rw [← hproj]
  have hcc : c * c = 1 := by
    simpa only [hscale, smul_dotProduct, dotProduct_smul, huu, smul_eq_mul, mul_one]
      using hee
  have haxisproj : P = vecMulVec (WithLp.ofLp e) (WithLp.ofLp e) := by
    rw [hproj, hscale]
    ext i l
    simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_mul_mul_comm, hcc, one_mul]
  have he0 : WithLp.ofLp e ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).not.mpr (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hroot : H.charpoly.IsRoot (-lam) := by
    rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr heig, he0⟩)
  have hmem : -lam ∈ H.charpoly.roots :=
    (Polynomial.mem_roots H.charpoly_monic.ne_zero).mpr hroot
  have hjlam : ν j = -lam := by
    rw [hroots] at hmem
    obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hmem
    have hij : i = j := by
      by_contra hij
      have hipos := hpositive i hij
      rw [hi] at hipos
      exact (not_lt_of_ge (neg_nonpos.mpr hlam.le)) hipos
    simpa only [hij] using hi
  have hspectrum (r : ℝ) (hr : r ∈ H.charpoly.roots) :
      (r < 0 → r = -lam) ∧ r ≠ 0 := by
    rw [hroots] at hr
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hr
    by_cases hi : i = j
    · rw [hi, hjlam]
      exact ⟨fun _ => rfl, neg_ne_zero.mpr hlam.ne'⟩
    · exact ⟨fun h => (not_lt_of_ge (hpositive i hi).le h).elim, (hpositive i hi).ne'⟩
  have hB : B = H + (2 * lam) • vecMulVec (WithLp.ofLp e) (WithLp.ofLp e) := rfl
  have hH : IsSelfAdjoint H := (isHermitian_hessianMatrix U.U U.smooth z.val).isSelfAdjoint
  have hspec (r : ℝ) (hr : r ∈ spectrum ℝ H) :
      (r < 0 → r = -lam) ∧ r ≠ 0 :=
    hspectrum r ((Polynomial.mem_roots H.charpoly_monic.ne_zero).mpr
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hr))
  let indicator : ℝ → ℝ := fun r => if r < 0 then 1 else 0
  have hcont : ContinuousOn indicator (spectrum ℝ H) :=
    (Set.toFinite (spectrum ℝ H)).continuousOn _
  have habs : B = cfc (fun x : ℝ => |x|) H := by
    rw [hB, ← haxisproj]
    change H + (2 * lam) • cfc indicator H = _
    calc
      H + (2 * lam) • cfc indicator H = cfc id H + (2 * lam) • cfc indicator H := by
        rw [cfc_id ℝ H hH]
      _ = cfc (fun r => r + (2 * lam) * indicator r) H := by
        rw [← cfc_const_mul _ _ _ hcont]
        exact (cfc_add H id _ continuous_id.continuousOn (continuousOn_const.mul hcont)).symm
      _ = cfc (fun r : ℝ => |r|) H := by
        apply cfc_congr
        intro r hr
        by_cases h : r < 0
        · simp only [indicator, ite_eq_left h, mul_one, abs_of_neg h]
          rw [(hspec r hr).1 h]
          ring
        · simp [indicator, h, abs_of_nonneg (le_of_not_gt h)]
  refine ⟨hn, hlam, heig, ?_, ?_, ?_, ?_⟩
  · rw [hB, add_mulVec, smul_mulVec, vecMulVec_mulVec, hee, op_smul_eq_smul,
      one_smul, heig, ← add_smul, show -lam + 2 * lam = lam by ring]
  · intro v hv
    have hev : WithLp.ofLp e ⬝ᵥ WithLp.ofLp v = 0 := by
      simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        using hv
    rw [hB, add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hev,
      zero_smul, smul_zero, add_zero]
  · rw [habs, ← Matrix.isStrictlyPositive_iff_posDef]
    exact (cfc_isStrictlyPositive_iff _ _ continuous_abs.continuousOn hH).mpr
      (fun r hr => abs_pos.mpr (hspec r hr).2)
  · exact habs

end EyringKramer.Multiwell.Hierarchy
