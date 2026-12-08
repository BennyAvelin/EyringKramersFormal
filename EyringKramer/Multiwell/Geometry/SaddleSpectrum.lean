/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.HeightSaddlePrecision

import EyringKramer.Multiwell.Geometry.Landscape
import EyringKramer.Setting.HessianTests
import EyringKramer.Lib.LinearAlgebra.Spectral

/-!
# The negative Hessian eigenline, canonical axis and precision at a height saddle

The index-one condition counts characteristic roots with multiplicity. Symmetry identifies
this multiplicity with the dimension of the eigenspace, and the Morse condition excludes zero.
The root-counting and normalization arguments are adapted from
`EyringKramer.saddle_negative_eigenpair` and `EyringKramer.saddle_axis_canonical` in
`EyringKramer/Setting/SaddleSpectrum.lean`, under the project's Apache 2.0 license.
-/

public section

namespace EyringKramer.Multiwell.Geometry

open Matrix
open scoped RealInnerProductSpace

/-- A height saddle has one simple negative Hessian eigenvalue and all other roots are positive.
Its negative eigenspace is one-dimensional, including in ambient dimension one. -/
theorem height_saddle_negative_line {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) :
    let H := hessianMatrix U.U U.smooth z.val;
    H.IsHermitian ∧ ∃ lam > (0 : ℝ),
      H.charpoly.roots.filter (fun r => r < 0) = {-lam} ∧
      H.charpoly.roots.count (-lam) = 1 ∧
      (∀ μ ∈ H.charpoly.roots, μ ≠ -lam → 0 < μ) ∧
      Module.finrank ℝ (Module.End.eigenspace H.toLin' (-lam)) = 1 := by
  classical
  intro H
  have hH : H.IsHermitian := isHermitian_hessianMatrix U.U U.smooth z.val
  have hindex := common_height_index_one L z.val z.property.1 z.property.2
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hindex
  have hamem : a ∈ H.charpoly.roots ∧ a < 0 := by
    apply Multiset.mem_filter.mp
    rw [ha]
    exact Multiset.mem_singleton_self a
  have hcount : H.charpoly.roots.count a = 1 := by
    rw [← Multiset.count_filter_of_pos (p := fun r : ℝ => r < 0) hamem.2,
      ha, Multiset.count_singleton_self]
  obtain ⟨_, _, _, _, _, _, _, hmult, _⟩ :=
    symmetric_matrix_spectral_decomposition H hH
  refine ⟨hH, -a, neg_pos.mpr hamem.2, ?_⟩
  simp only [neg_neg]
  refine ⟨ha, hcount, ?_, ?_⟩
  swap
  · rw [neg_neg]
    exact (hmult a).trans hcount
  intro μ hμ hne
  have hnonneg : 0 ≤ μ := by
    by_contra! hneg
    have hmem : μ ∈ H.charpoly.roots.filter (fun r => r < 0) :=
      Multiset.mem_filter.mpr ⟨hμ, hneg⟩
    rw [ha] at hmem
    exact hne (Multiset.mem_singleton.mp hmem)
  have hzero : μ ≠ 0 := by
    intro hμzero
    have hroot := (Polynomial.mem_roots H.charpoly_monic.ne_zero).mp hμ
    have hdet := (potential_assumptions U).2.2.2.2 z.val z.property.1
    apply hdet
    rw [Matrix.det_eq_sign_charpoly_coeff, Polynomial.coeff_zero_eq_eval_zero]
    rw [hμzero] at hroot
    rw [hroot.eq_zero, mul_zero]
  exact lt_of_le_of_ne hnonneg (Ne.symm hzero)

/-- The negative projector at a height saddle is the outer product of a unit eigenvector. -/
private theorem height_saddle_proj_eigenvector {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (z : HeightSaddle L) :
    let H := hessianMatrix U.U U.smooth z.val
    ∃ lam > 0, ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧
      H *ᵥ WithLp.ofLp e = (-lam) • WithLp.ofLp e ∧
      Module.finrank ℝ (Module.End.eigenspace H.toLin' (-lam)) = 1 ∧
      z.proj = vecMulVec (WithLp.ofLp e) (WithLp.ofLp e) := by
  classical
  intro H
  obtain ⟨hH, lam, hlam, hneg, _, _, hdim⟩ := height_saddle_negative_line z
  obtain ⟨O, ν, hOtO, _, hdiag, hcfc, hroots, _, _⟩ :=
    symmetric_matrix_spectral_decomposition H hH
  change H.charpoly.roots.filter (fun r => r < 0) = {-lam} at hneg
  rw [hroots, Multiset.filter_map] at hneg
  obtain ⟨j, hj, hjν⟩ := Multiset.map_eq_singleton.mp hneg
  change Finset.univ.val.filter (fun i => ν i < 0) = {j} at hj
  let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Oᵀ j)
  have he1 : ‖e‖ = 1 := by
    have h := congrFun (congrFun hOtO j) j
    rw [Matrix.one_apply_eq, Matrix.mul_apply] at h
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.real_norm_sq_eq]
    simpa only [e, WithLp.ofLp_toLp, Matrix.transpose_apply, sq] using h
  have heig : H *ᵥ WithLp.ofLp e = (-lam) • WithLp.ofLp e := by
    have hHO : H * O = O * Matrix.diagonal ν := by rw [hdiag, Matrix.mul_assoc, hOtO, mul_one]
    change H *ᵥ (Oᵀ j) = (-lam) • (Oᵀ j)
    rw [show Oᵀ j = O *ᵥ Pi.single j 1 by rw [Matrix.mulVec_single_one]; rfl,
      Matrix.mulVec_mulVec, hHO, ← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, hjν]
    change O *ᵥ Pi.single j ((-lam) • (1 : ℝ)) = _
    rw [Pi.single_smul', Matrix.mulVec_smul]
  refine ⟨lam, hlam, e, he1, heig, hdim, ?_⟩
  have hindicator : (fun r : ℝ => if r < 0 then (1 : ℝ) else 0) ∘ ν = Pi.single j 1 := by
    funext i
    have hi : ν i < 0 ↔ i = j := by
      have h := Multiset.mem_filter (a := i) (p := fun i => ν i < 0)
        (s := (Finset.univ : Finset (Fin d)).val)
      rw [hj, Multiset.mem_singleton] at h
      simpa only [Finset.mem_val, Finset.mem_univ, true_and] using h.symm
    simp only [Function.comp_apply, hi, Pi.single_apply]
  change cfc (fun r : ℝ => if r < 0 then (1 : ℝ) else 0) H = _
  rw [hcfc, hindicator, Matrix.diagonal_single, Matrix.single_eq_single_vecMulVec_single,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose,
    Matrix.mulVec_single_one]
  rfl

/-- The canonical axis uses the least index maximizing the projector diagonal. -/
private theorem exists_height_saddle_axis_index {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (z : HeightSaddle L) :
    ∃ k : Fin d, (∀ i, z.proj i i ≤ z.proj k k) ∧
      (∀ i < k, z.proj i i < z.proj k k) ∧
      z.axis = (Real.sqrt (z.proj k k))⁻¹ • WithLp.toLp 2 (z.proj *ᵥ Pi.single k 1) := by
  classical
  let diagonalEntry : Fin d → ℝ := fun i => z.proj i i
  have hd : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, U.dim_pos⟩, Finset.mem_univ _⟩
  let maxEntry := Finset.univ.sup' hd diagonalEntry
  let maximizers := Finset.univ.filter fun i => diagonalEntry i = maxEntry
  have hnonempty : maximizers.Nonempty := by
    obtain ⟨j, hj, hjmax⟩ := Finset.exists_mem_eq_sup' hd diagonalEntry
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjmax.symm⟩⟩
  let k := maximizers.min' hnonempty
  have hk : diagonalEntry k = maxEntry :=
    (Finset.mem_filter.mp (Finset.min'_mem maximizers hnonempty)).2
  have hmax (i : Fin d) : diagonalEntry i ≤ diagonalEntry k := by
    rw [hk]
    exact Finset.le_sup' diagonalEntry (Finset.mem_univ i)
  refine ⟨k, hmax, ?_, rfl⟩
  intro i hi
  refine (hmax i).lt_of_ne fun heq => ?_
  have himem : i ∈ maximizers := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hk⟩
  exact (not_le_of_gt hi) (Finset.min'_le maximizers i himem)

/-- The canonical axis is a unit negative eigenvector, unique up to sign. Its outer product
is the rank-one negative spectral projector, and its first largest absolute coordinate
is positive. -/
theorem height_saddle_canonical_axis {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) :
    0 < z.lam ∧ ‖z.axis‖ = 1 ∧
    hessianMatrix U.U U.smooth z.val *ᵥ WithLp.ofLp z.axis = (-z.lam) • WithLp.ofLp z.axis ∧
    Module.finrank ℝ (LinearMap.range z.proj.toLin') = 1 ∧
    z.proj = vecMulVec (WithLp.ofLp z.axis) (WithLp.ofLp z.axis) ∧
    (∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      hessianMatrix U.U U.smooth z.val *ᵥ WithLp.ofLp v = (-z.lam) • WithLp.ofLp v →
      v = z.axis ∨ v = -z.axis) ∧
    ∃ k : Fin d, 0 < z.axis k ∧ (∀ i, |z.axis i| ≤ z.axis k) ∧
      ∀ i < k, |z.axis i| < z.axis k := by
  classical
  let H := hessianMatrix U.U U.smooth z.val
  obtain ⟨lam, hlam, e, he1, heig, hdim, hproj⟩ := height_saddle_proj_eigenvector z
  obtain ⟨k, hmax, hfirst, haxis⟩ := exists_height_saddle_axis_index z
  have hdiag (i : Fin d) : z.proj i i = e i ^ 2 := by
    rw [hproj, Matrix.vecMulVec_apply, sq]
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (he1.trans_ne one_ne_zero)
  have hkpos : 0 < z.proj k k := by
    by_contra! h
    apply he0
    apply PiLp.ext
    intro i
    change e i = 0
    exact sq_eq_zero_iff.mp (le_antisymm (hdiag i ▸ (hmax i).trans h) (sq_nonneg _))
  have hsqrt : Real.sqrt (z.proj k k) = |e k| := by
    rw [hdiag, sq, Real.sqrt_mul_self_eq_abs]
  have hsqrtpos : 0 < Real.sqrt (z.proj k k) := Real.sqrt_pos.2 hkpos
  let c : ℝ := (Real.sqrt (z.proj k k))⁻¹ * e k
  have hc : |c| = 1 := by
    have habs : 0 < |e k| := hsqrt ▸ hsqrtpos
    dsimp only [c]
    rw [hsqrt, abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ habs.ne']
  have hsign : z.axis = c • e := by
    apply PiLp.ext
    intro i
    have hcol : (z.proj *ᵥ Pi.single k 1) i = e i * e k := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
      exact congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i k) hproj
    rw [haxis]
    change (Real.sqrt (z.proj k k))⁻¹ * (z.proj *ᵥ Pi.single k 1) i = c * e i
    dsimp only [c]
    rw [hcol, mul_comm (e i) (e k), ← mul_assoc]
  have hn : ‖z.axis‖ = 1 := by
    rw [hsign, norm_smul, Real.norm_eq_abs, hc, he1, one_mul]
  have haxispos : 0 < z.axis k := by
    rw [hsign]
    change 0 < c * e k
    dsimp only [c]
    rw [mul_assoc, ← sq, ← hdiag]
    exact mul_pos (inv_pos.mpr hsqrtpos) hkpos
  have haxis_eig : H *ᵥ WithLp.ofLp z.axis = (-lam) • WithLp.ofLp z.axis := by
    rw [hsign, WithLp.ofLp_smul, Matrix.mulVec_smul, heig, smul_comm c (-lam)]
  have hdot : WithLp.ofLp z.axis ⬝ᵥ WithLp.ofLp z.axis = 1 := by
    simpa only [dotProduct, sq, hn, one_mul] using (EuclideanSpace.real_norm_sq_eq z.axis).symm
  have hlam_eq : z.lam = lam := by
    change -(WithLp.ofLp z.axis ⬝ᵥ H *ᵥ WithLp.ofLp z.axis) = lam
    rw [haxis_eig, dotProduct_smul, hdot, smul_eq_mul, mul_one, neg_neg]
  have haxisproj : z.proj = vecMulVec (WithLp.ofLp z.axis) (WithLp.ofLp z.axis) := by
    have hcc : c * c = 1 := by rw [← abs_mul_abs_self, hc, one_mul]
    rw [hproj, hsign, WithLp.ofLp_smul]
    ext i j
    simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_mul_mul_comm, hcc, one_mul]
  have haxis0 : WithLp.ofLp z.axis ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).not.mpr (norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero))
  have hrange : LinearMap.range z.proj.toLin' = Submodule.span ℝ {WithLp.ofLp z.axis} := by
    rw [haxisproj]
    ext x
    simp only [LinearMap.mem_range, Matrix.toLin'_apply, Matrix.vecMulVec_mulVec,
      op_smul_eq_smul, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨_, hy⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a • WithLp.ofLp z.axis, by rw [dotProduct_smul, hdot, smul_eq_mul, mul_one]⟩
  have haxisdiag (i : Fin d) : |z.axis i| ^ 2 = z.proj i i := by
    rw [sq_abs, haxisproj, Matrix.vecMulVec_apply, sq]
  refine ⟨hlam_eq.symm ▸ hlam, hn, hlam_eq.symm ▸ haxis_eig, ?_, haxisproj, ?_,
    k, haxispos, ?_, ?_⟩
  · rw [hrange, finrank_span_singleton haxis0]
  · intro v hvnorm hvig
    rw [hlam_eq] at hvig
    have hmem : WithLp.ofLp v ∈ Module.End.eigenspace H.toLin' (-lam) :=
      Module.End.mem_eigenspace_iff.mpr hvig
    have haxis_mem : WithLp.ofLp z.axis ∈ Module.End.eigenspace H.toLin' (-lam) :=
      Module.End.mem_eigenspace_iff.mpr haxis_eig
    rw [eq_span_singleton_of_mem_of_finrank_eq_one hdim haxis_mem haxis0] at hmem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have hv : a • z.axis = v := (WithLp.ofLp_injective 2) ha
    have habs : |a| = 1 := by
      rw [← hv, norm_smul, Real.norm_eq_abs, hn, mul_one] at hvnorm
      exact hvnorm
    rcases (abs_eq zero_le_one).mp habs with h | h
    · left
      simpa only [h, one_smul] using hv.symm
    · right
      simpa only [h, neg_smul, one_smul] using hv.symm
  · intro i
    rw [← abs_of_pos haxispos, ← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _),
      haxisdiag i, haxisdiag k]
    exact hmax i
  · intro i hi
    rw [← abs_of_pos haxispos, ← sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _),
      haxisdiag i, haxisdiag k]
    exact hfirst i hi

private theorem height_saddle_neg_lam_mem_roots {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} (z : HeightSaddle L) (hlam : 0 < z.lam) (hnorm : ‖z.axis‖ = 1)
    (heig : hessianMatrix U.U U.smooth z.val *ᵥ WithLp.ofLp z.axis =
      (-z.lam) • WithLp.ofLp z.axis) :
    -z.lam ∈ (hessianMatrix U.U U.smooth z.val).charpoly.roots.filter (fun r => r < 0) := by
  let H := hessianMatrix U.U U.smooth z.val
  have he0 : WithLp.ofLp z.axis ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).not.mpr (norm_ne_zero_iff.mp (hnorm.trans_ne one_ne_zero))
  have hroot : H.charpoly.IsRoot (-z.lam) := by
    rw [← Matrix.charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact Module.End.hasEigenvalue_of_hasEigenvector
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr heig, he0⟩)
  exact Multiset.mem_filter.mpr
    ⟨(Polynomial.mem_roots H.charpoly_monic.ne_zero).mpr hroot, neg_lt_zero.mpr hlam⟩

/-- The reflected Hessian is positive definite, acts by `z.lam` on the canonical axis,
and agrees with the Hessian on its orthogonal complement. -/
theorem height_saddle_precision_posDef {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) :
    z.precision.PosDef ∧ z.precision *ᵥ WithLp.ofLp z.axis = z.lam • WithLp.ofLp z.axis ∧
      ∀ y : EuclideanSpace ℝ (Fin d), ⟪y, z.axis⟫ = 0 →
        z.precision *ᵥ WithLp.ofLp y = hessianMatrix U.U U.smooth z.val *ᵥ WithLp.ofLp y := by
  classical
  let H := hessianMatrix U.U U.smooth z.val
  let e := WithLp.ofLp z.axis
  obtain ⟨hlam, hnorm, heig, _, hproj, _⟩ := height_saddle_canonical_axis z
  have hee : e ⬝ᵥ e = 1 := by
    simpa only [e, dotProduct, sq, hnorm, one_mul] using
      (EuclideanSpace.real_norm_sq_eq z.axis).symm
  have hprecision : z.precision = H + (2 * z.lam) • vecMulVec e e := rfl
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨hH, lam, hlam', hneg, _, hstable, _⟩ := height_saddle_negative_line z
    change H.charpoly.roots.filter (fun r => r < 0) = {-lam} at hneg
    have haxisRoot := height_saddle_neg_lam_mem_roots z hlam hnorm heig
    rw [hneg, Multiset.mem_singleton] at haxisRoot
    obtain ⟨O, ν, _, hOOt, hdiag, hcfc, hroots, _, _⟩ :=
      symmetric_matrix_spectral_decomposition H hH
    let indicator : ℝ → ℝ := fun r => if r < 0 then 1 else 0
    have hP : z.proj = cfc indicator H := rfl
    -- In the Hessian eigenbasis the update changes only the unstable diagonal entry.
    have hdiagPrecision : z.precision =
        O * diagonal (ν + (2 * z.lam) • (indicator ∘ ν)) * Oᵀ := by
      have hsum : diagonal (ν + (2 * z.lam) • (indicator ∘ ν)) =
          diagonal ν + (2 * z.lam) • diagonal (indicator ∘ ν) := by
        rw [← diagonal_smul]
        exact (diagonal_add ν _).symm
      rw [hprecision, ← hproj, hP, hcfc, hdiag, hsum, Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul]
    have hO : IsUnit O := isUnit_iff_exists_inv.mpr ⟨Oᵀ, hOOt⟩
    rw [hdiagPrecision, ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose,
      hO.posDef_star_right_conjugate_iff, posDef_diagonal_iff]
    intro i
    have hν : ν i ∈ H.charpoly.roots := by
      rw [hroots]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
    by_cases hi : ν i < 0
    · have hroot : ν i ∈ H.charpoly.roots.filter (fun r => r < 0) :=
        Multiset.mem_filter.mpr ⟨hν, hi⟩
      rw [hneg, Multiset.mem_singleton] at hroot
      have hflip : ν i = -z.lam := hroot.trans haxisRoot.symm
      simpa only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, indicator,
        ite_eq_left (neg_lt_zero.mpr hlam),
        smul_eq_mul, mul_one, hflip, show -z.lam + 2 * z.lam = z.lam by ring] using hlam
    · have hνne : ν i ≠ -lam := by
        intro heq
        exact hi (heq ▸ neg_lt_zero.mpr hlam')
      simpa only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, indicator, ite_eq_right hi,
        smul_eq_mul, mul_zero, add_zero] using hstable (ν i) hν hνne
  · rw [hprecision, add_mulVec, smul_mulVec, vecMulVec_mulVec, hee, op_smul_eq_smul, one_smul,
      heig, ← add_smul, show -z.lam + 2 * z.lam = z.lam by ring]
  · intro y hy
    have hey : e ⬝ᵥ WithLp.ofLp y = 0 := by
      simpa only [e, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
        using hy
    change z.precision *ᵥ WithLp.ofLp y = H *ᵥ WithLp.ofLp y
    rw [hprecision, add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hey,
      zero_smul, smul_zero, add_zero]

/-- The canonical spectral data at a height saddle, including the positive reflected
Hessian and the least-index maximal-positive-coordinate normalization. -/
theorem height_saddle_axis_spec {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) :
    0 < z.lam ∧ ‖z.axis‖ = 1 ∧
    hessianMatrix U.U U.smooth z.val *ᵥ WithLp.ofLp z.axis = (-z.lam) • WithLp.ofLp z.axis ∧
    (hessianMatrix U.U U.smooth z.val).charpoly.roots.filter (fun r => r < 0) = {-z.lam} ∧
    (∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
      hessianMatrix U.U U.smooth z.val *ᵥ WithLp.ofLp v = (-z.lam) • WithLp.ofLp v →
        v = z.axis ∨ v = -z.axis) ∧
    z.proj = vecMulVec (WithLp.ofLp z.axis) (WithLp.ofLp z.axis) ∧
    z.precision.PosDef ∧
    ∃ k : Fin d, 0 < z.axis k ∧
      (∀ i, |z.axis i| ≤ z.axis k) ∧ (∀ i < k, |z.axis i| < z.axis k) := by
  classical
  obtain ⟨hlam, hnorm, heig, _, hproj, huniq, hcanonical⟩ := height_saddle_canonical_axis z
  obtain ⟨_, lam, _, hneg, _⟩ := height_saddle_negative_line z
  let H := hessianMatrix U.U U.smooth z.val
  have hmem := height_saddle_neg_lam_mem_roots z hlam hnorm heig
  change H.charpoly.roots.filter (fun r => r < 0) = {-lam} at hneg
  rw [hneg, Multiset.mem_singleton] at hmem
  refine ⟨hlam, hnorm, heig, ?_, huniq, hproj,
    (height_saddle_precision_posDef z).1, hcanonical⟩
  rw [hmem]
  exact hneg

end EyringKramer.Multiwell.Geometry
