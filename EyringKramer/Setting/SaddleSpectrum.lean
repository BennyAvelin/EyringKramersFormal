/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Setting.Assumptions
public import EyringKramer.Setting.HessianTests
public import EyringKramer.Lib.LinearAlgebra.Spectral
public import EyringKramer.Frozen.Defs.SaddleLam

/-!
# The negative eigenpair at the saddle

The index-one condition on an `EKPotential` counts negative characteristic roots with
multiplicity. Hessian symmetry identifies this multiplicity with the dimension of the
negative eigenspace, giving a simple negative eigenvalue and allowing a canonical choice
of its unit eigenvector.
-/

public section

namespace EyringKramer

open Matrix

/-- The saddle Hessian of an `EKPotential` has a single negative characteristic root
of multiplicity one. Its eigenspace is one-dimensional and its unit eigenvectors differ
only by sign. Every other characteristic root is positive. -/
theorem saddle_negative_eigenpair {d : ℕ} (V : EKPotential d) :
    let H := hessianMatrix V.U V.isEKPotential.smooth V.z
    ∃ lam > 0, ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧
      H *ᵥ WithLp.ofLp e = (-lam) • WithLp.ofLp e ∧
      H.charpoly.roots.filter (fun r => r < 0) = {-lam} ∧
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin H) (-lam)) = 1 ∧
      (∀ μ ∈ H.charpoly.roots, μ = -lam ∨ 0 < μ) ∧
      (∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 →
        H *ᵥ WithLp.ofLp v = (-lam) • WithLp.ofLp v → v = e ∨ v = -e) := by
  classical
  intro H
  have hV := potential_assumptions V
  have hH : H.IsHermitian :=
    isHermitian_hessianMatrix V.U V.isEKPotential.smooth V.z
  obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hV.index_one
  have hamem : a ∈ H.charpoly.roots ∧ a < 0 := by
    apply Multiset.mem_filter.mp
    rw [ha]
    exact Multiset.mem_singleton_self a
  have hcount : H.charpoly.roots.count a = 1 := by
    rw [← Multiset.count_filter_of_pos (p := fun r : ℝ => r < 0) hamem.2,
      ha, Multiset.count_singleton_self]
  obtain ⟨_, _, _, _, _, _, _, hmult, _⟩ :=
    symmetric_matrix_spectral_decomposition H hH
  have hS := isSymmetric_toEuclideanLin_iff.mpr hH
  have hroots : H.charpoly.roots =
      Finset.univ.val.map (hS.eigenvalues finrank_euclideanSpace) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp, IsHermitian.eigenvalues₀] using
      hH.roots_charpoly_eq_eigenvalues₀
  have hdim : Module.finrank ℝ (Module.End.eigenspace (toEuclideanLin H) a) = 1 := by
    rw [← hS.card_filter_eigenvalues_eq finrank_euclideanSpace]
    have hc := hcount
    rw [hroots, Multiset.count_map] at hc
    simpa only [Finset.filter_val, Finset.card, RCLike.ofReal_real_eq_id, id_eq,
      eq_comm] using hc
  obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp (hroots ▸ hamem.1)
  let e := (hS.eigenvectorBasis finrank_euclideanSpace) i
  have henorm : ‖e‖ = 1 :=
    (hS.eigenvectorBasis finrank_euclideanSpace).orthonormal.norm_eq_one i
  have heig : H *ᵥ WithLp.ofLp e = a • WithLp.ofLp e := by
    have hp := congrArg WithLp.ofLp (hS.apply_eigenvectorBasis finrank_euclideanSpace i)
    simpa only [ofLp_toLpLin, Matrix.toLin'_apply, WithLp.ofLp_smul,
      RCLike.ofReal_real_eq_id, id_eq, hi, e] using hp
  refine ⟨-a, neg_pos.mpr hamem.2, e, henorm, ?_⟩
  simp only [neg_neg]
  refine ⟨heig, ha, ?_, ?_, ?_⟩
  · rw [neg_neg]
    exact hdim
  · intro μ hμ
    by_cases hneg : μ < 0
    · left
      have hmem : μ ∈ H.charpoly.roots.filter (fun r => r < 0) :=
        Multiset.mem_filter.mpr ⟨hμ, hneg⟩
      rw [ha] at hmem
      exact Multiset.mem_singleton.mp hmem
    · right
      have hne : μ ≠ 0 := by
        intro hzero
        have hroot := (Polynomial.mem_roots H.charpoly_monic.ne_zero).mp hμ
        have hdet := hV.det_z_ne_zero
        apply hdet
        rw [Matrix.det_eq_sign_charpoly_coeff, Polynomial.coeff_zero_eq_eval_zero]
        rw [hzero] at hroot
        rw [hroot.eq_zero, mul_zero]
      exact lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hne)
  · intro v hvnorm hvig
    have hcoorddim : Module.finrank ℝ (Module.End.eigenspace H.toLin' a) = 1 :=
      (hmult a).trans hcount
    have he : WithLp.ofLp e ∈ Module.End.eigenspace H.toLin' a :=
      Module.End.mem_eigenspace_iff.mpr heig
    have hv : WithLp.ofLp v ∈ Module.End.eigenspace H.toLin' a :=
      Module.End.mem_eigenspace_iff.mpr hvig
    have he0 : e ≠ 0 := by
      intro hz
      simp only [hz, norm_zero, zero_ne_one] at henorm
    have hspan := eq_span_singleton_of_mem_of_finrank_eq_one hcoorddim he
      ((WithLp.ofLp_eq_zero 2).not.mpr he0)
    rw [hspan] at hv
    obtain ⟨c, hc'⟩ := Submodule.mem_span_singleton.mp hv
    have hc : c • e = v := (WithLp.ofLp_injective 2) hc'
    have hcabs : |c| = 1 := by
      have hn := congrArg norm hc
      simpa only [norm_smul, Real.norm_eq_abs, henorm, hvnorm, mul_one] using hn
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hcabs with hc1 | hc1
    · left
      simpa only [hc1, one_smul] using hc.symm
    · right
      simpa only [hc1, neg_smul, one_smul] using hc.symm

/-- The negative spectral projection is the outer product of a unit negative eigenvector. -/
private lemma saddle_proj_eigenvector {d : ℕ} (V : EKPotential d) :
    let H := hessianMatrix V.U V.isEKPotential.smooth V.z
    ∃ lam > 0, ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧
      H *ᵥ WithLp.ofLp e = (-lam) • WithLp.ofLp e ∧
      Module.finrank ℝ (Module.End.eigenspace (toEuclideanLin H) (-lam)) = 1 ∧
      saddleProj V = vecMulVec (WithLp.ofLp e) (WithLp.ofLp e) := by
  classical
  intro H
  obtain ⟨lam, hlam, _, _, _, hneg, hdim, _, _⟩ := saddle_negative_eigenpair V
  have hH : H.IsHermitian :=
    isHermitian_hessianMatrix V.U V.isEKPotential.smooth V.z
  obtain ⟨O, ν, hOtO, _, hdiag, hcfc, hroots, _, _⟩ :=
    symmetric_matrix_spectral_decomposition H hH
  have hfilter : ((Finset.univ : Finset (Fin d)).val.filter
      (fun i => ν i < 0)).map ν = {-lam} := by
    change (H.charpoly.roots.filter fun r => r < 0) = {-lam} at hneg
    rw [hroots, Multiset.filter_map] at hneg
    exact hneg
  have hcard : ((Finset.univ : Finset (Fin d)).val.filter (fun i => ν i < 0)).card = 1 := by
    simpa only [Multiset.card_map, Multiset.card_singleton] using congrArg Multiset.card hfilter
  obtain ⟨j, hj⟩ := Multiset.card_eq_one.mp hcard
  have hjν : ν j = -lam := by
    rw [hj, Multiset.map_singleton] at hfilter
    exact Multiset.singleton_inj.mp hfilter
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

/-- The index in the definition of `saddleAxis` is the first maximizer of the diagonal. -/
private lemma exists_saddle_axis_index {d : ℕ} (V : EKPotential d) :
    ∃ k : Fin d, (∀ i, saddleProj V i i ≤ saddleProj V k k) ∧
      (∀ i < k, saddleProj V i i < saddleProj V k k) ∧
      saddleAxis V = (Real.sqrt (saddleProj V k k))⁻¹ •
        WithLp.toLp 2 (saddleProj V *ᵥ Pi.single k 1) := by
  let f : Fin d → ℝ := fun i => saddleProj V i i
  have hd : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, by have := V.isEKPotential.two_le_dim; omega⟩, Finset.mem_univ _⟩
  let m := Finset.univ.sup' hd f
  let s := Finset.univ.filter fun i => f i = m
  have hs : s.Nonempty := by
    obtain ⟨j, hj, hjm⟩ := Finset.exists_mem_eq_sup' hd f
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjm.symm⟩⟩
  let k := s.min' hs
  have hk : f k = m := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have hmax (i : Fin d) : f i ≤ f k := by
    rw [hk]
    exact Finset.le_sup' f (Finset.mem_univ i)
  refine ⟨k, hmax, ?_, rfl⟩
  intro i hi
  refine (hmax i).lt_of_ne fun heq => ?_
  have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hk⟩
  exact (not_le_of_gt hi) (Finset.min'_le s i his)

/-- The canonical saddle axis is a unit negative eigenvector whose first largest absolute
coordinate is positive. Its outer product is the negative spectral projection. -/
theorem saddle_axis_canonical {d : ℕ} (V : EKPotential d) :
    let H := hessianMatrix V.U V.isEKPotential.smooth V.z
    ∃ k : Fin d, (∀ i, saddleProj V i i ≤ saddleProj V k k) ∧
      (∀ i < k, saddleProj V i i < saddleProj V k k) ∧
      0 < saddleProj V k k ∧
      saddleAxis V = (Real.sqrt (saddleProj V k k))⁻¹ •
        WithLp.toLp 2 (saddleProj V *ᵥ Pi.single k 1) ∧
      ‖saddleAxis V‖ = 1 ∧ 0 < saddleAxis V k ∧
      (∀ i, |saddleAxis V i| ≤ saddleAxis V k) ∧
      (∀ i < k, |saddleAxis V i| < saddleAxis V k) ∧
      0 < saddleLam V ∧
      H *ᵥ WithLp.ofLp (saddleAxis V) = (-saddleLam V) • WithLp.ofLp (saddleAxis V) ∧
      (∀ v : EuclideanSpace ℝ (Fin d),
        H *ᵥ WithLp.ofLp v = (-saddleLam V) • WithLp.ofLp v →
          ∃ a : ℝ, v = a • saddleAxis V) ∧
      saddleProj V = vecMulVec (WithLp.ofLp (saddleAxis V)) (WithLp.ofLp (saddleAxis V)) := by
  classical
  intro H
  obtain ⟨lam, hlam, e, he1, heig, hdim, hproj⟩ := saddle_proj_eigenvector V
  obtain ⟨k, hmax, hfirst, haxis⟩ := exists_saddle_axis_index V
  have hdiag (i : Fin d) : saddleProj V i i = e i ^ 2 := by
    rw [hproj, Matrix.vecMulVec_apply, sq]
  have he0 : e ≠ 0 := by
    intro he
    rw [he, norm_zero] at he1
    exact zero_ne_one he1
  have hkpos : 0 < saddleProj V k k := by
    by_contra! h
    apply he0
    apply PiLp.ext
    intro i
    change e i = 0
    exact sq_eq_zero_iff.mp (le_antisymm (hdiag i ▸ (hmax i).trans h) (sq_nonneg _))
  have hsqrt : Real.sqrt (saddleProj V k k) = |e k| := by
    rw [hdiag, sq, Real.sqrt_mul_self_eq_abs]
  have hsqrtpos : 0 < Real.sqrt (saddleProj V k k) := Real.sqrt_pos.2 hkpos
  let c : ℝ := (Real.sqrt (saddleProj V k k))⁻¹ * e k
  have hc : |c| = 1 := by
    have habs : 0 < |e k| := hsqrt ▸ hsqrtpos
    dsimp only [c]
    rw [hsqrt, abs_mul, abs_inv, abs_abs, inv_mul_cancel₀ habs.ne']
  have hcc : c * c = 1 := by rw [← abs_mul_abs_self, hc, one_mul]
  have hsign : saddleAxis V = c • e := by
    apply PiLp.ext
    intro i
    have hcol : (saddleProj V *ᵥ Pi.single k 1) i = e i * e k := by
      rw [Matrix.mulVec_single_one, Matrix.col_apply]
      exact congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M i k) hproj
    rw [haxis]
    change (Real.sqrt (saddleProj V k k))⁻¹ * (saddleProj V *ᵥ Pi.single k 1) i = c * e i
    dsimp only [c]
    rw [hcol, mul_comm (e i) (e k), ← mul_assoc]
  have hn : ‖saddleAxis V‖ = 1 := by
    rw [hsign, norm_smul, Real.norm_eq_abs, hc, he1, one_mul]
  have haxisabs (i : Fin d) : |saddleAxis V i| = |e i| := by
    rw [hsign]
    change |c * e i| = |e i|
    rw [abs_mul, hc, one_mul]
  have haxispos : 0 < saddleAxis V k := by
    rw [hsign]
    change 0 < c * e k
    dsimp only [c]
    rw [mul_assoc, ← sq, ← hdiag]
    exact mul_pos (inv_pos.mpr hsqrtpos) hkpos
  have haxisdiag (i : Fin d) : |saddleAxis V i| ^ 2 = saddleProj V i i := by
    rw [haxisabs, sq_abs, hdiag]
  have haig : H *ᵥ WithLp.ofLp (saddleAxis V) = (-lam) • WithLp.ofLp (saddleAxis V) := by
    rw [hsign, WithLp.ofLp_smul, Matrix.mulVec_smul, heig, smul_comm c (-lam)]
  have hdot : WithLp.ofLp (saddleAxis V) ⬝ᵥ WithLp.ofLp (saddleAxis V) = 1 := by
    simpa only [dotProduct, sq, hn, one_mul] using
      (EuclideanSpace.real_norm_sq_eq (saddleAxis V)).symm
  have hlam_eq : saddleLam V = lam := by
    change -(WithLp.ofLp (saddleAxis V) ⬝ᵥ H *ᵥ WithLp.ofLp (saddleAxis V)) = lam
    rw [haig, dotProduct_smul, hdot, smul_eq_mul, mul_one, neg_neg]
  refine ⟨k, hmax, hfirst, hkpos, haxis, hn, haxispos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [← abs_of_pos haxispos, ← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _),
      haxisdiag i, haxisdiag k]
    exact hmax i
  · intro i hi
    rw [← abs_of_pos haxispos, ← sq_lt_sq₀ (abs_nonneg _) (abs_nonneg _),
      haxisdiag i, haxisdiag k]
    exact hfirst i hi
  · rwa [hlam_eq]
  · rwa [hlam_eq]
  · intro v hv
    let S := Module.End.eigenspace (toEuclideanLin H) (-lam)
    have hdimS : Module.finrank ℝ S = 1 := hdim
    have mem (x : EuclideanSpace ℝ (Fin d))
        (hx : H *ᵥ WithLp.ofLp x = (-lam) • WithLp.ofLp x) : x ∈ S := by
      apply Module.End.mem_eigenspace_iff.mpr
      rw [toLpLin_apply, hx, WithLp.toLp_smul, WithLp.toLp_ofLp]
    have ha0 : saddleAxis V ≠ 0 := by
      intro hz
      rw [hz, norm_zero] at hn
      exact zero_ne_one hn
    rw [hlam_eq] at hv
    have hmem := mem v hv
    rw [eq_span_singleton_of_mem_of_finrank_eq_one hdimS (mem _ haig) ha0] at hmem
    exact Submodule.mem_span_singleton.mp hmem |>.imp fun _ h => h.symm
  · rw [hproj, hsign, WithLp.ofLp_smul]
    ext i j
    simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_mul_mul_comm, hcc, one_mul]

end EyringKramer

end
