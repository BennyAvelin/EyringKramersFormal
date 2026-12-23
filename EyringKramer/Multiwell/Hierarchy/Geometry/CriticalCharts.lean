/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IndexOnePoint
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import TauCeti.Analysis.Calculus.Morse.Basic
import EyringKramer.Lib.LinearAlgebra.Spectral
import EyringKramer.Setting.HessianTests
import EyringKramer.Setting.SaddleTaylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.Morse.NormalForm

/-! # Normalized charts at nondegenerate critical points -/

public section

namespace EyringKramer.Multiwell.Hierarchy

open Matrix

/-- At a critical point of a Morse potential the Hessian separates on the left,
and the point satisfies Tau Ceti's nondegeneracy predicate. -/
theorem nondegenerate_critical_point {d : ℕ} (U : MorsePotential d)
    (x : Spectral.Point d) (hx : fderiv ℝ U.U x = 0) :
    (fderiv ℝ (fderiv ℝ U.U) x).toBilinForm.SeparatingLeft ∧
      TauCeti.IsNondegenerateCriticalPoint U.U x := by
  have hmatrix : (hessianMatrix U.U U.smooth x).SeparatingLeft :=
    Matrix.separatingLeft_iff_det_ne_zero.mpr (U.morse x hx)
  have hsep : (fderiv ℝ (fderiv ℝ U.U) x).toBilinForm.SeparatingLeft := by
    intro v hv
    apply (WithLp.ofLp_eq_zero 2).mp
    apply (Matrix.separatingLeft_def.mp hmatrix) (WithLp.ofLp v)
    intro w
    simpa only [ContinuousLinearMap.toBilinForm_apply,
      fderiv_fderiv_apply_eq_dotProduct_hessianMatrix U.U U.smooth, WithLp.ofLp_toLp] using
      hv (WithLp.toLp 2 w)
  exact ⟨hsep, TauCeti.isNondegenerateCriticalPoint_iff_separatingLeft.mpr
    ⟨(U.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt, hx, hsep⟩⟩

/-- The Morse chart in displacement coordinates is tangent to the identity in both directions.
The Hessian eigenbasis gives the signed squares and identifies the negative spectral subspace. -/
theorem exists_normalized_critical_chart {d : ℕ} (U : MorsePotential d)
    (x : Spectral.Point d) (hx : fderiv ℝ U.U x = 0) :
    let H := hessianMatrix U.U U.smooth x
    ∃ (ψ : OpenPartialHomeomorph (Spectral.Point d) (Spectral.Point d))
      (O : Matrix (Fin d) (Fin d) ℝ) (ν : Fin d → ℝ)
      (C : Spectral.Point d ≃L[ℝ] Spectral.Point d),
      0 ∈ ψ.source ∧ ψ 0 = 0 ∧ 0 ∈ ψ.target ∧ ψ.symm 0 = 0 ∧
      ContDiffOn ℝ 1 ψ ψ.source ∧ ContDiffOn ℝ 1 ψ.symm ψ.target ∧
      HasFDerivAt ψ (ContinuousLinearMap.id ℝ (Spectral.Point d)) 0 ∧
      HasFDerivAt ψ.symm (ContinuousLinearMap.id ℝ (Spectral.Point d)) 0 ∧
      (∀ v ∈ ψ.source, U.U (x + v) - U.U x =
        (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ U.U) x (ψ v) (ψ v)) ∧
      O.transpose * O = 1 ∧ O * O.transpose = 1 ∧
      H = O * Matrix.diagonal ν * O.transpose ∧
      H.charpoly.roots = Finset.univ.val.map ν ∧ (∀ i, ν i ≠ 0) ∧
      (∀ (v : Spectral.Point d) (i : Fin d), C v i = Real.sqrt |ν i| * ∑ j, O j i * v j) ∧
      (∀ v ∈ ψ.source, U.U (x + v) - U.U x =
        (2 : ℝ)⁻¹ * ∑ i, (if ν i < 0 then (-1 : ℝ) else 1) * (C (ψ v) i) ^ 2) ∧
      (∀ v : Spectral.Point d, (∀ i, 0 < ν i → C v i = 0) ↔
        cfc (fun r : ℝ => if r < 0 then (1 : ℝ) else 0) H *ᵥ WithLp.ofLp v = WithLp.ofLp v) := by
  classical
  intro H
  have hsmooth : ContDiff ℝ ((1 : ℕ∞) + 2) U.U :=
    U.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨φ, W, hWopen, h0W, hφ0, hφsmooth, hφderiv, hφeq⟩ :=
    (nondegenerate_critical_point U x hx).2.exists_normal_form hsmooth one_ne_zero
  have hstrict : HasStrictFDerivAt φ
      (ContinuousLinearEquiv.refl ℝ (Spectral.Point d) : Spectral.Point d →L[ℝ] Spectral.Point d)
      0 :=
    (hφsmooth.contDiffAt (hWopen.mem_nhds h0W)).hasStrictFDerivAt hφderiv one_ne_zero
  let e := hstrict.toOpenPartialHomeomorph φ
  let ψ := e.restrOpen W hWopen
  have hsource : ψ.source = e.source ∩ W := e.restrOpen_source W hWopen
  have h0source : 0 ∈ ψ.source := hsource ▸ ⟨hstrict.mem_toOpenPartialHomeomorph_source, h0W⟩
  have hψ0 : ψ 0 = 0 := hφ0
  have h0target : 0 ∈ ψ.target := hψ0 ▸ ψ.map_source h0source
  have hψsymm0 : ψ.symm 0 = 0 := by
    simpa only [hψ0] using ψ.left_inv h0source
  have hWof {v : Spectral.Point d} (hv : v ∈ ψ.source) : v ∈ W := (hsource ▸ hv).2
  have hψsmooth : ContDiffOn ℝ 1 ψ ψ.source := hφsmooth.mono fun _ hv => hWof hv
  have hψsymmSmooth : ContDiffOn ℝ 1 ψ.symm ψ.target := by
    intro y hy
    have hye : y ∈ e.target := ψ.right_inv hy ▸ e.map_source (hsource ▸ ψ.map_target hy).1
    have hyW : e.symm y ∈ W := hWof (ψ.map_target hy)
    exact (hstrict.contDiffAt_toOpenPartialHomeomorph_symm hye
      (hφsmooth.contDiffAt (hWopen.mem_nhds hyW))).contDiffWithinAt
  have hψsymmDeriv :
      HasFDerivAt ψ.symm (ContinuousLinearMap.id ℝ (Spectral.Point d)) 0 :=
    hφ0 ▸ hstrict.to_localInverse.hasFDerivAt
  have hψeq (v : Spectral.Point d) (hv : v ∈ ψ.source) :
      U.U (x + v) - U.U x = (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ U.U) x (ψ v) (ψ v) :=
    sub_eq_iff_eq_add'.mpr (hφeq v (hWof hv))
  -- The same orthogonal frame gives the quadratic form and the negative projector.
  have hH : H.IsHermitian := isHermitian_hessianMatrix U.U U.smooth x
  obtain ⟨O, ν, hOtO, hOOt, hdiag, hcfc, hroots, _, _⟩ :=
    symmetric_matrix_spectral_decomposition H hH
  have hdet : H.det ≠ 0 := U.morse x hx
  have hν (i : Fin d) : ν i ≠ 0 := by
    intro hi
    apply hdet
    rw [hdiag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero, zero_mul]
  have hsqrt (i : Fin d) : Real.sqrt |ν i| ≠ 0 :=
    (Real.sqrt_ne_zero (abs_nonneg _)).mpr (abs_ne_zero.mpr (hν i))
  let M := Matrix.diagonal (fun i => Real.sqrt |ν i|) * O.transpose
  have hOunit : IsUnit O.transpose.det := Matrix.isUnit_det_of_left_inverse hOOt
  have hM : IsUnit M.det := by
    change IsUnit ((Matrix.diagonal _ * O.transpose).det)
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => hsqrt i)).mul hOunit
  let C := (M.toLinearEquiv (EuclideanSpace.basisFun (Fin d) ℝ).toBasis hM)
    |>.toContinuousLinearEquiv
  have hC (v : Spectral.Point d) (i : Fin d) :
      C v i = Real.sqrt |ν i| * (O.transpose *ᵥ WithLp.ofLp v) i := by
    change (Matrix.toLin _ _ M v : Spectral.Point d) i = _
    rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLpLin_apply]
    change (M *ᵥ WithLp.ofLp v) i = _
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
  refine ⟨ψ, O, ν, C, h0source, hψ0, h0target, hψsymm0, hψsmooth, hψsymmSmooth,
    hφderiv, hψsymmDeriv, hψeq, hOtO, hOOt, hdiag, hroots, hν, ?_, ?_, ?_⟩
  · intro v i
    exact hC v i
  · intro v hv
    rw [hψeq v hv, fderiv_fderiv_apply_eq_dotProduct_hessianMatrix U.U U.smooth]
    change (2 : ℝ)⁻¹ * (WithLp.ofLp (ψ v) ⬝ᵥ H *ᵥ WithLp.ofLp (ψ v)) = _
    rw [hdiag]
    let y := O.transpose *ᵥ WithLp.ofLp (ψ v)
    have hform : WithLp.ofLp (ψ v) ⬝ᵥ
        (O * Matrix.diagonal ν * O.transpose) *ᵥ WithLp.ofLp (ψ v) =
        y ⬝ᵥ Matrix.diagonal ν *ᵥ y := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec _ O, ← Matrix.mulVec_transpose O]
    rw [hform]
    congr 1
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    rw [Matrix.mulVec_diagonal, hC, mul_pow, Real.sq_sqrt (abs_nonneg _)]
    change y i * (ν i * y i) =
      (if ν i < 0 then (-1 : ℝ) else 1) * (|ν i| * y i ^ 2)
    by_cases hi : ν i < 0
    · rw [ite_eq_left hi, abs_of_neg hi]
      ring
    · rw [ite_eq_right hi, abs_of_nonneg (le_of_not_gt hi)]
      ring
  · intro v
    let y := O.transpose *ᵥ WithLp.ofLp v
    let D := Matrix.diagonal (fun i => if ν i < 0 then (1 : ℝ) else 0)
    have hproj : cfc (fun r : ℝ => if r < 0 then (1 : ℝ) else 0) H *ᵥ WithLp.ofLp v =
        O *ᵥ (D *ᵥ y) := by
      rw [hcfc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rfl
    have hy : O *ᵥ y = WithLp.ofLp v := by
      change O *ᵥ (O.transpose *ᵥ WithLp.ofLp v) = WithLp.ofLp v
      rw [Matrix.mulVec_mulVec, hOOt, Matrix.one_mulVec]
    have hinj : Function.Injective O.mulVec :=
      Matrix.mulVec_injective_of_det_ne_zero (Matrix.det_ne_zero_of_left_inverse hOtO)
    rw [hproj, ← hy, hinj.eq_iff]
    constructor
    · intro hv
      funext i
      rw [Matrix.mulVec_diagonal]
      by_cases hi : ν i < 0
      · rw [ite_eq_left hi, one_mul]
      · have hpos : 0 < ν i := lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm (hν i))
        have hz : y i = 0 := (mul_eq_zero.mp ((hC v i).symm.trans (hv i hpos))).resolve_left
          (hsqrt i)
        rw [ite_eq_right hi, zero_mul, hz]
    · intro hv i hi
      have h := congrFun hv i
      change (D *ᵥ y) i = y i at h
      rw [Matrix.mulVec_diagonal, ite_eq_right hi.not_gt, zero_mul] at h
      rw [hC, show (O.transpose *ᵥ WithLp.ofLp v) i = 0 from h.symm, mul_zero]

open Set Metric

open scoped InnerProductSpace in
/-- On a common target ball the inverse chart norm increases along every unit ray.
The images of smaller original round balls are star-convex neighbourhoods after rescaling. -/
theorem normalized_chart_round_balls {d : ℕ} {U : MorsePotential d}
    (a : IndexOnePoint U) (ψ : OpenPartialHomeomorph (Spectral.Point d) (Spectral.Point d))
    (C : Spectral.Point d ≃L[ℝ] Spectral.Point d) (hsource : 0 ∈ ψ.source) (hzero : ψ 0 = 0)
    (hsmooth : ContDiffOn ℝ 1 ψ.symm ψ.target)
    (hderiv : HasFDerivAt ψ.symm (ContinuousLinearMap.id ℝ (Spectral.Point d)) 0) :
    ∃ δ > (0 : ℝ), Metric.ball 0 δ ⊆ ψ.target ∧
      (∀ u : Spectral.Point d, ‖u‖ = 1 →
        StrictMonoOn (fun s : ℝ => ‖ψ.symm (s • u)‖) (Ico 0 δ)) ∧
      ∃ R > (0 : ℝ), ∀ r ∈ Ioo (0 : ℝ) R,
        let B := (fun x : Spectral.Point d => x - a.val) '' Metric.ball a.val r;
        let Y := ψ '' B;
        B ⊆ ψ.source ∧ Y ⊆ Metric.ball 0 δ ∧ (C '' Y) ∈ nhds (0 : Spectral.Point d) ∧
          StarConvex ℝ 0 (C '' Y) := by
  have htarget : 0 ∈ ψ.target := hzero ▸ ψ.map_source hsource
  have hinvzero : ψ.symm 0 = 0 := by
    simpa only [hzero] using ψ.left_inv hsource
  let D := fderiv ℝ (ψ.symm : Spectral.Point d → Spectral.Point d)
  let idMap := ContinuousLinearMap.id ℝ (Spectral.Point d)
  have hDcont : ContinuousAt D 0 :=
    (hsmooth.continuousOn_fderiv_of_isOpen ψ.open_target le_rfl).continuousAt
      (ψ.open_target.mem_nhds htarget)
  have hDzero : D 0 = idMap := hderiv.fderiv
  have hDclose : D ⁻¹' ball idMap (1 / 4) ∈ nhds 0 :=
    hDcont.preimage_mem_nhds (hDzero ▸ ball_mem_nhds _ (by norm_num))
  have hclose :
      {v : Spectral.Point d | ‖ψ.symm v - v‖ ≤ (1 / 4 : ℝ) * ‖v‖} ∈ nhds 0 := by
    apply Filter.eventually_iff.mp
    simpa only [hinvzero, sub_zero, ContinuousLinearMap.id_apply] using
      hderiv.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (ψ.open_target.mem_nhds htarget) (Filter.inter_mem hclose hDclose))
  have hδtarget : ball 0 δ ⊆ ψ.target := fun _ hv => (hδsub hv).1
  have hmono (u : Spectral.Point d) (hu : ‖u‖ = 1) :
      StrictMonoOn (fun s : ℝ => ‖ψ.symm (s • u)‖) (Ico 0 δ) := by
    have hnorm (s : ℝ) (hs : 0 ≤ s) : ‖s • u‖ = s := by
      rw [norm_smul, Real.norm_of_nonneg hs, hu, mul_one]
    have hball {s : ℝ} (hs : s ∈ Ico 0 δ) : s • u ∈ ball 0 δ :=
      mem_ball_zero_iff.mpr ((hnorm s hs.1).trans_lt hs.2)
    have hcont : ContinuousOn (fun s : ℝ => ψ.symm (s • u)) (Ico 0 δ) :=
      ψ.symm.continuousOn.comp (continuous_id.smul continuous_const).continuousOn
        (fun _ hs => hδtarget (hball hs))
    have hsq : StrictMonoOn (fun s : ℝ => ‖ψ.symm (s • u)‖ ^ 2) (Ico 0 δ) := by
      refine strictMonoOn_of_deriv_pos (convex_Ico _ _) (hcont.norm.pow 2) ?_
      intro s hs
      rw [interior_Ico] at hs
      have hsu := hball (show s ∈ Ico 0 δ from ⟨hs.1.le, hs.2⟩)
      have hdiff : HasFDerivAt ψ.symm (D (s • u)) (s • u) :=
        ((hsmooth.contDiffAt (ψ.open_target.mem_nhds (hδtarget hsu))).differentiableAt
          one_ne_zero).hasFDerivAt
      have hray : HasDerivAt (fun t : ℝ => t • u) u s := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id s).smul_const u
      have hsqderiv := (hdiff.comp_hasDerivAt s hray).norm_sq.deriv
      simp only [Function.comp_apply] at hsqderiv
      rw [hsqderiv]
      -- The inverse value and its directional derivative both stay close to the identity.
      let v := ψ.symm (s • u)
      let w := D (s • u) u
      have hv : ‖v - s • u‖ ≤ (1 / 4 : ℝ) * s := by
        simpa only [mem_ofPred_eq, hnorm s hs.1.le] using (hδsub hsu).2.1
      have hD : ‖D (s • u) - idMap‖ ≤ (1 / 4 : ℝ) :=
        dist_eq_norm (D (s • u)) idMap ▸
          (show dist (D (s • u)) idMap < _ from (hδsub hsu).2.2).le
      have hw : ‖w - u‖ ≤ (1 / 4 : ℝ) := by
        calc
          ‖w - u‖ ≤ ‖D (s • u) - idMap‖ * ‖u‖ :=
            (D (s • u) - idMap).le_opNorm u
          _ ≤ 1 / 4 := by simpa only [hu, mul_one] using hD
      have hwnorm : ‖w‖ ≤ (5 / 4 : ℝ) := by
        have h := norm_add_le (w - u) u
        rw [sub_add_cancel, hu] at h
        linarith only [h, hw]
      have hfirst : -((1 / 4 : ℝ) * s) ≤ ⟪s • u, w - u⟫_ℝ := by
        apply (neg_le_neg ?_).trans (neg_le_of_abs_le (abs_real_inner_le_norm _ _))
        rw [hnorm s hs.1.le, mul_comm (1 / 4 : ℝ)]
        exact mul_le_mul_of_nonneg_left hw hs.1.le
      have hsecond : -((5 / 16 : ℝ) * s) ≤ ⟪v - s • u, w⟫_ℝ := by
        apply (neg_le_neg ?_).trans (neg_le_of_abs_le (abs_real_inner_le_norm _ _))
        calc
          ‖v - s • u‖ * ‖w‖ ≤ ((1 / 4 : ℝ) * s) * (5 / 4) :=
            mul_le_mul hv hwnorm (norm_nonneg _) (mul_nonneg (by norm_num) hs.1.le)
          _ = (5 / 16) * s := by ring
      simp only [inner_sub_right, real_inner_smul_left, real_inner_self_eq_norm_sq, hu,
        one_pow] at hfirst
      rw [inner_sub_left, real_inner_smul_left] at hsecond
      change 0 < 2 * ⟪v, w⟫_ℝ
      linarith only [hfirst, hsecond, hs.1]
    intro s hs t ht hst
    exact lt_of_not_ge fun h => (not_le_of_gt (hsq hs ht hst))
      (pow_le_pow_left₀ (norm_nonneg _) h 2)
  have hsmall : ψ.source ∩ ψ ⁻¹' ball 0 δ ∈ nhds (0 : Spectral.Point d) :=
    Filter.inter_mem (ψ.open_source.mem_nhds hsource)
      ((ψ.continuousAt hsource).preimage_mem_nhds (by rw [hzero]; exact ball_mem_nhds _ hδ))
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp hsmall
  refine ⟨δ, hδ, hδtarget, hmono, R, hR, ?_⟩
  intro r hr B Y
  have hB : B = ball 0 r := by
    change (fun x : Spectral.Point d => x - a.val) '' ball a.val r = ball 0 r
    simpa only [IsometryEquiv.addRight_apply, ← sub_eq_add_neg, sub_self] using
      (IsometryEquiv.addRight (-a.val)).image_ball a.val r
  have hBsub : B ⊆ ψ.source ∩ ψ ⁻¹' ball 0 δ :=
    hB ▸ (ball_subset_ball hr.2.le).trans hRsub
  have hBs : B ⊆ ψ.source := fun _ hx => (hBsub hx).1
  have hY : Y ⊆ ball 0 δ := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hBsub hx).2
  have hYnhds : Y ∈ nhds (0 : Spectral.Point d) :=
    hzero ▸ ψ.image_mem_nhds hsource (hB.symm ▸ ball_mem_nhds _ hr.1)
  refine ⟨hBs, hY, ?_, ?_⟩
  · simpa only [ContinuousLinearEquiv.coe_toHomeomorph, map_zero] using
      C.toHomeomorph.isOpenMap.image_mem_nhds hYnhds
  have hstar : StarConvex ℝ 0 Y := by
    refine starConvex_zero_iff.mpr ?_
    intro y hy t ht₀ ht₁
    by_cases hy₀ : y = 0
    · simpa only [hy₀, smul_zero] using hy
    let u := ‖y‖⁻¹ • y
    have hypos := norm_pos_iff.mpr hy₀
    have hu : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hypos.le), inv_mul_cancel₀ hypos.ne']
    have hyu : ‖y‖ • u = y := smul_inv_smul₀ hypos.ne' y
    have htyu : (t * ‖y‖) • u = t • y := by rw [mul_smul, hyu]
    have hty : t * ‖y‖ ≤ ‖y‖ := mul_le_of_le_one_left hypos.le ht₁
    have hyδ := mem_ball_zero_iff.mp (hY hy)
    have htymem : t * ‖y‖ ∈ Ico 0 δ := ⟨mul_nonneg ht₀ hypos.le, hty.trans_lt hyδ⟩
    have hle := (hmono u hu).monotoneOn htymem ⟨hypos.le, hyδ⟩ hty
    rw [htyu, hyu] at hle
    have hyt : t • y ∈ ψ.target := hδtarget (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht₀]
      exact htymem.2)
    refine ⟨ψ.symm (t • y), ?_, ψ.right_inv hyt⟩
    obtain ⟨x, hx, rfl⟩ := hy
    rw [ψ.left_inv (hBs hx)] at hle
    exact hB.symm ▸ mem_ball_zero_iff.mpr (hle.trans_lt (mem_ball_zero_iff.mp (hB ▸ hx)))
  simpa only [LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv, map_zero] using
    hstar.linear_image C.toLinearEquiv.toLinearMap

/-- Radial compression of the signed cone preserves the direction of its negative factor.
Before compression the positive factor ranges over a ball scaled by the negative norm. -/
private theorem critical_cone_connected_and_closure
    {E N P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup P] [NormedSpace ℝ P]
    (e : E ≃L[ℝ] N × P) {δ : ℝ} (hδ : 0 < δ) (S : Set N)
    (hS : ∀ {t : ℝ}, 0 < t → ∀ n : N, t • n ∈ S ↔ n ∈ S)
    (hS₀ : (0 : N) ∉ S) :
    let A := ball (0 : E) δ ∩ {q | ‖(e q).2‖ < ‖(e q).1‖ ∧ (e q).1 ∈ S}
    (IsConnected S → IsConnected A) ∧ (S.Nonempty → (0 : E) ∈ closure A) := by
  intro A
  let K : Set E := {q | ‖(e q).2‖ < ‖(e q).1‖ ∧ (e q).1 ∈ S}
  let F : N × P → E := fun z => e.symm (z.1, ‖z.1‖ • z.2)
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hK : F '' (S ×ˢ ball (0 : P) 1) = K := by
    ext q
    constructor
    · rintro ⟨⟨n, p⟩, ⟨hn, hp⟩, rfl⟩
      have hn' : 0 < ‖n‖ := norm_pos_iff.mpr (fun he => hS₀ (he ▸ hn))
      change ‖(e (e.symm (n, ‖n‖ • p))).2‖ < ‖(e (e.symm (n, ‖n‖ • p))).1‖ ∧ _
      rw [e.apply_symm_apply]
      refine ⟨?_, hn⟩
      rw [norm_smul, Real.norm_of_nonneg hn'.le]
      exact mul_lt_of_lt_one_right hn' (mem_ball_zero_iff.mp hp)
    · rintro ⟨hlt, hn⟩
      have hn' : 0 < ‖(e q).1‖ := (norm_nonneg _).trans_lt hlt
      refine ⟨((e q).1, ‖(e q).1‖⁻¹ • (e q).2), ⟨hn, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn'.le),
          ← div_eq_inv_mul, div_lt_one hn']
        exact hlt
      · dsimp [F]
        rw [smul_inv_smul₀ hn'.ne', Prod.mk.eta, e.symm_apply_apply]
  have hscale {t : ℝ} (ht : 0 < t) (q : E) : t • q ∈ K ↔ q ∈ K := by
    change (‖(e (t • q)).2‖ < ‖(e (t • q)).1‖ ∧ (e (t • q)).1 ∈ S) ↔ _
    rw [e.map_smul]
    change (‖t • (e q).2‖ < ‖t • (e q).1‖ ∧ t • (e q).1 ∈ S) ↔ _
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ht.le, mul_lt_mul_iff_right₀ ht, hS ht]
    rfl
  let R : OpenPartialHomeomorph E E := OpenPartialHomeomorph.univBall (0 : E) δ
  have hRsource (q : E) : q ∈ R.source := by
    simp only [R, OpenPartialHomeomorph.univBall_source, mem_univ]
  have hRtarget : R.target = ball (0 : E) δ := OpenPartialHomeomorph.univBall_target _ hδ
  have hR (q : E) : R q ∈ K ↔ q ∈ K := by
    change OpenPartialHomeomorph.univBall (0 : E) δ q ∈ K ↔ q ∈ K
    rw [OpenPartialHomeomorph.univBall, dite_eq_left hδ]
    change OpenPartialHomeomorph.unitBallBall (0 : E) δ hδ
      (OpenPartialHomeomorph.univUnitBall q) ∈ K ↔ q ∈ K
    rw [OpenPartialHomeomorph.unitBallBall_apply, vadd_eq_add, add_zero,
      OpenPartialHomeomorph.univUnitBall_apply, hscale hδ, hscale (by positivity)]
  have hA : R '' K = A := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hRtarget ▸ R.map_source (hRsource z), (hR z).mpr hz⟩
    · rintro ⟨hq, hqK⟩
      have hz := R.right_inv (hRtarget.symm ▸ hq)
      exact ⟨R.symm q, (hR _).mp (hz.symm ▸ hqK), hz⟩
  refine ⟨?_, ?_⟩
  · intro hconn
    rw [← hA, ← hK]
    exact ((hconn.prod (isConnected_ball zero_lt_one)).image F hF.continuousOn).image R
      (OpenPartialHomeomorph.continuous_univBall _ _).continuousOn
  · rintro ⟨n, hn⟩
    let q := e.symm (n, (0 : P))
    have hq : q ∈ K := by
      change ‖(e q).2‖ < ‖(e q).1‖ ∧ (e q).1 ∈ S
      rw [show e q = (n, 0) from e.apply_symm_apply _]
      exact ⟨by simpa only [norm_zero] using norm_pos_iff.mpr (fun he => hS₀ (he ▸ hn)), hn⟩
    let ray : ℝ → E := fun t => R (t • q)
    have hray : Continuous ray :=
      (OpenPartialHomeomorph.continuous_univBall _ _).comp (continuous_id.smul continuous_const)
    have hzero : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    have hc := hray.continuousWithinAt.mem_closure hzero
      (t := A) (fun t ht => hA ▸ mem_image_of_mem R ((hscale ht.1 q).mpr hq))
    simpa only [ray, zero_smul, R, OpenPartialHomeomorph.univBall_apply_zero] using hc

open Classical in
/-- In every sufficiently small normalized chart ball, the local lower set is classified
by the number of negative Hessian coordinates. In index one the signs label the components. -/
theorem critical_local_lower_components_in_chart {d : ℕ} (U : MorsePotential d)
    (x : Spectral.Point d) (hx : fderiv ℝ U.U x = 0)
    (ψ : OpenPartialHomeomorph (Spectral.Point d) (Spectral.Point d))
    (ν : Fin d → ℝ) (C : Spectral.Point d ≃L[ℝ] Spectral.Point d)
    (hsource : 0 ∈ ψ.source) (hzero : ψ 0 = 0)
    (hroots : (hessianMatrix U.U U.smooth x).charpoly.roots = Finset.univ.val.map ν)
    (hnz : ∀ i, ν i ≠ 0)
    (hsigned : ∀ v ∈ ψ.source, U.U (x + v) - U.U x =
      (2 : ℝ)⁻¹ * ∑ i, (if ν i < 0 then (-1 : ℝ) else 1) * (C (ψ v) i) ^ 2) :
    let index := ((hessianMatrix U.U U.smooth x).charpoly.roots.filter (· < 0)).card;
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Set.Ioc (0 : ℝ) δ₀,
      let W := (x + ·) '' (ψ.source ∩ ψ ⁻¹' (C ⁻¹' Metric.ball 0 δ));
      let V := W ∩ {y | U.U y < U.U x};
      IsOpen W ∧ x ∈ W ∧
        (index = 0 → V = ∅) ∧
        (index = 1 → ∃ k : Fin d, ν k < 0 ∧
          ∃ L₁ L₂ : Set (Spectral.Point d),
            L₁ = {y ∈ V | C (ψ (y - x)) k < 0} ∧
            L₂ = {y ∈ V | 0 < C (ψ (y - x)) k} ∧
            L₁ ≠ L₂ ∧ (∃ y ∈ V, L₁ = connectedComponentIn V y) ∧
            (∃ y ∈ V, L₂ = connectedComponentIn V y) ∧
            V = L₁ ∪ L₂ ∧ x ∈ closure L₁ ∧ x ∈ closure L₂) ∧
        (1 < index → IsConnected V) ∧ (0 < index → x ∈ closure V) := by
  classical
  -- The signed normal form already supplies the analytic input for this classification.
  have _ := hx
  have _ := hnz
  intro index
  let I := {i : Fin d // ν i < 0}
  let J := {i : Fin d // ¬ ν i < 0}
  let N := EuclideanSpace ℝ I
  let P := EuclideanSpace ℝ J
  let split := Equiv.sumCompl (ν · < 0)
  let e : Spectral.Point d ≃L[ℝ] N × P :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ split.symm).toContinuousLinearEquiv.trans
      EuclideanSpace.sumEquivProd
  have hneg (q : Spectral.Point d) (i : I) : (e q).1 i = q i := rfl
  have hpos (q : Spectral.Point d) (i : J) : (e q).2 i = q i := rfl
  have hindex : index = Fintype.card I := by
    dsimp [index]
    rw [hroots, Multiset.filter_map, Multiset.card_map, Fintype.card_subtype]
    rfl
  have hform (q : Spectral.Point d) :
      ∑ i, (if ν i < 0 then (-1 : ℝ) else 1) * (q i) ^ 2 =
        ‖(e q).2‖ ^ 2 - ‖(e q).1‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    let term := fun i : Fin d => (if ν i < 0 then (-1 : ℝ) else 1) * (q i) ^ 2
    have hsplit : (∑ i, term i) = (∑ i : I, term i) + ∑ i : J, term i :=
      (Fintype.sum_subtype_add_sum_subtype (ν · < 0) term).symm
    have hminus : ∑ i : I, term i = -(∑ i : I, (q i) ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [term, ite_eq_left i.prop, neg_one_mul]
    have hplus : ∑ i : J, term i = ∑ i : J, (q i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => by simp only [term, ite_eq_right i.prop, one_mul]
    change (∑ i, term i) = _
    rw [hsplit, hminus, hplus, sub_eq_neg_add]
    simp only [hneg, hpos]
  have htarget₀ : 0 ∈ ψ.target := hzero ▸ ψ.map_source hsource
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp
    (C.symm.continuous.isOpen_preimage _ ψ.open_target) 0 (by simpa using htarget₀)
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ W V
  let B := ball (0 : Spectral.Point d) δ
  let g : Spectral.Point d → Spectral.Point d := fun y => C (ψ (y - x))
  let f : Spectral.Point d → Spectral.Point d := fun q => x + ψ.symm (C.symm q)
  have hfmap {q : Spectral.Point d} (hq : q ∈ B) : C.symm q ∈ ψ.target :=
    hball (ball_subset_ball hδ.2 hq)
  have hWmem (y : Spectral.Point d) : y ∈ W ↔ y - x ∈ ψ.source ∧ g y ∈ B := by
    constructor
    · rintro ⟨v, ⟨hv, hvB⟩, rfl⟩
      refine ⟨by rwa [add_sub_cancel_left], ?_⟩
      simpa only [g, add_sub_cancel_left, mem_preimage] using hvB
    · intro hy
      exact ⟨y - x, hy, add_sub_cancel x y⟩
  have hg (q : Spectral.Point d) (hq : q ∈ B) : g (f q) = q := by
    simp only [g, f, add_sub_cancel_left, ψ.right_inv (hfmap hq), C.apply_symm_apply]
  have hf (y : Spectral.Point d) (hy : y ∈ W) : f (g y) = y := by
    simp only [f, g, C.symm_apply_apply, ψ.left_inv ((hWmem y).mp hy).1, add_sub_cancel]
  have hfW (q : Spectral.Point d) (hq : q ∈ B) : f q ∈ W := by
    refine (hWmem _).mpr ⟨?_, ?_⟩
    · simpa only [f, add_sub_cancel_left] using ψ.map_target (hfmap hq)
    · rwa [hg q hq]
  have hfcont : ContinuousOn f B := continuousOn_const.add
    (ψ.symm.continuousOn.comp C.symm.continuous.continuousOn fun _ hq => hfmap hq)
  have hgcont : ContinuousOn g W := C.continuous.comp_continuousOn
    (ψ.continuousOn.comp (continuous_id.sub continuous_const).continuousOn
      fun y hy => ((hWmem y).mp hy).1)
  have hfzero : f 0 = x := by
    have hz : ψ.symm 0 = 0 := by simpa only [hzero] using ψ.left_inv hsource
    simp only [f, map_zero, hz, add_zero]
  have hWopen : IsOpen W := (Homeomorph.addLeft x).isOpenMap _
    (ψ.continuousOn.isOpen_inter_preimage ψ.open_source
      (C.continuous.isOpen_preimage _ isOpen_ball))
  have h0B : (0 : Spectral.Point d) ∈ B := mem_ball_self hδ.1
  have hlower (y : Spectral.Point d) (hy : y ∈ W) :
      y ∈ V ↔ ‖(e (g y)).2‖ < ‖(e (g y)).1‖ := by
    have h := hsigned (y - x) ((hWmem y).mp hy).1
    rw [add_sub_cancel, hform] at h
    change U.U y - U.U x = (2 : ℝ)⁻¹ * _ at h
    rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    change y ∈ W ∧ U.U y < U.U x ↔ _
    simp only [hy, true_and]
    constructor <;> intro hh <;> linarith only [h, hh]
  -- Transport arbitrary unions of negative directions and the corresponding closure.
  have hside (S : Set N)
      (hS : ∀ {t : ℝ}, 0 < t → ∀ n : N, t • n ∈ S ↔ n ∈ S) (hS₀ : (0 : N) ∉ S) :
      (IsConnected S → IsConnected {y ∈ V | (e (g y)).1 ∈ S}) ∧
        (S.Nonempty → x ∈ closure {y ∈ V | (e (g y)).1 ∈ S}) := by
    let A := B ∩ {q | ‖(e q).2‖ < ‖(e q).1‖ ∧ (e q).1 ∈ S}
    have hA : f '' A = {y ∈ V | (e (g y)).1 ∈ S} := by
      ext y
      constructor
      · rintro ⟨q, ⟨hq, hlt, hS⟩, rfl⟩
        refine ⟨(hlower _ (hfW q hq)).mpr ?_, ?_⟩
        · rwa [hg q hq]
        · rwa [hg q hq]
      · rintro ⟨hy, hS⟩
        exact ⟨g y, ⟨((hWmem y).mp hy.1).2, (hlower y hy.1).mp hy, hS⟩, hf y hy.1⟩
    have hcone := critical_cone_connected_and_closure e hδ.1 S hS hS₀
    rw [← hA]
    refine ⟨fun hs => (hcone.1 hs).image f (hfcont.mono inter_subset_left), ?_⟩
    intro hs
    rw [← hfzero]
    exact ((hfcont 0 h0B).mono inter_subset_left).mem_closure_image (hcone.2 hs)
  have hnonzero {y : Spectral.Point d} (hy : y ∈ V) : (e (g y)).1 ≠ 0 :=
    norm_pos_iff.mp ((norm_nonneg _).trans_lt ((hlower y hy.1).mp hy))
  have hpunctured : {y ∈ V | (e (g y)).1 ∈ ({0}ᶜ : Set N)} = V := by
    ext y
    exact ⟨And.left, fun hy => ⟨hy, hnonzero hy⟩⟩
  have hfull := hside ({0}ᶜ : Set N) (fun {t} ht n => by
    simp only [mem_compl_iff, mem_singleton_iff, smul_eq_zero, ht.ne', false_or]) (by simp)
  rw [hpunctured] at hfull
  refine ⟨hWopen, hfzero ▸ hfW 0 h0B, ?_, ?_, ?_, ?_⟩
  · intro hi
    have : IsEmpty I := Fintype.card_eq_zero_iff.mp (hindex ▸ hi)
    exact eq_empty_iff_forall_notMem.mpr fun y hy =>
      hnonzero hy (Subsingleton.elim _ _)
  · intro hi
    obtain ⟨k, hk⟩ := Fintype.card_eq_one_iff.mp (hindex ▸ hi)
    let L₁ := {y ∈ V | (e (g y)).1 k < 0}
    let L₂ := {y ∈ V | 0 < (e (g y)).1 k}
    have hnz' {y : Spectral.Point d} (hy : y ∈ V) : (e (g y)).1 k ≠ 0 := by
      intro hz
      apply hnonzero hy
      ext i
      simpa only [hk i, PiLp.zero_apply] using hz
    let a : N →L[ℝ] ℝ := EuclideanSpace.proj k
    have ha₁ : IsConnected {n : N | n k < 0} :=
      (convex_halfSpace_lt a.toLinearMap.isLinear 0).isConnected
        ⟨EuclideanSpace.single k (-1), by
          change EuclideanSpace.single k (-1) k < (0 : ℝ)
          simpa only [PiLp.single_eq_same] using neg_one_lt_zero⟩
    have ha₂ : IsConnected {n : N | 0 < n k} :=
      (convex_halfSpace_gt a.toLinearMap.isLinear 0).isConnected
        ⟨EuclideanSpace.single k 1, by
          change (0 : ℝ) < EuclideanSpace.single k 1 k
          simpa only [PiLp.single_eq_same] using zero_lt_one⟩
    have hac : ContinuousOn (fun y => (e (g y)).1 k) V :=
      a.continuous.comp_continuousOn
        ((e.continuous.comp_continuousOn (hgcont.mono inter_subset_left)).fst)
    have h₁ := hside {n | n k < 0} (fun {t} ht n => by
      change t * n k < 0 ↔ n k < 0
      simpa only [smul_eq_mul] using (smul_neg_iff_of_pos_left (b := n k) ht)) (by simp)
    have h₂ := hside {n | 0 < n k} (fun {t} ht n => by
      change 0 < t * n k ↔ 0 < n k
      exact mul_pos_iff_of_pos_left ht) (by simp)
    obtain ⟨y₁, hy₁⟩ := (h₁.1 ha₁).1
    obtain ⟨y₂, hy₂⟩ := (h₂.1 ha₂).1
    have hc₁ : L₁ = connectedComponentIn V y₁ := by
      refine ((h₁.1 ha₁).2.subset_connectedComponentIn hy₁ fun _ h => h.1).antisymm ?_
      intro y hy
      have hsub := connectedComponentIn_subset V y₁
      exact ⟨hsub hy, isPreconnected_connectedComponentIn.gt_of_ne
        (hac.mono hsub)
        (fun _ hz => hnz' (hsub hz)) ⟨y₁, mem_connectedComponentIn hy₁.1, hy₁.2⟩ hy⟩
    have hc₂ : L₂ = connectedComponentIn V y₂ := by
      refine ((h₂.1 ha₂).2.subset_connectedComponentIn hy₂ fun _ h => h.1).antisymm ?_
      intro y hy
      have hsub := connectedComponentIn_subset V y₂
      exact ⟨hsub hy, isPreconnected_connectedComponentIn.lt_of_ne
        (hac.mono hsub)
        (fun _ hz => hnz' (hsub hz)) ⟨y₂, mem_connectedComponentIn hy₂.1, hy₂.2⟩ hy⟩
    refine ⟨k, k.prop, L₁, L₂, rfl, rfl, ?_, ⟨y₁, hy₁.1, hc₁⟩, ⟨y₂, hy₂.1, hc₂⟩, ?_,
      h₁.2 ha₁.1, h₂.2 ha₂.1⟩
    · intro heq
      exact (heq ▸ hy₁ : y₁ ∈ L₂).2.not_gt hy₁.2
    · exact Subset.antisymm (fun y hy => (lt_or_gt_of_ne (hnz' hy)).imp
        (fun h => ⟨hy, h⟩) (fun h => ⟨hy, h⟩)) (union_subset (fun _ h => h.1) fun _ h => h.1)
  · intro hi
    apply hfull.1 (isConnected_compl_singleton_of_one_lt_rank ?_ 0)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace, ← hindex]
    exact_mod_cast hi
  · intro hi
    obtain ⟨k⟩ := Fintype.card_pos_iff.mp (hindex ▸ hi)
    exact hfull.2 ⟨EuclideanSpace.single k 1, by
      simp only [mem_compl_iff, mem_singleton_iff]
      intro h
      exact one_ne_zero (by
        simpa only [PiLp.single_eq_same, PiLp.zero_apply] using congrArg (fun n : N => n k) h)⟩

open Classical in
/-- A critical point has a neighborhood whose strict lower set is empty, has two components,
or is connected, according to its Hessian index. Every local side accumulates at the point. -/
theorem critical_local_lower_components {d : ℕ} (U : MorsePotential d)
    (x : Spectral.Point d) (hx : fderiv ℝ U.U x = 0) :
    let index := ((hessianMatrix U.U U.smooth x).charpoly.roots.filter (· < 0)).card;
    ∃ W : Set (Spectral.Point d), IsOpen W ∧ x ∈ W ∧
      let V := W ∩ {y | U.U y < U.U x};
      (index = 0 → V = ∅) ∧
        (index = 1 → ∃ L₁ L₂ : Set (Spectral.Point d), L₁ ≠ L₂ ∧
          (∃ y ∈ V, L₁ = connectedComponentIn V y) ∧
          (∃ y ∈ V, L₂ = connectedComponentIn V y) ∧
          V = L₁ ∪ L₂ ∧ x ∈ closure L₁ ∧ x ∈ closure L₂) ∧
        (1 < index → IsConnected V) ∧ (0 < index → x ∈ closure V) := by
  intro index
  obtain ⟨ψ, _, ν, C, hsource, hzero, _, _, _, _, _, _, _, _, _, _,
    hroots, hnz, _, hsigned, _⟩ :=
    exists_normalized_critical_chart U x hx
  obtain ⟨δ, hδ, hchart⟩ :=
    critical_local_lower_components_in_chart U x hx ψ ν C hsource hzero hroots hnz hsigned
  obtain ⟨hopen, hxW, hempty, hsides, hconn, hclosure⟩ := hchart δ ⟨hδ, le_rfl⟩
  refine ⟨_, hopen, hxW, hempty, ?_, hconn, hclosure⟩
  intro hi
  obtain ⟨_, _, L₁, L₂, _, _, hL⟩ := hsides hi
  exact ⟨L₁, L₂, hL⟩

end EyringKramer.Multiwell.Hierarchy

end
