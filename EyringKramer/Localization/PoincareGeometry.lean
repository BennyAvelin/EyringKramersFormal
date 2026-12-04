/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.IsSmoothBoundedDomain
import TauCeti.Analysis.InnerProductSpace.LinearIsometry

/-! # Lipschitz charts of smooth bounded domains

The implicit function theorem turns each regular local defining function into a Lipschitz
boundary graph. Orthogonal coordinates use Tau Ceti's
`lineOrthogonalIsometry` (The Tau Ceti contributors, Apache 2.0).
-/

public noncomputable section

namespace EyringKramer.Localization
open Filter Topology Set Metric
open scoped ContDiff NNReal

private theorem local_sublevel_graph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : E × ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (h0 : f (0, 0) = 0)
    (hn : fderiv ℝ f (0, 0) (0, 1) < 0) :
    ∃ (γ : E → ℝ) (K : ℝ≥0) (a b : ℝ),
      LipschitzWith K γ ∧ 0 < a ∧ 0 < b ∧ γ 0 = 0 ∧
      ∀ y, ‖y‖ < b → ∀ t, |t| < a → (f (y, t) < 0 ↔ γ y < t) := by
  let A := fderiv ℝ f (0, 0) ∘L ContinuousLinearMap.inr ℝ E ℝ
  have hA1 : A 1 ≠ 0 := ne_of_lt hn
  have hA : A.IsInvertible := by
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := (A 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · apply ContinuousLinearMap.ext
      intro t
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [show (A 1)⁻¹ * t = ((A 1)⁻¹ * t) • (1 : ℝ) by simp,
        map_smul, smul_eq_mul]
      field_simp
    · apply ContinuousLinearMap.ext
      intro t
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      rw [show t = t • (1 : ℝ) by simp, map_smul, smul_eq_mul]
      field_simp
      simp
  let ψ := hf.contDiffAt.implicitFunction one_ne_zero hA
  have hψ0 : ψ 0 = 0 := hf.contDiffAt.implicitFunction_apply_self one_ne_zero hA
  have hψroot : ∀ᶠ y in 𝓝 (0 : E), f (y, ψ y) = 0 := by
    simpa only [h0] using hf.contDiffAt.eventually_apply_implicitFunction one_ne_zero hA
  have hψd := hf.contDiffAt.hasStrictFDerivAt_implicitFunction one_ne_zero hA
  obtain ⟨K, V, hV, hKV⟩ := hψd.exists_lipschitzOnWith
  obtain ⟨γ, hγ, heq⟩ := hKV.extend_real
  have hneg : ∀ᶠ z in 𝓝 (0 : E × ℝ), fderiv ℝ f z (0, 1) < 0 :=
    (hf.continuous_fderiv one_ne_zero).continuousAt.clm_apply continuousAt_const
      |>.eventually_lt_const hn
  obtain ⟨U, hU, I, hI, hUI⟩ := mem_nhds_prod_iff.mp hneg
  obtain ⟨a, ha, hIa⟩ := Metric.mem_nhds_iff.mp hI
  have hψI : ∀ᶠ y in 𝓝 (0 : E), |ψ y| < a := by
    have hc : ContinuousAt ψ 0 := hψd.continuousAt
    have := hc (by simpa only [hψ0] using ball_mem_nhds (0 : ℝ) ha)
    change ∀ᶠ y in 𝓝 (0 : E), ψ y ∈ ball 0 a at this
    simpa only [mem_ball, dist_zero_right, Real.norm_eq_abs] using this
  obtain ⟨b, hb, hball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (Filter.inter_mem hU hV) (Filter.inter_mem hψroot hψI))
  refine ⟨γ, K, a, b, hγ, ha, hb, ?_, ?_⟩
  · exact (heq (mem_of_mem_nhds hV)).symm.trans hψ0
  intro y hy t ht
  have hyB : y ∈ ball (0 : E) b := by simpa using hy
  obtain ⟨⟨hyU, hyV⟩, hyroot, hyI⟩ := hball hyB
  change f (y, ψ y) = 0 at hyroot
  change |ψ y| < a at hyI
  change f (y, t) < 0 ↔ γ y < t
  rw [← heq hyV]
  change f (y, t) < 0 ↔ ψ y < t
  have hanti : StrictAntiOn (fun s : ℝ => f (y, s)) (Ioo (-a) a) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · exact (hf.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    intro s hs
    have hsI : s ∈ I := hIa (by
      simpa only [interior_Ioo, mem_Ioo, mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_lt] using hs)
    have hd : HasDerivAt (fun t : ℝ => f (y, t))
        (fderiv ℝ f (y, s) (0, 1)) s :=
      (hf.differentiable one_ne_zero (y, s)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))
    rw [hd.deriv]
    exact hUI ⟨hyU, hsI⟩
  have htI : t ∈ Ioo (-a) a := abs_lt.mp ht
  have hpI : ψ y ∈ Ioo (-a) a := abs_lt.mp hyI
  simpa only [hyroot] using hanti.lt_iff_gt htI hpI
open scoped InnerProductSpace

private theorem smooth_domain_charts {d : ℕ} (hd : 1 ≤ d)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (x : EuclideanSpace ℝ (Fin d))
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : W ∈ 𝓝 x)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ0 : φ x = 0) (hφn : fderiv ℝ φ x ≠ 0)
    (hQ : ∀ y ∈ W, (y ∈ Q ↔ φ y < 0)) :
    ∃ (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
      (γ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (K : ℝ≥0) (a b : ℝ),
      e x = 0 ∧ LipschitzWith K γ ∧ 0 < a ∧ 0 < b ∧ γ 0 = 0 ∧
      ∀ z, |z.fst| < a → ‖z.snd‖ < b → (e.symm z ∈ Q ↔ γ z.snd < z.fst) := by
  let F := EuclideanSpace ℝ (Fin d)
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let L := fderiv ℝ φ x
  let v : F := (InnerProductSpace.toDual ℝ F).symm L
  have hv : v ≠ 0 := by
    intro h
    apply hφn
    exact (InnerProductSpace.toDual ℝ F).symm.injective (by simpa [v] using h)
  let ν : F := - ‖v‖⁻¹ • v
  have hν : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hLν : L ν < 0 := by
    have he : L ν = ⟪v, ν⟫_ℝ := (InnerProductSpace.toDual_symm_apply).symm
    rw [he, show ν = - ‖v‖⁻¹ • v from rfl, inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (inv_pos.mpr hp)) (sq_pos_of_pos hp)
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.mp (by rw [hν]; exact one_ne_zero)
  have instOrthogonalFinrank : Fact (Module.finrank ℝ F = (d - 1) + 1) := ⟨by
    dsimp [F]
    simp only [finrank_euclideanSpace, Fintype.card_fin]
    omega⟩
  let B : (ℝ ∙ ν)ᗮ ≃ₗᵢ[ℝ] E :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton (d - 1) hν0).repr
  let A : WithLp 2 (ℝ × E) ≃ₗᵢ[ℝ] F :=
    (LinearIsometryEquiv.withLpProdCongr 2 (.refl ℝ ℝ) B.symm).trans
      (TauCeti.lineOrthogonalIsometry ν hν)
  have hAν : A (WithLp.toLp 2 (1, 0)) = ν := by
    simp [A, LinearIsometryEquiv.withLpProdCongr_apply]
  let e : F ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E) :=
    (AffineIsometryEquiv.vaddConst ℝ x).symm.trans A.symm.toAffineIsometryEquiv
  have he0 : e x = 0 := by simp [e]
  have hes : ∀ z, e.symm z = A z + x := by intro z; rfl
  let T : E × ℝ →L[ℝ] F := A.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
      (ContinuousLinearEquiv.prodComm ℝ E ℝ).toContinuousLinearMap)
  let f : E × ℝ → ℝ := fun z => φ (T z + x)
  have hT : ∀ y t, T (y, t) = A (WithLp.toLp 2 (t, y)) := fun _ _ => rfl
  have hf : ContDiff ℝ 1 f := hφ.comp (T.contDiff.add contDiff_const)
  have hf0 : f (0, 0) = 0 := by
    simpa only [f, show (0, 0) = (0 : E × ℝ) from rfl, map_zero, zero_add] using hφ0
  have hfn : fderiv ℝ f (0, 0) (0, 1) < 0 := by
    have hf' : HasFDerivAt f (L.comp T) (0, 0) := by
      have hTx : T (0, 0) + x = x := by
        rw [show (0, 0) = (0 : E × ℝ) from rfl, map_zero, zero_add]
      have hφ' : HasFDerivAt φ L (T (0, 0) + x) := by
        rw [hTx]
        exact (hφ.differentiable one_ne_zero x).hasFDerivAt
      exact hφ'.comp (0, 0) (T.hasFDerivAt.add_const x)
    rw [hf'.fderiv, ContinuousLinearMap.comp_apply, hT, hAν]
    exact hLν
  obtain ⟨γ, K, a, b, hγ, ha, hb, hγ0, hgraph⟩ := local_sublevel_graph hf hf0 hfn
  have hpre : e.symm ⁻¹' W ∈ 𝓝 0 := by
    have : ContinuousAt e.symm 0 := e.symm.continuous.continuousAt
    exact this (by simpa only [← he0, e.symm_apply_apply] using hW)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hpre
  refine ⟨e, γ, K, min a (r / 2), min b (r / 2), he0, hγ,
    lt_min ha (half_pos hr), lt_min hb (half_pos hr), hγ0, ?_⟩
  intro z hza hzb
  have hz : z ∈ ball 0 r := by
    have hn : ‖z‖ ^ 2 = ‖z.fst‖ ^ 2 + ‖z.snd‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 z
    rw [mem_ball, dist_zero_right]
    have hfst : ‖z.fst‖ < r / 2 := by
      rw [Real.norm_eq_abs]
      exact hza.trans_le (min_le_right _ _)
    have hsnd : ‖z.snd‖ < r / 2 := hzb.trans_le (min_le_right _ _)
    nlinarith [norm_nonneg z.fst, norm_nonneg z.snd, norm_nonneg z]
  rw [hQ _ (hball hz)]
  exact hgraph z.snd (hzb.trans_le (min_le_left _ _)) z.fst
    (hza.trans_le (min_le_left _ _))

/-- Regular smooth defining functions give Lipschitz boundary graphs, including in dimension one. -/
theorem exists_lipschitz_charts_of_smooth_domain {d : ℕ} (hd : 1 ≤ d)
    {Q : Set (EuclideanSpace ℝ (Fin d))} (hQ : IsSmoothBoundedDomain Q) :
    ∀ x ∈ frontier Q,
      ∃ (e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ]
          WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))
        (γ : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (K : ℝ≥0) (a b : ℝ),
        e x = 0 ∧ LipschitzWith K γ ∧ 0 < a ∧ 0 < b ∧ γ 0 = 0 ∧
        ∀ z, |z.fst| < a → ‖z.snd‖ < b → (e.symm z ∈ Q ↔ γ z.snd < z.fst) := by
  intro x hx
  obtain ⟨W, hW, φ, hφ, hφn, hmem⟩ := hQ.2.2.2 x hx
  have hxn : x ∉ Q := by
    simpa only [hQ.1.interior_eq] using hx.2
  have hnonneg : 0 ≤ φ x := le_of_not_gt fun h =>
    hxn ((hmem x (mem_of_mem_nhds hW)).mpr h)
  have hnonpos : φ x ≤ 0 := by
    by_contra ht
    have hp : 0 < φ x := lt_of_not_ge ht
    have hpos : {y | 0 < φ y} ∈ 𝓝 x := hφ.continuous.continuousAt
      (Ioi_mem_nhds hp)
    obtain ⟨y, hy, hyQ⟩ := mem_closure_iff_nhds.mp (frontier_subset_closure hx)
      (W ∩ {y | 0 < φ y}) (inter_mem hW hpos)
    exact (not_lt_of_ge hy.2.le) ((hmem y hy.1).mp hyQ)
  exact smooth_domain_charts hd x hW (hφ.of_le (by simp))
    (le_antisymm hnonpos hnonneg) (hφn x (mem_of_mem_nhds hW)) hmem

end EyringKramer.Localization

end
