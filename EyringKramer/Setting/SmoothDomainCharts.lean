/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Setting.SmoothDomainDefiningFunction
public import TauCeti.Analysis.Sobolev.LipschitzDomain.ContDiff
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure
import EyringKramer.Setting.DefiningFunctionGraph
import TauCeti.Analysis.InnerProductSpace.LinearIsometry

/-!
# Lipschitz charts for smooth domains

The implicit function theorem solves a defining function in an inward unit direction.
In rigid coordinates the domain lies locally above a graph that is `C¹` at the chart
center. These charts give the Lipschitz-domain condition in positive dimension and
finite codimension-one surface measure of the frontier.
-/

public noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped RealInnerProductSpace

namespace EyringKramer

private theorem exists_unit_apply_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : F →L[ℝ] ℝ) (hA : A ≠ 0) : ∃ v : F, ‖v‖ = 1 ∧ A v < 0 := by
  obtain ⟨w, hw⟩ : ∃ w, A w ≠ 0 := by
    by_contra! h
    exact hA (ContinuousLinearMap.ext h)
  obtain ⟨w, hw⟩ : ∃ w, A w < 0 := by
    rcases lt_or_gt_of_ne hw with h | h
    · exact ⟨w, h⟩
    · exact ⟨-w, by simpa only [map_neg, neg_lt_zero] using h⟩
  have hwne : w ≠ 0 := by
    intro h
    simp only [h, map_zero, lt_self_iff_false] at hw
  refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hwne, ?_⟩
  rw [map_smul, smul_eq_mul]
  exact mul_neg_of_pos_of_neg (inv_pos.2 (norm_pos_iff.2 hwne)) hw

/-- A smooth bounded domain admits local `C¹` graphs in rigid coordinates. -/
theorem IsSmoothBoundedDomain.exists_contDiffAt_graph {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hD : IsSmoothBoundedDomain D)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ frontier D) :
    ∃ (e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃⁱ[ℝ]
        WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)))
      (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (a b : ℝ),
      e x = 0 ∧ 0 < a ∧ 0 < b ∧ ψ 0 = 0 ∧ ContDiffAt ℝ 1 ψ 0 ∧
        ∀ z ∈ TauCeti.normalCylinder a b, (e.symm z ∈ D ↔ ψ z.snd < z.fst) := by
  let F := EuclideanSpace ℝ (Fin (n + 1))
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨V, hV, hxV, φ, hφ, hφx, hder, hdef⟩ :=
    hD.exists_open_definingFunction hx
  obtain ⟨v, hv, hAv⟩ := exists_unit_apply_neg (fderiv ℝ φ x) (hder x hxV)
  obtain ⟨O, hO⟩ := TauCeti.exists_orthogonalLineEuclideanIsometry
    (n := n) (by simp only [F, finrank_euclideanSpace, Fintype.card_fin] :
      Module.finrank ℝ F = n + 1) v hv
  have hOnormal : O (WithLp.toLp 2 ((0 : E), (1 : ℝ))) = v := by
    apply eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℝ)
    · simp only [O.norm_map, WithLp.norm_toLp_snd, norm_one, hv, le_refl]
    · simpa only [real_inner_comm, hv, one_pow, RCLike.re_to_real] using hO (0, 1)
  let C : (E × ℝ) ≃L[ℝ] F :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.trans O.toContinuousLinearEquiv
  let q := O.toAffineIsometryEquiv.trans (AffineIsometryEquiv.vaddConst ℝ x)
  let e := q.symm.trans
    (LinearIsometryEquiv.withLpProdComm 2 ℝ E ℝ).toAffineIsometryEquiv
  have hq (y : E) (t : ℝ) :
      e.symm (WithLp.toLp 2 (t, y)) = C (y, t) + x := by
    rfl
  have hex : e x = 0 := by
    simp [e, q]
  let f : E × ℝ → ℝ := fun p => φ (C p + x)
  have hf : ContDiff ℝ 1 f :=
    (hφ.of_le (by simp)).comp (C.contDiff.add contDiff_const)
  have hf0 : f 0 = 0 := by simpa only [f, map_zero, zero_add] using hφx
  have hdf : fderiv ℝ f 0 = (fderiv ℝ φ x).comp (C : E × ℝ →L[ℝ] F) := by
    have hd := ((hφ.differentiable (by simp) (C 0 + x)).hasFDerivAt).comp (0 : E × ℝ)
      (C.hasFDerivAt.add_const x)
    simpa only [f, Function.comp_def, map_zero, zero_add] using hd.fderiv
  have hpartial : fderiv ℝ f 0 (0, 1) < 0 := by
    rw [hdf, ContinuousLinearMap.comp_apply]
    change fderiv ℝ φ x (O (WithLp.toLp 2 (0, 1))) < 0
    rwa [hOnormal]
  obtain ⟨ψ, a, b, ha, hb, hψ0, hψ, hgraph⟩ :=
    exists_sublevel_graph_of_partial_neg hf hf0 hpartial
  have he0 : e.symm 0 = x := by rw [← hex, e.symm_apply_apply]
  have hpre : e.symm ⁻¹' V ∈ 𝓝 (0 : WithLp 2 (ℝ × E)) := by
    apply e.symm.continuous.continuousAt.preimage_mem_nhds
    rw [he0]
    exact hV.mem_nhds hxV
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hpre
  let a' := min a (r / 4)
  let b' := min b (r / 4)
  have ha' : 0 < a' := lt_min ha (by positivity)
  have hb' : 0 < b' := lt_min hb (by positivity)
  refine ⟨e, ψ, a', b', hex, ha', hb', hψ0, hψ, ?_⟩
  intro z hz
  have hzold := TauCeti.normalCylinder_mono (min_le_left a (r / 4))
    (min_le_left b (r / 4)) hz
  have hzV : e.symm z ∈ V := by
    apply hrV
    apply (ball_subset_ball (show a' + b' ≤ r by
      dsimp only [a', b']
      linarith [min_le_right a (r / 4), min_le_right b (r / 4)]))
    exact TauCeti.normalCylinder_subset_ball a' b' hz
  rw [hdef _ hzV]
  obtain ⟨htlo, hthi, hy⟩ := (TauCeti.mem_normalCylinder.1 hzold)
  have hfg := hgraph z.snd (by simpa only [mem_ball_zero_iff] using hy)
    z.fst ⟨htlo, hthi⟩
  have hqz : e.symm z = C (z.snd, z.fst) + x := by
    convert hq z.snd z.fst using 1
    congr 1
  rw [hqz]
  exact hfg

/-- Every positive-dimensional smooth bounded domain is a Tau Ceti Lipschitz domain. -/
theorem IsSmoothBoundedDomain.isLipschitzDomain {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hD : IsSmoothBoundedDomain D) :
    D.IsLipschitzDomain (EuclideanSpace ℝ (Fin n)) :=
  TauCeti.isLipschitzDomain_of_contDiffAt fun _ hx => hD.exists_contDiffAt_graph hx

/-- The frontier of a smooth bounded domain in dimension `d` has finite Euclidean
Hausdorff measure `μHE[d - 1]`. -/
theorem IsSmoothBoundedDomain.euclideanHausdorffMeasure_frontier_lt_top {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsSmoothBoundedDomain D) :
    (μHE[d - 1]) (frontier D) < ⊤ := by
  cases d with
  | zero =>
    rw [(isClopen_discrete D).frontier_eq, measure_empty]
    exact ENNReal.zero_lt_top
  | succ n =>
    simpa using hD.isLipschitzDomain.euclideanHausdorffMeasure_frontier_lt_top hD.2.2.1

end EyringKramer

end
