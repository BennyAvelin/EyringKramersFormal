/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Objects
public import EyringKramer.Poisson.Green.ImplicitGraph
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Regular defining functions and graph charts

Construct a graph chart near a regular level point and apply the construction
to domains with a `C¹` boundary.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

namespace EyringKramer.Poisson.Green

/-- Membership in a frontier depends only on the germ of the set at the point. -/
theorem mem_frontier_congr {E : Type*} [TopologicalSpace E] {D S : Set E} {p : E}
    (h : ∀ᶠ x in 𝓝 p, x ∈ D ↔ x ∈ S) : p ∈ frontier D ↔ p ∈ frontier S := by
  have hcl : p ∈ closure D ↔ p ∈ closure S := by
    simp only [mem_closure_iff_frequently]
    constructor
    · intro hd
      exact (hd.and_eventually h).mono fun _ hx => hx.2.mp hx.1
    · intro hs
      exact (hs.and_eventually h).mono fun _ hx => hx.2.mpr hx.1
  have heq : D =ᶠ[𝓝 p] S := h
  simp only [frontier, Set.mem_sdiff, hcl, heq.mem_interior_iff]

/-- Near a zero of a `C¹` function with nonzero gradient, there is an orthonormal
chart in which the zero level is the graph of a globally defined `C¹` height
and the strict negative sublevel lies below it. -/
theorem exists_graph_chart_of_gradient_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (p : E) (hp : f p = 0) (hgrad : gradient f p ≠ 0) :
    ∃ Ψ : E ≃ᵃⁱ[ℝ] Chart m, ∃ h : EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiff ℝ 1 h ∧ ∀ᶠ x in 𝓝 p,
        (f x < 0 ↔ (WithLp.ofLp (Ψ x)).1 < h (WithLp.ofLp (Ψ x)).2) ∧
        (f x = 0 ↔ (WithLp.ofLp (Ψ x)).1 = h (WithLp.ofLp (Ψ x)).2) := by
  let : Fact (Module.finrank ℝ E = m + 1) := ⟨hm⟩
  let v : E := ‖gradient f p‖⁻¹ • gradient f p
  have hv : ‖v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hgrad
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  let b := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) m hv0
  let e : E ≃ₗᵢ[ℝ] Chart m := (ℝ ∙ v).orthogonalDecomposition.trans
    (LinearIsometryEquiv.withLpProdCongr 2
      (LinearIsometryEquiv.toSpanUnitSingleton v hv).symm b.repr)
  let Q := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))
  let T : (EuclideanSpace ℝ (Fin m) × ℝ) ≃L[ℝ] E :=
    ((ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin m)) ℝ).trans Q.symm).trans
      e.symm.toContinuousLinearEquiv
  have hT : T (0, 1) = v := by simp [T, Q, e]
  let H : EuclideanSpace ℝ (Fin m) × ℝ → ℝ := f ∘ T
  have hH : ContDiff ℝ 1 H := hf.comp T.contDiff
  have hH0 : H (T.symm p) = 0 := by simpa [H] using hp
  have hHpos : 0 < fderiv ℝ H (T.symm p) (0, 1) := by
    have hfp : HasFDerivAt f (fderiv ℝ f p) (T (T.symm p)) := by
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using
        (hf.differentiable one_ne_zero p).hasFDerivAt
    have hd := hfp.comp (T.symm p) T.hasFDerivAt
    have hder : fderiv ℝ H (T.symm p) (0, 1) = ‖gradient f p‖ := by
      rw [show fderiv ℝ H (T.symm p) =
        (fderiv ℝ f p).comp T.toContinuousLinearMap from by
          simpa only [ContinuousLinearEquiv.apply_symm_apply] using hd.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hT]
      rw [← inner_gradient_left]
      simp only [v, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp
    rw [hder]
    exact norm_pos_iff.mpr hgrad
  obtain ⟨h, hh, _, hchart⟩ := exists_sublevel_graph hH (T.symm p) hH0 hHpos
  refine ⟨e.toAffineIsometryEquiv, h, hh, ?_⟩
  filter_upwards [T.symm.continuous.tendsto p |>.eventually hchart] with x hx
  have hTsymm (y : E) : T.symm y = ((Q (e y)).2, (Q (e y)).1) := rfl
  simp only [H, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] at hx
  rw [hTsymm] at hx
  exact hx

/-- A domain with a regular `C¹` defining function has one-sided orthonormal graph
charts around every boundary point. -/
theorem HasC1Boundary.isGraphDomain {d m : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : HasC1Boundary D) (hm : d = m + 1) :
    IsGraphDomain (m := m) D (by simpa only [finrank_euclideanSpace_fin] using hm) := by
  refine ⟨hD.1, ?_⟩
  intro p hp
  obtain ⟨O, hO, hpO, f, hf, hgrad, hsub⟩ := hD.2.2 p hp
  obtain ⟨g, hg, _, hgf⟩ :=
    (hf.contDiffAt (hO.mem_nhds hpO)).exists_contDiff_eventuallyEq_of_finiteDimensional 1
  have hlocal : ∀ᶠ x in 𝓝 p, x ∈ D ↔ g x < 0 := by
    filter_upwards [hO.mem_nhds hpO, hgf] with x hx hxeq
    rw [hxeq]
    exact hsub x hx
  have hp0 : g p = 0 :=
    frontier_lt_subset_eq hg.continuous continuous_const ((mem_frontier_congr hlocal).mp hp)
  have hgradg : gradient g p ≠ 0 := by
    rw [hgf.gradient_eq]
    exact hgrad p hpO
  obtain ⟨Ψ, h, hh, heq⟩ := exists_graph_chart_of_gradient_ne_zero (m := m)
    (by simpa only [finrank_euclideanSpace_fin] using hm) hg p hp0 hgradg
  have hloc : ∀ᶠ x in 𝓝 p, x ∈ D ↔
      (WithLp.ofLp (Ψ x)).1 < h (WithLp.ofLp (Ψ x)).2 := by
    filter_upwards [hlocal, heq] with x hx he
    exact hx.trans he.1
  obtain ⟨V, hVsub, hV, hpV⟩ := mem_nhds_iff.mp hloc
  refine ⟨Ψ, h, hh, V, hV.mem_nhds hpV, ?_⟩
  intro x hx
  refine ⟨hVsub hx, ?_⟩
  have hfx : x ∈ frontier D ↔ x ∈ frontier
      {y | (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2} :=
    mem_frontier_congr (Filter.Eventually.mono (hV.mem_nhds hx) hVsub)
  rw [hfx]
  constructor
  · intro hxf
    exact frontier_lt_subset_eq
      (WithLp.prod_continuous_ofLp 2 ℝ (EuclideanSpace ℝ (Fin m)) |>.comp
        Ψ.continuous |>.fst)
      (hh.continuous.comp ((WithLp.prod_continuous_ofLp 2 ℝ
        (EuclideanSpace ℝ (Fin m))).comp Ψ.continuous).snd) hxf
  · intro hxeq
    change x ∈ closure {y | (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2} ∧
      x ∉ interior {y | (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2}
    constructor
    · have hcurve : ContinuousAt (fun t : ℝ =>
          Ψ.symm (WithLp.toLp 2 ((WithLp.ofLp (Ψ x)).1 - t,
            (WithLp.ofLp (Ψ x)).2))) 0 := by
        exact Ψ.symm.continuous.continuousAt.comp
          ((WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin m))).continuousAt.comp
            ((continuousAt_const.sub continuousAt_id).prodMk continuousAt_const))
      have hcurve0 : Ψ.symm (WithLp.toLp 2 ((WithLp.ofLp (Ψ x)).1 - 0,
          (WithLp.ofLp (Ψ x)).2)) = x := by
        simp only [sub_zero, Prod.mk.eta, WithLp.toLp_ofLp, Ψ.symm_apply_apply]
      -- Every neighborhood of the graph point meets the strict subgraph along the normal line.
      rw [mem_closure_iff]
      intro W hW hxW
      have hev := hcurve.eventually (hcurve0 ▸ hW.mem_nhds hxW)
      obtain ⟨t, ht0, htW⟩ := (frequently_gt_nhds (0 : ℝ)).and_eventually
        hev |>.exists
      refine ⟨_, htW, ?_⟩
      simp only [mem_ofPred_eq, Ψ.apply_symm_apply, WithLp.ofLp_toLp]
      linarith
    · intro hi
      have hlt := interior_subset hi
      exact (ne_of_lt hlt) hxeq

end EyringKramer.Poisson.Green

end
