/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Objects
public import EyringKramer.Frozen.Defs.IsSmoothBoundedDomain
import EyringKramer.Poisson.Green.Normals
import EyringKramer.Poisson.Green.Global
import EyringKramer.Poisson.Green.GlobalExtension
import EyringKramer.Lib.Geometry.CompactArea
import EyringKramer.Setting.SmoothDomainDefiningFunction
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Topology.Order.OrderClosed

/-!
# Gauss–Green on bounded domains with a regular `C¹` boundary

Gauss–Green equates the integral of the divergence over a bounded domain with the outward
flux across its boundary. Regular defining functions specify the outward normal. The proof
extends the vector field from the closure and uses orthonormal graph charts, localization,
and the Hausdorff graph area formula.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace ENNReal

namespace EyringKramer.Poisson

variable {d : ℕ}

local notation "𝓔" => EuclideanSpace ℝ (Fin d)

/-- Within an open chart where `D = {f < 0}` and the `C¹` function `f` has nonvanishing
gradient, membership in `closure D` is equivalent to `f x ≤ 0`. -/
theorem mem_closure_iff_le_of_chart {D O : Set 𝓔} {f : 𝓔 → ℝ}
    (hO : IsOpen O) (hf : ContDiffOn ℝ 1 f O)
    (hgrad : ∀ x ∈ O, gradient f x ≠ 0)
    (hside : ∀ x ∈ O, x ∈ D ↔ f x < 0) {x : 𝓔} (hx : x ∈ O) :
    x ∈ closure D ↔ f x ≤ 0 := by
  constructor
  · intro hxD
    exact TauCeti.inter_closure_subset_setOf_le (f := f) (g := fun _ => (0 : ℝ))
      hO hf.continuousOn continuousOn_const
      (Set.ext fun y => and_congr_right (hside y)) ⟨hx, hxD⟩
  · intro hxle
    by_contra hxD
    have hnonneg : ∀ y ∈ O ∩ (closure D)ᶜ, 0 ≤ f y := fun y hy =>
      le_of_not_gt fun h => hy.2 (subset_closure ((hside y hy.1).2 h))
    have hxzero := le_antisymm hxle (hnonneg x ⟨hx, hxD⟩)
    have hmin : IsLocalMin f x := by
      filter_upwards [hO.mem_nhds hx, isClosed_closure.isOpen_compl.mem_nhds hxD]
        with y hy hyD
      rw [hxzero]
      exact hnonneg y ⟨hy, hyD⟩
    exact hgrad x hx (TauCeti.gradient_eq_zero_iff.mpr hmin.fderiv_eq_zero)

/-- A smooth bounded domain satisfies `HasC1Boundary`. -/
theorem hasC1Boundary_of_isSmoothBoundedDomain {D : Set 𝓔} (hD : IsSmoothBoundedDomain D) :
    HasC1Boundary D := by
  refine ⟨hD.1, hD.2.2.1, fun p hp => ?_⟩
  obtain ⟨O, hO, hpO, f, hf, _, hdf, hside⟩ := hD.exists_open_definingFunction hp
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  exact ⟨O, hO, hpO, f, hf1.contDiffOn,
    fun x hx h => hdf x hx (TauCeti.gradient_eq_zero_iff.mp h), hside⟩

/-- If `D` has regular `C¹` boundary, its closure admits an outward unit normal. -/
theorem HasC1Boundary.exists_outwardNormal {D : Set 𝓔} (hD : HasC1Boundary D) :
    ∃ ν : 𝓔 → 𝓔, IsOutwardNormal (closure D) ν := by
  classical
  have hchart (p : frontier (closure D)) :
      ∃ v : 𝓔, ∃ O : Set 𝓔, IsOpen O ∧ (p : 𝓔) ∈ O ∧
        ∃ f : 𝓔 → ℝ, ContDiffOn ℝ 1 f O ∧ gradient f p ≠ 0 ∧
          (∀ x ∈ O, x ∈ closure D ↔ f x ≤ 0) ∧
          v = ‖gradient f p‖⁻¹ • gradient f p := by
    obtain ⟨O, hO, hpO, f, hf, hgrad, hside⟩ := hD.2.2 p
      (frontier_closure_subset p.property)
    exact ⟨_, O, hO, hpO, f, hf, hgrad p hpO,
      fun _ hx => mem_closure_iff_le_of_chart hO hf hgrad hside hx, rfl⟩
  choose v hv using hchart
  let ν (x : 𝓔) : 𝓔 := if hx : x ∈ frontier (closure D) then v ⟨x, hx⟩ else 0
  refine ⟨ν, fun x hx => ?_⟩
  simpa only [ν, dite_eq_left hx] using hv ⟨x, hx⟩

/-- On a bounded domain with regular `C¹` boundary, the integral of the divergence of a field
of class `C¹` up to the boundary equals its outward flux, the integral of `⟪F, ν⟫` against
normalized Euclidean Hausdorff measure `μHE[d - 1]` on the boundary. -/
theorem gauss_green {d : ℕ} (D : Set (EuclideanSpace ℝ (Fin d)))
    (hD : HasC1Boundary D)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hν : IsOutwardNormal (closure D) ν)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hF : ContDiffOn ℝ 1 F (closure D)) :
    (∫ x in D, (∑ i : Fin d, (fderiv ℝ F x (EuclideanSpace.single i 1)) i)) =
      ∫ x in frontier D, ⟪F x, ν x⟫ ∂μHE[d - 1] := by
  cases d with
  | zero =>
    have hclosed : IsClosed D := Set.toFinite D |>.isClosed
    have hfront : frontier D = ∅ := by
      rw [frontier, hclosed.closure_eq, hD.1.interior_eq, sdiff_self]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, integral_zero, hfront,
      setIntegral_empty]
  | succ m =>
    have hm : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 :=
      finrank_euclideanSpace_fin
    have hgraph := Green.HasC1Boundary.isGraphDomain hD (m := m) rfl
    obtain ⟨X, hX, hXc, hXF⟩ :=
      hgraph.exists_contDiff_hasCompactSupport_eqOn_closure hD.2.1 hF
    have hνchart : ∀ x ∈ frontier D,
        ∀ (Ψ : EuclideanSpace ℝ (Fin (m + 1)) ≃ᵃⁱ[ℝ] Green.Chart m)
          (h : EuclideanSpace ℝ (Fin m) → ℝ)
          (V : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          V ∈ 𝓝 x → ContDiff ℝ 1 h →
          (∀ y ∈ V,
            (y ∈ D ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
            (y ∈ frontier D ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) →
          ν x = Green.gaussGreenChartNormal Ψ h x := by
      intro x hx Ψ h V hV hh hchart
      exact Green.IsOutwardNormal.eq_chart_normal hgraph hν hx Ψ h V hV hh hchart
    have hgreen := (Green.gauss_green_graph_domain hm D hgraph X hX hXc ν hνchart).2
    have hdiv (x : EuclideanSpace ℝ (Fin (m + 1))) :
        LinearMap.trace ℝ _ (fderiv ℝ X x).toLinearMap =
          ∑ i : Fin (m + 1), (fderiv ℝ X x (EuclideanSpace.single i 1)) i := by
      rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin (m + 1)) ℝ)]
      simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
        conj_trivial, one_mul]
      rfl
    calc
      (∫ x in D, ∑ i : Fin (m + 1), (fderiv ℝ F x (EuclideanSpace.single i 1)) i) =
          ∫ x in D, LinearMap.trace ℝ _ (fderiv ℝ X x).toLinearMap := by
        apply setIntegral_congr_fun hD.1.measurableSet
        intro x hx
        dsimp only
        rw [hdiv]
        have heq : X =ᶠ[𝓝 x] F :=
          (hXF.mono subset_closure).eventuallyEq_of_mem (hD.1.mem_nhds hx)
        rw [heq.fderiv_eq]
      _ = ∫ x in frontier D, ⟪X x, ν x⟫ ∂μHE[m] := hgreen
      _ = ∫ x in frontier D, ⟪F x, ν x⟫ ∂μHE[(m + 1) - 1] := by
        simp only [Nat.add_sub_cancel]
        apply setIntegral_congr_fun isClosed_frontier.measurableSet
        intro x hx
        dsimp only
        rw [hXF (frontier_subset_closure hx)]

/-- A compact `C¹` hypersurface is measurable and has finite normalized Euclidean Hausdorff
measure `μHE[d - 1]`. -/
theorem compact_hypersurface_finite_area {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d)))
    (hc : IsCompact S) (hS : IsC1Hypersurface S) : MeasurableSet S ∧ μHE[d - 1] S < ∞ :=
  ⟨hS.1.measurableSet, EyringKramer.hausdorffMeasure_compact_piece_lt_top S hS S hc Subset.rfl⟩

end EyringKramer.Poisson

end
