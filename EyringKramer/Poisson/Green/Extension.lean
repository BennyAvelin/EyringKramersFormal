/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Green.Charts
public import TauCeti.Analysis.Sobolev.Trace.Reflection.HalfSpace

/-!
# Extending one-sided fields in graph charts

Use half-space reflection in a graph chart to extend a one-sided `C¹` map locally.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped Manifold

namespace EyringKramer.Poisson.Green

/-- A map that is `C¹` on `closure D` agrees there near a frontier point `z` with a
globally defined `C¹` map, provided `D` and its frontier have a one-sided `C¹`
graph description near `z`. -/
theorem exists_contDiff_eventuallyEq_on_closure
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {D : Set E} {z : E} (hz : z ∈ frontier D)
    (Ψ : E ≃ᵃⁱ[ℝ] Chart m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    (hh : ContDiff ℝ 1 h) {V : Set E} (hV : IsOpen V) (hzV : z ∈ V)
    (hchart : ∀ x ∈ V,
      (x ∈ D ↔ (WithLp.ofLp (Ψ x)).1 < h (WithLp.ofLp (Ψ x)).2) ∧
      (x ∈ frontier D ↔ (WithLp.ofLp (Ψ x)).1 = h (WithLp.ofLp (Ψ x)).2))
    {f : E → F} (hf : ContDiffOn ℝ 1 f (closure D)) :
    ∃ g : E → F, ContDiff ℝ 1 g ∧
      ∀ᶠ x in 𝓝 z, x ∈ closure D → g x = f x := by
  let Q := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))
  let χ : ℝ × EuclideanSpace ℝ (Fin m) → E :=
    fun w => Ψ.symm (Q.symm (h w.2 - w.1, w.2))
  let ψ : E → ℝ × EuclideanSpace ℝ (Fin m) :=
    fun x => (h (Q (Ψ x)).2 - (Q (Ψ x)).1, (Q (Ψ x)).2)
  have hχ : ContDiff ℝ 1 χ := by
    exact Ψ.symm.toAffineIsometry.toContinuousAffineMap.contDiff.comp (Q.symm.contDiff.comp
      (((hh.comp contDiff_snd).sub contDiff_fst).prodMk contDiff_snd))
  have hψ : ContDiff ℝ 1 ψ := by
    exact ((hh.comp (Q.contDiff.comp Ψ.toAffineIsometry.toContinuousAffineMap.contDiff).snd).sub
      (Q.contDiff.comp Ψ.toAffineIsometry.toContinuousAffineMap.contDiff).fst).prodMk
        (Q.contDiff.comp Ψ.toAffineIsometry.toContinuousAffineMap.contDiff).snd
  have hχψ (x : E) : χ (ψ x) = x := by
    change Ψ.symm (Q.symm (h (Q (Ψ x)).2 - (h (Q (Ψ x)).2 - (Q (Ψ x)).1),
      (Q (Ψ x)).2)) = x
    rw [sub_sub_cancel]
    exact (congrArg Ψ.symm (Q.symm_apply_apply (Ψ x))).trans (Ψ.symm_apply_apply x)
  have hcl (x : E) (hx : x ∈ V) :
      x ∈ closure D ↔ (Q (Ψ x)).1 ≤ h (Q (Ψ x)).2 := by
    exact mem_closure_iff_of_graph_chart Ψ h hchart hx
  have hz0 : ψ z = (0, (Q (Ψ z)).2) := by
    apply Prod.ext
    · exact sub_eq_zero.mpr ((hchart z hzV).2.mp hz).symm
    · rfl
  have hmaps : MapsTo χ
      (TauCeti.HalfSpaceExtension.upperHalfSpace _ ∩ χ ⁻¹' V) (closure D) := by
    intro w hw
    apply (hcl _ hw.2).mpr
    have hw0 := TauCeti.HalfSpaceExtension.mem_upperHalfSpace.mp hw.1
    simpa [χ, Q] using sub_le_self (h w.2) hw0
  have hcomp : ContDiffOn ℝ 1 (f ∘ χ)
      (TauCeti.HalfSpaceExtension.upperHalfSpace _ ∩ χ ⁻¹' V) :=
    hf.comp hχ.contDiffOn hmaps
  obtain ⟨G, hG, hGf⟩ :=
    TauCeti.HalfSpaceExtension.exists_local_contDiff_extension_halfSpace 1 (f ∘ χ)
      (hV.preimage hχ.continuous) hcomp (Q (Ψ z)).2 (by
        rw [← hz0, mem_preimage, hχψ]
        exact hzV)
  refine ⟨G ∘ ψ, hG.comp hψ, ?_⟩
  have ht : Tendsto ψ (𝓝 z) (𝓝 (0, (Q (Ψ z)).2)) :=
    hz0 ▸ hψ.continuous.tendsto z
  filter_upwards [ht.eventually hGf, hV.mem_nhds hzV] with x hx hxV hxD
  have hx0 : 0 ≤ (ψ x).1 := sub_nonneg.mpr ((hcl x hxV).mp hxD)
  simpa only [Function.comp_apply, hχψ] using hx hx0

end EyringKramer.Poisson.Green

end
