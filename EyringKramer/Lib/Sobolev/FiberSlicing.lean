/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Sobolev.Product
public import EyringKramer.Lib.Sobolev.Pullback

/-! # The fundamental theorem on Sobolev chart fibers

Pulling back a Sobolev function along a nonsingular chart reduces the fundamental theorem
to one-dimensional fibers. Prescribed almost-everywhere values near the end faces give the
endpoints of the absolutely continuous representatives.
-/

public noncomputable section

open MeasureTheory Set TopologicalSpace Filter EyringKramer
open scoped InnerProductSpace RealInnerProductSpace ENNReal

/-- A locally `H¹` function pulls back to `H¹` on the open product of an interval and a
relatively compact cross-section under an injective nonsingular `C¹` chart defined
near the closed product. For almost every fiber, the pullback has an absolutely
continuous representative whose derivative is the pulled-back weak gradient applied
to the chart velocity. Almost-everywhere constant values near the two end faces give
its endpoint values, and the derivative integrates to their difference. -/
theorem EyringKramer.sobolev_chart_fiber_fundamental_theorem {d : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
    (a b : ℝ) (hab : a < b) (D : Set Y) (hD : IsOpen D) (hDc : IsCompact (closure D))
    (W : Set (ℝ × Y)) (hW : IsOpen W) (hbox : Icc a b ×ˢ closure D ⊆ W)
    (Ψ : ℝ × Y → EuclideanSpace ℝ (Fin d)) (hΨ : ContDiffOn ℝ 1 Ψ W) (hinj : InjOn Ψ W)
    (hderiv : ∀ q ∈ W, ∃ L : (ℝ × Y) ≃L[ℝ] EuclideanSpace ℝ (Fin d),
      HasFDerivAt Ψ (L : (ℝ × Y) →L[ℝ] EuclideanSpace ℝ (Fin d)) q)
    (A B : Set (EuclideanSpace ℝ (Fin d))) (hA : IsOpen A) (hB : IsOpen B)
    (hendA : ∀ y ∈ closure D, Ψ (a, y) ∈ A) (hendB : ∀ y ∈ closure D, Ψ (b, y) ∈ B)
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (hu : IsWeakGradient u g)
    (hu2 : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → MemLp u 2 (volume.restrict K))
    (hg2 : ∀ K : Set (EuclideanSpace ℝ (Fin d)), IsCompact K → MemLp g 2 (volume.restrict K))
    (cA cB : ℝ) (huA : ∀ᵐ x ∂volume.restrict A, u x = cA)
    (huB : ∀ᵐ x ∂volume.restrict B, u x = cB) :
    MemH1On (u ∘ Ψ) (fun q => (innerSL ℝ (g (Ψ q))).comp (fderiv ℝ Ψ q))
      (Ioo a b ×ˢ D) ∧
    ∀ᵐ y ∂volume.restrict D, ∃ v : ℝ → ℝ, AbsolutelyContinuousOnInterval v a b ∧
      v =ᵐ[volume.restrict (Icc a b)] (fun t => u (Ψ (t, y))) ∧
      (∀ᵐ t ∂volume.restrict (Ioo a b),
        HasDerivAt v ⟪g (Ψ (t, y)), fderiv ℝ Ψ (t, y) (1, 0)⟫ t) ∧
      v a = cA ∧ v b = cB ∧
      (∫ t in a..b, ⟪g (Ψ (t, y)), fderiv ℝ Ψ (t, y) (1, 0)⟫) = cB - cA := by
  let : (volume : Measure (ℝ × Y)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  rcases D.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp [MemH1On, HasWeakDifferentialOn, LocallyIntegrableOn]
  obtain ⟨e, he⟩ := hderiv (a, y)
    (hbox ⟨left_mem_Icc.2 hab.le, subset_closure hy⟩)
  have hΩc : IsCompact (closure (Ioo a b ×ˢ D)) := by
    rw [closure_prod_eq, closure_Ioo hab.ne]
    exact isCompact_Icc.prod hDc
  have hΩW : closure (Ioo a b ×ˢ D) ⊆ W := by
    rw [closure_prod_eq, closure_Ioo hab.ne]
    exact hbox
  have hp := hu.memH1On_comp e hu2 hg2 hW (isOpen_Ioo.prod hD) hΩc hΩW
    hΨ hderiv
  let SA : Set (ℝ × Y) := W ∩ Ψ ⁻¹' A
  let SB : Set (ℝ × Y) := W ∩ Ψ ⁻¹' B
  have hSA : IsOpen SA := hΨ.continuousOn.isOpen_inter_preimage hW hA
  have hSB : IsOpen SB := hΨ.continuousOn.isOpen_inter_preimage hW hB
  have hvalA : ∀ᵐ q ∂volume.restrict SA, (u ∘ Ψ) q = cA :=
    ae_comp_chart e hSA (hΨ.mono inter_subset_left) (hinj.mono inter_subset_left)
      (fun q hq => hderiv q hq.1) (fun _ hq => hq.2) huA
  have hvalB : ∀ᵐ q ∂volume.restrict SB, (u ∘ Ψ) q = cB :=
    ae_comp_chart e hSB (hΨ.mono inter_subset_left) (hinj.mono inter_subset_left)
      (fun q hq => hderiv q hq.1) (fun _ hq => hq.2) huB
  have hfaceA : ∀ y ∈ D, (a, y) ∈ SA := fun y hy =>
    ⟨hbox ⟨left_mem_Icc.2 hab.le, subset_closure hy⟩, hendA y (subset_closure hy)⟩
  have hfaceB : ∀ y ∈ D, (b, y) ∈ SB := fun y hy =>
    ⟨hbox ⟨right_mem_Icc.2 hab.le, subset_closure hy⟩, hendB y (subset_closure hy)⟩
  refine ⟨hp, ?_⟩
  simpa only [Function.comp_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply] using
    hp.fiber_fundamental_theorem hab hD hDc hSA hSB hfaceA hfaceB hvalA hvalB

end
