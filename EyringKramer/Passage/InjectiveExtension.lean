/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Injective extension near a compact core

Local invertibility gives local injectivity; compactness
upgrades injectivity on the core to injectivity on a neighborhood. The derivative
and its inverse are continuous on the compact core, giving the two uniform bounds.
-/

public section

open Set Filter Topology

namespace EyringKramer

/-- A smooth map with invertible differential, injective on a compact core, remains
injective and locally invertible on an open neighborhood, with uniform differential bounds. -/
theorem exists_open_injOn_of_injOn_isCompact {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {Ψ : E → F} {K : Set E} (hK : IsCompact K)
    (hsmooth : ∀ q ∈ K, ∃ W ∈ 𝓝 q, ContDiffOn ℝ (⊤ : ℕ∞) Ψ W)
    (hinj : InjOn Ψ K)
    (hder : ∀ q ∈ K, ∃ L : E ≃L[ℝ] F, HasFDerivAt Ψ (L : E →L[ℝ] F) q) :
    ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ ContDiffOn ℝ (⊤ : ℕ∞) Ψ W ∧ InjOn Ψ W ∧
      (∀ q ∈ W, ∃ L : E ≃L[ℝ] F, HasFDerivAt Ψ (L : E →L[ℝ] F) q) ∧
      ∃ C : ℝ, ∀ q ∈ K, ‖fderiv ℝ Ψ q‖ ≤ C ∧
        ∀ v, ‖v‖ ≤ C * ‖fderiv ℝ Ψ q v‖ := by
  have hAt (q : E) (hq : q ∈ K) : ContDiffAt ℝ (⊤ : ℕ∞) Ψ q := by
    obtain ⟨W, hW, hsm⟩ := hsmooth q hq
    exact hsm.contDiffAt hW
  -- The interior is needed: smoothness at a point alone need not give a single
  -- neighborhood on which all orders of derivatives exist.
  let U : Set E := interior {q | ContDiffAt ℝ (⊤ : ℕ∞) Ψ q}
  have hU : IsOpen U := isOpen_interior
  have hKU : K ⊆ U := by
    intro q hq
    obtain ⟨W, hW, hsm⟩ := hsmooth q hq
    apply mem_interior_iff_mem_nhds.mpr
    refine mem_of_superset (interior_mem_nhds.mpr hW) fun p hp => ?_
    exact hsm.contDiffAt (mem_of_superset (isOpen_interior.mem_nhds hp) interior_subset)
  have hsmU : ContDiffOn ℝ (⊤ : ℕ∞) Ψ U :=
    fun _ hq => (interior_subset hq).contDiffWithinAt
  have hdc : ContinuousOn (fderiv ℝ Ψ) U :=
    hsmU.continuousOn_fderiv_of_isOpen hU (by simp)
  have hinvK (q : E) (hq : q ∈ K) : (fderiv ℝ Ψ q).IsInvertible := by
    obtain ⟨L, hL⟩ := hder q hq
    exact ⟨L, hL.fderiv.symm⟩
  let V := U ∩ (fderiv ℝ Ψ) ⁻¹' {L | L.IsInvertible}
  have hV : IsOpen V :=
    hdc.isOpen_inter_preimage hU ContinuousLinearMap.isOpen_setOfPred_isInvertible
  have hKV : K ⊆ V := fun q hq => ⟨hKU hq, hinvK q hq⟩
  obtain ⟨T, hT, hKT, hinjT⟩ := hinj.exists_isOpen_superset hK
    (fun q hq => (hAt q hq).continuousAt) (fun q hq => by
      obtain ⟨L, hL⟩ := hder q hq
      let e := (hAt q hq).toOpenPartialHomeomorph Ψ hL (by simp)
      refine ⟨e.source, e.open_source.mem_nhds ?_, ?_⟩
      · exact (hAt q hq).mem_toOpenPartialHomeomorph_source hL (by simp)
      · exact e.injOn)
  have hdcK : ContinuousOn (fderiv ℝ Ψ) K := hdc.mono hKU
  have hicK : ContinuousOn (fun q => (fderiv ℝ Ψ q).inverse) K := by
    intro q hq
    exact ((hinvK q hq).contDiffAt_map_inverse (n := 0)).continuousAt.comp_continuousWithinAt
      (hdcK q hq)
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn hdcK
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn hicK
  refine ⟨T ∩ V, hT.inter hV, fun q hq => ⟨hKT hq, hKV hq⟩,
    hsmU.mono (fun _ hq => hq.2.1), hinjT.mono inter_subset_left, ?_, max C₁ C₂, ?_⟩
  · intro q hq
    obtain ⟨L, hL⟩ := hq.2.2
    refine ⟨L, ?_⟩
    rw [hL]
    exact ((hsmU.contDiffAt (hU.mem_nhds hq.2.1)).differentiableAt (by simp)).hasFDerivAt
  · intro q hq
    refine ⟨(hC₁ q hq).trans (le_max_left _ _), fun v => ?_⟩
    calc
      ‖v‖ = ‖(fderiv ℝ Ψ q).inverse (fderiv ℝ Ψ q v)‖ :=
        congrArg norm ((hinvK q hq).inverse_apply_self v).symm
      _ ≤ ‖(fderiv ℝ Ψ q).inverse‖ * ‖fderiv ℝ Ψ q v‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ max C₁ C₂ * ‖fderiv ℝ Ψ q v‖ :=
        mul_le_mul_of_nonneg_right ((hC₂ q hq).trans (le_max_right _ _)) (norm_nonneg _)

end EyringKramer
