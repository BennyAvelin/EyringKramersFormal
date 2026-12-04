/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Green.Extension
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Gluing local extensions on a compact set

Glue local `C¹` representatives on a compact set and obtain a compactly supported
ambient extension for fields on the closure of a bounded graph domain.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped Manifold

namespace EyringKramer.Poisson.Green

/-- Local `C¹` representatives of a map on a compact set glue to a single global
`C¹` representative. -/
theorem exists_contDiff_eqOn_of_local {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (hK : IsCompact K) (f : E → F)
    (hloc : ∀ z ∈ K, ∃ g : E → F, ContDiff ℝ 1 g ∧
      ∀ᶠ x in 𝓝 z, x ∈ K → g x = f x) :
    ∃ g : E → F, ContDiff ℝ 1 g ∧ EqOn g f K := by
  classical
  have hdata (z : K) : ∃ U : Set E, IsOpen U ∧ z.val ∈ U ∧
      ∃ g : E → F, ContDiff ℝ 1 g ∧ ∀ x ∈ U, x ∈ K → g x = f x := by
    obtain ⟨g, hg, heq⟩ := hloc z.val z.property
    obtain ⟨U, hUsub, hU, hzU⟩ := mem_nhds_iff.mp heq
    exact ⟨U, hU, hzU, g, hg, hUsub⟩
  choose U hU hzU g hg heq using hdata
  have hcover : K ⊆ ⋃ z, U z := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hzU ⟨x, hx⟩⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hcover
  have hs' : K ⊆ ⋃ i : s, U i.val := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, E)) hK.isClosed (fun i : s => U i.val) (fun i => hU i.val) hs'
  refine ⟨fun x => ∑ i : s, ρ i x • g i.val x, ?_, ?_⟩
  · exact ContDiff.sum fun i _ =>
      ((ρ i).contMDiff.contDiff.of_le (by simp)).smul (hg i.val)
  · intro x hx
    have hsum : (∑ i : s, ρ i x) = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
    calc
      ∑ i : s, ρ i x • g i.val x = ∑ i : s, ρ i x • f x := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : ρ i x = 0
        · rw [hi, zero_smul, zero_smul]
        · rw [heq i.val x (hρ i (subset_tsupport (ρ i) hi)) hx]
      _ = f x := by rw [← Finset.sum_smul, hsum, one_smul]

/-- A `C¹` field on the closure of a bounded graph domain extends to a global
`C¹` field. -/
theorem IsGraphDomain.exists_contDiff_eqOn_closure
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {hm : Module.finrank ℝ E = m + 1} {D : Set E}
    (hD : IsGraphDomain D hm) (hb : Bornology.IsBounded D)
    {f : E → F} (hf : ContDiffOn ℝ 1 f (closure D)) :
    ∃ g : E → F, ContDiff ℝ 1 g ∧ EqOn g f (closure D) := by
  apply exists_contDiff_eqOn_of_local hb.isCompact_closure f
  intro z hz
  by_cases hzD : z ∈ D
  · obtain ⟨g, hg, _, heq⟩ := ContDiffAt.exists_contDiff_eventuallyEq_of_finiteDimensional 1
      (hf.contDiffAt (mem_of_superset (hD.1.mem_nhds hzD) subset_closure))
    exact ⟨g, hg, heq.mono fun _ hx _ => hx⟩
  · have hzf : z ∈ frontier D := by
      rw [frontier, hD.1.interior_eq]
      exact ⟨hz, hzD⟩
    obtain ⟨Ψ, h, hh, V, hV, hchart⟩ := hD.2 z hzf
    exact exists_contDiff_eventuallyEq_on_closure hzf Ψ h hh isOpen_interior
      (mem_interior_iff_mem_nhds.mpr hV)
      (fun x hx => hchart x (interior_subset hx)) hf

/-- A map that is `C¹` on the closure of a bounded graph domain has a global
`C¹` extension with compact support that agrees with it on the closure. -/
theorem IsGraphDomain.exists_contDiff_hasCompactSupport_eqOn_closure
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {hm : Module.finrank ℝ E = m + 1} {D : Set E}
    (hD : IsGraphDomain D hm) (hb : Bornology.IsBounded D)
    {f : E → F} (hf : ContDiffOn ℝ 1 f (closure D)) :
    ∃ g : E → F, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ EqOn g f (closure D) := by
  obtain ⟨g, hg, hgf⟩ := hD.exists_contDiff_eqOn_closure hb hf
  obtain ⟨R, hR, hbound⟩ := hb.closure.exists_pos_norm_le
  let b : ContDiffBump (0 : E) :=
    { rIn := R
      rOut := R + 1
      rIn_pos := hR
      rIn_lt_rOut := lt_add_one R }
  refine ⟨fun x => b x • g x, b.contDiff.smul hg, b.hasCompactSupport.smul_right, ?_⟩
  intro x hx
  have hxb : x ∈ Metric.closedBall (0 : E) b.rIn := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hbound x hx
  change b x • g x = f x
  rw [b.one_of_mem_closedBall hxb, one_smul, hgf hx]

end EyringKramer.Poisson.Green

end
