/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import TauCeti.Analysis.InnerProductSpace.Laplacian.DriftMaximumPrinciple
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Localization of the classical minimum principle

Compact sublevel sets inside the domain reduce locally bounded drift to the bounded-drift
minimum principle of Tau Ceti on each compact sublevel set.
-/

public noncomputable section

open Set Filter Topology
open scoped ContDiff Laplacian

namespace EyringKramer.Poisson

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- On a bounded open set `D` in a nontrivial finite-dimensional real inner product space,
a `C²` function `w` continuous on the closure and satisfying `Δ w + Dw(b) ≤ 0` in `D` inherits
every boundary lower bound throughout the closure. The drift `b` is locally bounded in `D`. -/
theorem ge_of_laplacian_add_fderiv_nonpos_of_locally_bounded
    {D : Set E} (hD : IsOpen D) (hbounded : Bornology.IsBounded D)
    {b : E → E}
    (hb : ∀ x ∈ D, ∃ O ∈ 𝓝 x, ∃ C : ℝ, ∀ y ∈ O ∩ D, ‖b y‖ ≤ C)
    {w : E → ℝ} (hw : ContDiffOn ℝ 2 w D) (hc : ContinuousOn w (closure D))
    (hL : ∀ x ∈ D, Δ w x + fderiv ℝ w x (b x) ≤ 0)
    {m : ℝ} (hm : ∀ x ∈ frontier D, m ≤ w x) :
    ∀ x ∈ closure D, m ≤ w x := by
  intro x hx
  by_contra hmx
  obtain ⟨a, hxa, ham⟩ := exists_between (lt_of_not_ge hmx)
  let K : Set E := closure D ∩ w ⁻¹' Iic a
  have hKclosed : IsClosed K := hc.preimage_isClosed_of_isClosed isClosed_closure isClosed_Iic
  have hK : IsCompact K :=
    hbounded.isCompact_closure.of_isClosed_subset hKclosed inter_subset_left
  have hKD : K ⊆ D := by
    intro y hy
    by_contra hyD
    have hyfr : y ∈ frontier D := by
      rw [hD.frontier_eq]
      exact ⟨hy.1, hyD⟩
    exact (not_le_of_gt ham) ((hm y hyfr).trans hy.2)
  let instCompactSpaceSublevel : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hbK : Bornology.IsBounded ((fun z : K => b z) '' (univ : Set K)) := by
    refine Bornology.isBounded_image_of_isLocallyBounded_of_isCompact isCompact_univ ?_
    intro z
    obtain ⟨O, hO, C, hC⟩ := hb z (hKD z.property)
    refine ⟨Subtype.val ⁻¹' O, continuous_subtypeVal.continuousAt.preimage_mem_nhds hO, ?_⟩
    refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hC y ⟨hy, hKD y.property⟩
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbK
  have hfront : ∀ y ∈ frontier K, a ≤ w y := by
    intro y hy
    have hyK : y ∈ K := hKclosed.frontier_subset hy
    by_contra hay
    have hwy : w y < a := lt_of_not_ge hay
    have hcont : ContinuousAt w y := hc.continuousAt
      (mem_of_superset (hD.mem_nhds (hKD hyK)) subset_closure)
    have hsmall : {z | w z < a} ∈ 𝓝 y := hcont.preimage_mem_nhds (Iio_mem_nhds hwy)
    have hmem : K ∈ 𝓝 y := mem_of_superset
      (inter_mem (hD.mem_nhds (hKD hyK)) hsmall)
      (fun z hz => ⟨subset_closure hz.1, hz.2.le⟩)
    exact hy.2 (mem_interior_iff_mem_nhds.mpr hmem)
  have hax : a ≤ w x := TauCeti.ge_of_laplacian_add_fderiv_nonpos_ge_frontier
    hK (hc.mono inter_subset_left)
    (fun y hy => hw.contDiffAt (hD.mem_nhds (hKD (interior_subset hy))))
    (fun y hy => hC _ ⟨⟨y, interior_subset hy⟩, mem_univ _, rfl⟩)
    (fun y hy => hL y (hKD (interior_subset hy)))
    (fun y hy => hfront y hy) (show x ∈ K from ⟨hx, hxa.le⟩)
  exact (not_le_of_gt hxa) hax

end EyringKramer.Poisson
