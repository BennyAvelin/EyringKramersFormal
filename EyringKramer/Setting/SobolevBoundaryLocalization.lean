/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Setting.BoundaryTrace
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Whole-space localization near the boundary

On a compact frontier, a finite smooth partition of unity combines local Sobolev
classes into one whole-space class agreeing almost everywhere near the frontier.
The one-sided mean-deviation limit is invariant under such local agreement.
-/

public noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace

namespace EyringKramer

/-- Compactness lets the local Sobolev classes be combined into one whole-space class
on an open neighborhood of the entire frontier. -/
theorem MemH1NearBoundary.exists_wholeSpace_near_frontier {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : MemH1NearBoundary D u) (hc : IsCompact (frontier D)) :
    ∃ V : Opens (EuclideanSpace ℝ (Fin d)), frontier D ⊆ V ∧
      ∃ w : TauCeti.W1p volume ⊤ 2,
        (fun y => TauCeti.W1p.value w y) =ᵐ[volume.restrict V] u := by
  classical
  let F := EuclideanSpace ℝ (Fin d)
  choose Ω hΩ w hw using fun x : frontier D => hu x x.property
  let U : Set F := ⋃ x : frontier D, (Ω x : Set F)
  have hU : IsOpen U := isOpen_iUnion fun x => (Ω x).isOpen
  have hDU : frontier D ⊆ U := fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hΩ ⟨x, hx⟩⟩
  obtain ⟨V, hVo, hDV, hVU, hVc⟩ :=
    exists_open_between_and_isCompact_closure hc hU hDU
  obtain ⟨s, χ, hχ, _, _, hsum⟩ :=
    hVc.exists_contDiff_tsupport_subset_finset_sum_eq_one
      (fun x => (Ω x).isOpen) hVU
  choose M hM hχM hgχM using fun i =>
    ((hχ i).1.of_le (WithTop.coe_le_coe.2 le_top)).exists_abs_le_and_norm_gradient_le
      (hχ i).2.1
  let W : frontier D → TauCeti.W1p volume ⊤ 2 := fun i =>
    TauCeti.W1p.localizeL (μ := volume) (p := 2) (le_top : Ω i ≤ ⊤) (χ i)
      (hχ i).1 (hM i) (fun y _ => hχM i y) (fun y _ => hgχM i y)
      (fun y hy => (hχ i).2.2 hy.2) (w i)
  have hWi (i : frontier D) :
      (fun y => TauCeti.W1p.value (W i) y) =ᵐ[volume] fun y => χ i y * u y := by
    have hval := TauCeti.W1p.value_localizeL_ae (μ := volume) (p := 2)
      (le_top : Ω i ≤ ⊤) (hχ i).1 (hM i) (fun y _ => hχM i y)
      (fun y _ => hgχM i y) (fun y hy => (hχ i).2.2 hy.2) (w i)
    simp only [Opens.coe_top, Measure.restrict_univ] at hval
    have hwi := (ae_restrict_iff' (Ω i).isOpen.measurableSet).1 (hw i)
    filter_upwards [hval, hwi] with y hy hyu
    rw [hy]
    by_cases hyΩ : y ∈ Ω i
    · rw [indicator_of_mem hyΩ, hyu hyΩ, smul_eq_mul]
    · have hχy : χ i y = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hyΩ ((hχ i).2.2 h))
      rw [indicator_of_notMem hyΩ, hχy, zero_mul]
  refine ⟨⟨V, hVo⟩, hDV, ∑ i ∈ s, W i, ?_⟩
  have hval : (fun y => TauCeti.W1p.value (∑ i ∈ s, W i) y) =ᵐ[volume]
      fun y => (∑ i ∈ s, χ i y) * u y := by
    rw [TauCeti.W1p.value_sum]
    have hco := Lp.coeFn_finsetSum s (fun i => TauCeti.W1p.value (W i))
    simp only [Opens.coe_top, Measure.restrict_univ] at hco
    have hχsum := eventuallyEq_sum (s := s) (fun i _ => hWi i)
    filter_upwards [hco, hχsum] with y hy hysum
    rw [hy, hysum]
    simp only [Finset.sum_apply, Finset.sum_mul]
  filter_upwards [ae_restrict_of_ae hval, ae_restrict_mem hVo.measurableSet] with y hy hyV
  rw [hy, hsum y (subset_closure hyV), one_mul]

/-- The mean-deviation limit is unchanged by an almost-everywhere change on a neighborhood. -/
theorem tendsto_boundaryMean_congr_on_nhds {d : ℕ}
    {D Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hΩ : Ω ∈ 𝓝 x) (huv : u =ᵐ[volume.restrict Ω] v)
    (hv : Tendsto (fun r : ℝ => (volume (D ∩ Metric.ball x r)).toReal⁻¹ *
      ∫ y in D ∩ Metric.ball x r, |v y - c|) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r : ℝ => (volume (D ∩ Metric.ball x r)).toReal⁻¹ *
      ∫ y in D ∩ Metric.ball x r, |u y - c|) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ, hδ, hδΩ⟩ := Metric.mem_nhds_iff.1 hΩ
  apply hv.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)] with r hr
  congr 1
  apply integral_congr_ae
  have hsub : D ∩ Metric.ball x r ⊆ Ω :=
    inter_subset_right.trans ((Metric.ball_subset_ball hr.le).trans hδΩ)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub huv] with y hy
  rw [hy]

/-- A change on a volume-null set in an open neighborhood of the entire frontier
preserves the one-sided trace. -/
theorem HasBoundaryTrace.congr_left_of_nhds_frontier {d : ℕ}
    {D V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V) (hDV : frontier D ⊆ V)
    {u v t : EuclideanSpace ℝ (Fin d) → ℝ} (huv : u =ᵐ[volume.restrict V] v)
    (hv : HasBoundaryTrace D v t) : HasBoundaryTrace D u t := by
  filter_upwards [hv, ae_restrict_mem measurableSet_frontier] with x hx hxb
  exact tendsto_boundaryMean_congr_on_nhds (hV.mem_nhds (hDV hxb)) huv hx

end EyringKramer

end
