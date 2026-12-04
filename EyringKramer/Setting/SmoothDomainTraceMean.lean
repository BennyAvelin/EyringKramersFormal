/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Setting.SurfaceTraceMean
public import EyringKramer.Setting.SmoothDomainTraceOperator
public import EyringKramer.Setting.SmoothDomainBoundary
import TauCeti.Analysis.Sobolev.LipschitzDomain.MeasureDensity

/-!
# Common one-sided traces of whole-space Sobolev classes

Full-ball means identify the bounded surface trace on each chart. Interior and exterior
volume density then give the one-sided limits with the same boundary values.
-/

public noncomputable section

open MeasureTheory Filter Topology Set Metric TopologicalSpace
open scoped Distributions

namespace EyringKramer

/-- Full-ball means recover the whole-space surface trace almost everywhere. -/
theorem IsSmoothBoundedDomain.wholeSpaceTrace_ae_tendsto_ball_mean {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hD : IsSmoothBoundedDomain D)
    (w : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ 2) :
    ∀ᵐ x ∂(μHE[n]).restrict (frontier D),
      Tendsto (ballMeanDeviation (TauCeti.W1p.value w) (hD.wholeSpaceTrace w x) x)
        (𝓝[>] 0) (𝓝 0) := by
  have h := surfaceTrace_ae_tendsto_ball_mean hD.isLipschitzDomain
    (Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hD.2.2.1.closure.subset frontier_subset_closure))
    (n := Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) - 1)
    (by simp) hD.wholeSpaceTrace (fun φ => ?_) w
  · exact h.filter_mono (by
      simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_sub_cancel, le_refl])
  · have hφ := hD.wholeSpaceTrace_ae_eq_of_continuous φ.continuous
      (TauCeti.W1p.value_ofTestFunctionₗ_top_ae φ)
    simpa only [finrank_euclideanSpace, Fintype.card_fin, Nat.add_sub_cancel] using hφ

/-- A whole-space `H¹` class has the same surface trace from the domain and its exterior. -/
theorem IsSmoothBoundedDomain.wholeSpaceTrace_joint {n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hD : IsSmoothBoundedDomain D)
    (w : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) ⊤ 2) :
    HasBoundaryTrace D (TauCeti.W1p.value w) (hD.wholeSpaceTrace w) ∧
      HasBoundaryTrace (closure D)ᶜ (TauCeti.W1p.value w) (hD.wholeSpaceTrace w) := by
  have hc : IsCompact (frontier D) := Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hD.2.2.1.closure.subset frontier_subset_closure)
  have hu := (TauCeti.W1p.memLp_value w).locallyIntegrable (by norm_num)
  have hmean := hD.wholeSpaceTrace_ae_tendsto_ball_mean w
  obtain ⟨κ, hκ, hdens⟩ :=
    hD.isLipschitzDomain.exists_pos_mul_measure_ball_le_measure_ball_inter
      (μ := volume) hc zero_lt_one
  obtain ⟨κe, hκe, hedens⟩ :=
    hD.isLipschitzDomain.exists_pos_mul_measure_ball_le_measure_ball_sdiff_closure
      (μ := volume) hc zero_lt_one
  constructor
  · filter_upwards [hmean, ae_restrict_mem measurableSet_frontier] with x hx hxD
    apply tendsto_boundaryMean_of_ballMean hu hκ _ hx
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with r hr hr1
    simpa only [inter_comm] using
      hdens x (frontier_subset_closure hxD) r hr hr1.le
  · change ∀ᵐ x ∂(μHE[n + 1 - 1]).restrict (frontier (closure D)ᶜ), _
    rw [hD.frontier_exterior, Nat.add_sub_cancel]
    filter_upwards [hmean, ae_restrict_mem measurableSet_frontier] with x hx hxD
    apply tendsto_boundaryMean_of_ballMean hu hκe _ hx
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with r hr hr1
    have hnot : x ∉ D := by
      exact (hD.1.frontier_eq ▸ hxD).2
    simpa only [Set.sdiff_eq, inter_comm] using hedens x hnot r hr hr1.le

end EyringKramer

end
