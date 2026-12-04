/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.IsC1Hypersurface
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-! # Finite area of compact pieces of regular hypersurfaces

The implicit function theorem parametrizes each regular level set by the kernel of its
derivative. Its local Lipschitz bound transports finite volume on a bounded parameter patch
to finite ambient Euclidean Hausdorff measure. Compactness then gives the global conclusion.
-/

public noncomputable section

open MeasureTheory Filter Topology Set Module
open scoped ENNReal NNReal

namespace EyringKramer

private theorem finiteAt_hypersurface {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsC1Hypersurface S)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ S) :
    (μHE[d - 1]).FiniteAtFilter (𝓝[S] a) := by
  obtain ⟨W, hW, f, hf, hreg, hlevel⟩ := hS.2 a ha
  have hfa : f a = 0 := (hlevel a (mem_of_mem_nhds hW)).mp ha
  let L := fderiv ℝ f a
  have hL : L ≠ 0 := hreg a (mem_of_mem_nhds hW)
  have hLlin : L.toLinearMap ≠ 0 := by
    intro hz
    exact hL (ContinuousLinearMap.coe_injective hz)
  have hrange : L.range = ⊤ := Module.Dual.range_eq_top_of_ne_zero hLlin
  have hdim : finrank ℝ L.ker = d - 1 := by
    have h := Module.Dual.finrank_ker_add_one_of_ne_zero hLlin
    rw [finrank_euclideanSpace, Fintype.card_fin] at h
    omega
  have hstrict : HasStrictFDerivAt f L a := hf.contDiffAt.hasStrictFDerivAt_fderiv one_ne_zero
  let g := hstrict.implicitFunction f L hrange (f a)
  let e := hstrict.implicitToOpenPartialHomeomorph f L hrange
  obtain ⟨C, T, hT, hLip⟩ := (hstrict.to_implicitFunction hrange).exists_lipschitzOnWith
  let A : Set L.ker := T ∩ Metric.closedBall 0 1
  have hA : A ∈ 𝓝 (0 : L.ker) :=
    inter_mem hT (Metric.closedBall_mem_nhds _ zero_lt_one)
  have hvol : (μHE[d - 1] : Measure L.ker) A < ⊤ := by
    rw [← hdim, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
    exact (measure_mono inter_subset_right).trans_lt (isCompact_closedBall _ _).measure_lt_top
  have himage : μHE[d - 1] (g '' A) < ⊤ := by
    exact ((hLip.mono inter_subset_left).euclideanHausdorffMeasure_image_le (d - 1)).trans_lt
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) hvol)
  have he : ContinuousAt e a :=
    e.continuousAt (hstrict.mem_implicitToOpenPartialHomeomorph_source hrange)
  have he0 : e a = (f a, (0 : L.ker)) :=
    hstrict.implicitToOpenPartialHomeomorph_self hrange
  have hparam : ∀ᶠ y in 𝓝 a, (e y).2 ∈ A := by
    have ht : Tendsto (fun y => (e y).2) (𝓝 a) (𝓝 (0 : L.ker)) := by
      simpa only [he0] using he.snd.tendsto
    exact ht hA
  have hcover : ∀ᶠ y in 𝓝 a, y ∈ S → y ∈ g '' A := by
    filter_upwards [hW, hstrict.eq_implicitFunction hrange, hparam] with y hyW hyEq hyA
    intro hyS
    refine ⟨(e y).2, hyA, ?_⟩
    change hstrict.implicitFunction f L hrange (f a) (e y).2 = y
    rw [hfa, ← (hlevel y hyW).mp hyS]
    exact hyEq
  refine ⟨g '' A, ?_, himage⟩
  filter_upwards [hcover.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyS
  exact hy hyS

/-- A compact subset of a closed embedded `C¹` hypersurface in dimension `d` has finite
`(d - 1)`-dimensional Euclidean Hausdorff measure. -/
theorem hausdorffMeasure_compact_piece_lt_top {d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin d))) (hS : IsC1Hypersurface S)
    (K : Set (EuclideanSpace ℝ (Fin d))) (hK : IsCompact K) (hKS : K ⊆ S) :
    μHE[d - 1] K < ⊤ := by
  apply hK.measure_lt_top_of_nhdsWithin
  intro a ha
  exact (finiteAt_hypersurface hS (hKS ha)).filter_mono (nhdsWithin_mono a hKS)

end EyringKramer

end
