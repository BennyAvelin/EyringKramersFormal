/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Green.Charts
public import TauCeti.Analysis.Normed.Lp.GraphDomain

/-!
# Compact support of graph pullbacks

Show that a field of compact support still has compact support after restriction
to a graph and pointwise evaluation by a function that vanishes at zero.
-/

public noncomputable section

namespace EyringKramer.Poisson.Green

/-- For a compactly supported field `Y`, the graph pullback
`y ↦ F y (Y (TauCeti.normalGraphEmbedding h y))` has compact support if
`F y 0 = 0` for every `y`. -/
theorem hasCompactSupport_graph_pullback {m : ℕ}
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (Y : Chart m → Chart m)
    (hYs : HasCompactSupport Y) (F : EuclideanSpace ℝ (Fin m) → Chart m → ℝ)
    (hFzero : ∀ y, F y 0 = 0) :
    HasCompactSupport (fun y => F y (Y (TauCeti.normalGraphEmbedding h y))) := by
  let π : Chart m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    WithLp.sndL 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))
  let K : Set (EuclideanSpace ℝ (Fin m)) := π '' tsupport Y
  have hK : IsCompact K := hYs.isCompact.image π.continuous
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro y hy
  rw [Function.mem_support] at hy
  by_contra hyK
  have hz : TauCeti.normalGraphEmbedding h y ∉ tsupport Y := by
    intro hz
    apply hyK
    exact ⟨TauCeti.normalGraphEmbedding h y, hz, by simp [π, TauCeti.normalGraphEmbedding_apply]⟩
  have hzero : Y (TauCeti.normalGraphEmbedding h y) = 0 := image_eq_zero_of_notMem_tsupport hz
  exact hy (by rw [hzero, hFzero])

end EyringKramer.Poisson.Green

end
