/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.Geometry.Euclidean.Volume.Measure

/-! # Euclidean Hausdorff measure on affine isometric images

Affine isometric embeddings transport volume to Euclidean Hausdorff measure restricted
to their range.
-/

public section

open MeasureTheory

namespace EyringKramer

/-- Under an affine isometric embedding from dimension `k`, a measurable set maps to a
set whose `k`-dimensional Euclidean Hausdorff measure equals its original volume.
The pushforward of volume is that Hausdorff measure restricted to the range. -/
theorem hausdorffMeasure_affine_isometry_image {k d : ℕ}
    (ι : EuclideanSpace ℝ (Fin k) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d))
    (E : Set (EuclideanSpace ℝ (Fin k))) (_hE : MeasurableSet E) :
    μHE[k] (ι '' E) = volume E ∧
      (μHE[k]).restrict (Set.range ι) = Measure.map ι volume := by
  constructor
  · rw [ι.isometry.euclideanHausdorffMeasure_image,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  · rw [← ι.isometry.map_euclideanHausdorffMeasure,
      EuclideanSpace.euclideanHausdorffMeasure_eq_volume]

end EyringKramer

end
