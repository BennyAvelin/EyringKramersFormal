/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.SaddleLeading
public import EyringKramer.Frozen.Defs.Multiwell.SaddleFrameData
public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls
public import EyringKramer.Frozen.Defs.CapCoeff
import EyringKramer.Multiwell.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization
import EyringKramer.Multiwell.LocalSaddle.FrameTransport

/-!
# All-orders expansion of the local saddle conductance

The canonical frame and the exact conductance family are fixed before the corrector sequence
and expansion order. This proves the saddle conductance expansion theorem.
-/

public section

open Set

namespace EyringKramer.Multiwell.LocalSaddle

/-- The fixed-box local Dirichlet conductance has the saddle jet expansion to every order. -/
theorem conductance_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (A : MinimumBalls L)
    (hA : ∀ m : ↥A.minima, Disjoint (closure N.domain) (Metric.closedBall m.val (A.radius m))) :
    ∃ (F : SaddleFrame z) (κ : Ioc (0 : ℝ) 1 → ℝ),
      (∀ ε, IsSaddleConductance N ε (κ ε)) ∧
      ∀ p (hp : IsCorrectorSeq F.data p) (K : ℕ),
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |κ ε / ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)) -
            saddleLeading z *
              ∑ n ∈ Finset.range (K + 1), capCoeff F.data p hp n * (ε : ℝ) ^ n| ≤
                C * (ε : ℝ) ^ (K + 1) := by
  classical
  obtain ⟨hlam, hnorm, _, _, _, _, hpos, _⟩ := Geometry.height_saddle_axis_spec z
  let F : SaddleFrame z := ⟨hlam, hnorm, hpos⟩
  choose κ hκ using fun ε : Ioc (0 : ℝ) 1 => (conductance_exists_unique N ε).1.exists
  refine ⟨F, κ, hκ, fun p hp K => ?_⟩
  simpa only [energyScale] using canonical_conductance_expansion N F p hp A hA κ hκ K

end EyringKramer.Multiwell.LocalSaddle
