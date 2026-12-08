/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.LocalSaddle.ConductanceExpansion

/-!
# Provider for `EyringKramer.Multiwell.saddleConductance_expansion`

The theorem `EyringKramer.Provider.Multiwell.saddleConductance_expansion` proves the statement
of `EyringKramer/Frozen/Thm/Multiwell/SaddleConductanceExpansion.lean` exactly.
-/

public section

open Set EyringKramer.Multiwell

namespace EyringKramer.Provider.Multiwell

/-- The fixed-box local Dirichlet conductance has the saddle jet expansion to every order. -/
theorem saddleConductance_expansion {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (A : MinimumBalls L)
    (hA : ∀ m : ↥A.minima, Disjoint (closure N.domain) (Metric.closedBall m.val (A.radius m))) :
    ∃ (F : SaddleFrame z) (κ : Ioc (0 : ℝ) 1 → ℝ),
      (∀ ε, IsSaddleConductance N ε (κ ε)) ∧
      ∀ p (hp : IsCorrectorSeq F.data p) (K : ℕ),
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          |κ ε / ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε)) -
            saddleLeading z *
              ∑ n ∈ Finset.range (K + 1), capCoeff F.data p hp n * (ε : ℝ) ^ n| ≤
                C * (ε : ℝ) ^ (K + 1) :=
  LocalSaddle.conductance_expansion N A hA

end EyringKramer.Provider.Multiwell
