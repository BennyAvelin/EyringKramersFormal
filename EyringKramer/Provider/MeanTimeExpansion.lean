/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.Capacity
public import EyringKramer.Frozen.Defs.EkTime
public import EyringKramer.Frozen.Defs.IsMeanHittingTime
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.MinCut
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Frozen.Defs.TimeCoeff
public import EyringKramer.Frozen.Defs.WeightedDist
public import EyringKramer.Frozen.Defs.WellMass
import EyringKramer.Time.MassBallTransfer

/-!
# The mean hitting time expansion

Compare mean hitting time to starting-well mass divided by exact or geometric capacity,
and expand the mean hitting time normalized by the Eyring–Kramers leading term `ekTime`.
-/

public section

open Set

namespace EyringKramer.Provider

/-- For any fixed starting-well mass ball, mean hitting time has exponentially small
relative error against `wellMass / capacity` and `O(ε)` relative error when using
geometric capacity. Dividing by `ekTime V ε` gives the expansion in `timeCoeff` from
any saddle corrector sequence, with error `O(ε^(M+1))` through order `M`. All estimates
are uniform on compact subsets of the starting well. -/
theorem meanTime_expansion {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKA : K ⊆ wellA V)
    (Ba : MassBall V) {T : Ioc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hT : ∀ ε, IsMeanHittingTime Tm ε (T ε)) :
    (∃ C c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ x ∈ K,
      |T ε x * (capacity Tm ε).toReal / wellMass Ba ε - 1| ≤ C * Real.exp (-c / ε)) ∧
    (∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ → ∀ x ∈ K,
      |T ε x / (wellMass Ba ε /
            (ε * Real.exp (V.U V.z / ε) * (minCut Tm ε).toReal / (weightedDist Tm ε).toReal)) -
          1| ≤ C * ε) ∧
    ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
      (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p) (M : ℕ),
        ∃ C ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          ∀ x ∈ K, |T ε x / ekTime V ε -
              ∑ n ∈ Finset.range (M + 1),
                timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
                    (jet V.U V.isEKPotential.smooth V.mA))
                  (capCoeff (saddleCorrectorData V hS) p hp) n * (ε : ℝ) ^ n| ≤
            C * (ε : ℝ) ^ (M + 1) :=
  Time.mean_time_all_mass_balls V Tm hK hKA Ba hT

end EyringKramer.Provider

end
