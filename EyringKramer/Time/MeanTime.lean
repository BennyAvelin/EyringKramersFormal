/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.EkTime
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.MinCut
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Frozen.Defs.TimeCoeff
public import EyringKramer.Frozen.Defs.WeightedDist
public import EyringKramer.Localization.Objects
import EyringKramer.Time.CapacityQuotient
import EyringKramer.Time.ClassicalTime
import EyringKramer.Time.GeometricTime
import EyringKramer.Time.TimeJetDependence

/-!
# Mean hitting time for small mass balls

Combine the capacity quotient, geometric approximation and classical expansion for
sufficiently small mass balls, together with finite-jet dependence of the time coefficients.
-/

public section

open Set

namespace EyringKramer.Time

/-- The capacity quotient, geometric approximation and classical expansion hold uniformly on
`K` for every sufficiently small mass ball. The order `n` coefficient is determined by the
minimum and saddle jets through order `2 * n + 2`. -/
theorem mean_time_small_balls {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) (hKA : K ⊆ wellA V) :
    ∃ r₀ > 0, ∀ Ba : MassBall V, Ba.r ≤ r₀ →
      ((∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧
        ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          ∀ T : EuclideanSpace ℝ (Fin d) → ℝ, IsMeanHittingTime Tm ε T → ∀ x ∈ K,
            |T x * (capacity Tm ε).toReal / wellMass Ba ε - 1| ≤
              C * Real.exp (-c / ε)) ∧
        (∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
          ∀ T : EuclideanSpace ℝ (Fin d) → ℝ, IsMeanHittingTime Tm ε T → ∀ x ∈ K,
            |T x / (wellMass Ba ε / (ε * Real.exp (V.U V.z / ε) * (minCut Tm ε).toReal /
              (weightedDist Tm ε).toReal)) - 1| ≤ C * ε) ∧
        ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
          (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef),
          ∀ M : ℕ, ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
            ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p),
              ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
                ∀ T : EuclideanSpace ℝ (Fin d) → ℝ, IsMeanHittingTime Tm ε T →
                  ∀ x ∈ K, |T x / ekTime V ε - ∑ n ∈ Finset.range (M + 1),
                    timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
                      (jet V.U V.isEKPotential.smooth V.mA))
                      (capCoeff (saddleCorrectorData V hS) p hp) n * (ε : ℝ) ^ n| ≤
                    C * (ε : ℝ) ^ (M + 1)) ∧
      (∀ (n : ℕ) (V' : EKPotential d),
        (∀ j ≤ 2 * n + 2,
          jet V.U V.isEKPotential.smooth V.z j = jet V'.U V'.isEKPotential.smooth V'.z j) →
        (∀ j ≤ 2 * n + 2,
          jet V.U V.isEKPotential.smooth V.mA j = jet V'.U V'.isEKPotential.smooth V'.mA j) →
        ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
          (hS' : (0 < saddleLam V' ∧ ‖saddleAxis V'‖ = 1 ∧ (saddleAbsHessian V').PosDef))
          (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef)
          (hHa' : (hessianMatrix V'.U V'.isEKPotential.smooth V'.mA).PosDef),
          ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p)
            p' (hp' : IsCorrectorSeq (saddleCorrectorData V' hS') p'),
            timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
                (jet V.U V.isEKPotential.smooth V.mA))
                (capCoeff (saddleCorrectorData V hS) p hp) n =
              timeCoeff (massCoeff (hessianMatrix V'.U V'.isEKPotential.smooth V'.mA) hHa'
                (jet V'.U V'.isEKPotential.smooth V'.mA))
                (capCoeff (saddleCorrectorData V' hS') p' hp') n) := by
  obtain ⟨rCapacity, hrCapacity, hCapacity⟩ := mean_time_capacity_quotient V Tm hK hKA
  obtain ⟨rGeometric, hrGeometric, hGeometric⟩ := mean_time_geometric_quotient V Tm hK hKA
  obtain ⟨rClassical, hrClassical, hClassical⟩ := mean_time_classical_expansion V Tm hK hKA
  refine ⟨min rCapacity (min rGeometric rClassical),
    lt_min hrCapacity (lt_min hrGeometric hrClassical), ?_⟩
  intro Ba hBa
  have hBa' : Ba.r ≤ min rGeometric rClassical := hBa.trans (min_le_right _ _)
  exact ⟨⟨hCapacity Ba (hBa.trans (min_le_left _ _)),
    hGeometric Ba (hBa'.trans (min_le_left _ _)), hClassical Ba (hBa'.trans (min_le_right _ _))⟩,
    fun n V' => timeCoeff_eq_of_jets_eq n V V'⟩

end EyringKramer.Time
