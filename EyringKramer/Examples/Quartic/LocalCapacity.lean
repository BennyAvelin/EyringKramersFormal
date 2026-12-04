/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Examples.Quartic.Integrals
public import EyringKramer.Frozen.Defs.Capacity
import EyringKramer.Examples.Quartic.ExactCompetitors
import EyringKramer.Examples.Quartic.ExactProfile

/-!
# Exact local capacity for the quartic double well

The exact trial potential and unit current bound the local capacity with exponential
relative error from `capacityLeading` for terminals sufficiently close to the minima.
-/

public section

open Set

namespace EyringKramer.Quartic

/-- For terminals sufficiently close to the quartic minima, there is a fixed `ℓ`
with quadratic bounds on `neckPhase`. At small noise, the capacity is finite and its ratio
to the positive scale `capacityLeading ℓ ε` differs from one by an exponentially small error. -/
theorem local_capacity (V : EKPotential 2) (hU : V.U = quarticPotential)
    (hA : V.mA = !₂[-1, 0]) :
    ∃ r₀ > 0, ∀ Tm : Terminals V, Tm.A ⊆ Metric.ball V.mA r₀ →
      Tm.B ⊆ Metric.ball V.mB r₀ →
      ∃ ℓ : Ioo (0 : ℝ) (1 / 2),
        (∀ s ∈ Ioo (-(ℓ : ℝ)) ℓ, s ^ 2 / 4 ≤ neckPhase s ∧ neckPhase s ≤ s ^ 2 / 2) ∧
        ∃ C c ε₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε₀ ∧
          ∀ ε : Ioc (0 : ℝ) 1, (ε : ℝ) ≤ ε₀ →
            0 < saddleIntegral ℓ ε ∧ 0 < capacityLeading ℓ ε ∧ capacity Tm ε ≠ ⊤ ∧
            |(capacity Tm ε).toReal / capacityLeading ℓ ε - 1| ≤ C * Real.exp (-c / ε) := by
  obtain ⟨r₀, hr₀, hcompetitors⟩ := exact_profile_competitors V hU hA
  refine ⟨r₀, hr₀, fun Tm hTA hTB => ?_⟩
  obtain ⟨_, ℓ, _, _, _, _, _, _, _, _, _, C, c, ε₀, hC, hc, hε₀, hbounds⟩ :=
    hcompetitors Tm hTA hTB
  refine ⟨ℓ, ?_, C, c, ε₀, hC, hc, hε₀, fun ε hε => ?_⟩
  · intro s hs
    have hs2 : s ^ 2 ≤ (1 : ℝ) :=
      sq_le_one_iff_abs_le_one s |>.mpr (abs_le.mpr
        ⟨by linarith only [hs.1, ℓ.property.2], by linarith only [hs.2, ℓ.property.2]⟩)
    have hprod := mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hs2)
    unfold neckPhase well
    exact ⟨by nlinarith only [hprod], by nlinarith only [sq_nonneg (s ^ 2)]⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hcapacity⟩ := hbounds ε hε
    exact ⟨(exact_profile_spec ℓ ε).1, capacityLeading_pos ℓ ε, hcapacity⟩

end EyringKramer.Quartic
