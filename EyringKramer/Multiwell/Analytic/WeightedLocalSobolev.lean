/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity.Compact

/-!
# Unweighted local integrability from a positive weight

This compact conversion is shared by the two-well and multiwell weak Sobolev adapters.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace EyringKramer

/-- A continuous positive density converts weighted `Lᵖ` membership to unweighted
membership on a compact set. -/
theorem memLp_restrict_of_memLp_withDensity {X E : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
    [NormedAddCommGroup E] {ν : Measure X} {ρ : X → ℝ} {f : X → E} {p : ℝ≥0∞}
    {K : Set X} (hK : IsCompact K) (hρ : ContinuousOn ρ K)
    (hpos : ∀ x ∈ K, 0 < ρ x)
    (hf : MemLp f p (ν.withDensity fun x => ENNReal.ofReal (ρ x))) :
    MemLp f p (ν.restrict K) := by
  obtain ⟨c, hc, hle⟩ := Measure.exists_restrict_le_smul_withDensity_ofReal ν hK hρ hpos
  exact hf.of_measure_le_smul hc hle

end EyringKramer

end
