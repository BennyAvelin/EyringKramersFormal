/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ChildMass
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ThermalScale
public import EyringKramer.Multiwell.Hierarchy.Foundations.Carriers
public import Mathlib.LinearAlgebra.Pi

/-! # Grounded coordinates and thermally normalized exact data -/

@[expose] public noncomputable section

namespace EyringKramer.Multiwell.Hierarchy

variable {d : ℕ} {U : MorsePotential d}

/-- Extend free coordinates to all minima by assigning zero at each pin. -/
def extendFreeMinimum (D : Pins U) : (FreeMinimum D → ℝ) →ₗ[ℝ] (Minimum U → ℝ) :=
  Function.ExtendByZero.linearMap ℝ ℝ (Subtype.val : FreeMinimum D → Minimum U)

/-- The extension is zero at a pinned minimum. -/
@[simp] theorem extendFreeMinimum_apply_of_mem {D : Pins U} (a : FreeMinimum D → ℝ)
    {m : Minimum U} (hm : m ∈ D) : extendFreeMinimum D a m = 0 := by
  change Function.extend (Subtype.val : FreeMinimum D → Minimum U) a 0 m = 0
  refine Function.extend_apply' (f := (Subtype.val : FreeMinimum D → Minimum U)) a 0 m ?_
  rintro ⟨i, rfl⟩
  exact i.property hm

/-- The extension recovers the given coordinate at an unpinned minimum. -/
@[simp] theorem extendFreeMinimum_apply_of_not_mem {D : Pins U} (a : FreeMinimum D → ℝ)
    {m : Minimum U} (hm : m ∉ D) : extendFreeMinimum D a m = a ⟨m, hm⟩ := by
  change Function.extend (Subtype.val : FreeMinimum D → Minimum U) a 0 m = a ⟨m, hm⟩
  exact Subtype.val_injective.extend_apply a 0 ⟨m, hm⟩

/-- Divide the exact conductance by the thermal scale at the edge's height. -/
def normalizedEdgeWeight (d : ℕ) (t : ℝ) (ε : Spectral.Noise) (κ : ℝ) : ℝ :=
  κ / thermalScale d t ε

/-- Divide the exact child mass by the thermal scale at the selected bottom. -/
def normalizedChildMass (A : MinimumBallFamily U) (P : Merger U) {D : Pins U}
    (b : Bottom D P) (v : Child P) (ε : Spectral.Noise) : ℝ :=
  childMass A P v ε / thermalScale d b.val ε

/-- The normalized conductance is the quotient at the given height. -/
theorem normalizedEdgeWeight_eq_div (d : ℕ) (t : ℝ) (ε : Spectral.Noise) (κ : ℝ) :
    normalizedEdgeWeight d t ε κ = κ / thermalScale d t ε := rfl

/-- The normalized mass is the quotient at the chosen bottom. -/
theorem normalizedChildMass_eq_div (A : MinimumBallFamily U) (P : Merger U) {D : Pins U}
    (b : Bottom D P) (v : Child P) (ε : Spectral.Noise) :
    normalizedChildMass A P b v ε = childMass A P v ε / thermalScale d b.val ε := rfl

end EyringKramer.Multiwell.Hierarchy

end
