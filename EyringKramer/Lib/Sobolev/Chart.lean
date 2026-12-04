/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.IsWeakGradient

/-! # Weak derivatives on chart domains

The weak differential is a field of continuous linear functionals. This formulation
applies to product spaces such as `ℝ × Y` with their product norm.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace EyringKramer

/-- The functions `u` and `G` are locally integrable on `Ω` and satisfy the weak differential
identity in every direction against smooth test functions compactly supported in `Ω`. -/
def HasWeakDifferentialOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (u : E → ℝ) (G : E → E →L[ℝ] ℝ)
    (Ω : Set E) : Prop :=
  LocallyIntegrableOn u Ω ∧ LocallyIntegrableOn G Ω ∧
    ∀ φ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ v : E, (∫ x in Ω, u x * fderiv ℝ φ x v) = -∫ x in Ω, G x v * φ x

/-- The function `u` has weak differential `G` on `Ω`, and both are square integrable
with respect to volume restricted to `Ω`. -/
def MemH1On {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (u : E → ℝ) (G : E → E →L[ℝ] ℝ)
    (Ω : Set E) : Prop :=
  HasWeakDifferentialOn u G Ω ∧ MemLp u 2 (volume.restrict Ω) ∧
    MemLp G 2 (volume.restrict Ω)

end EyringKramer

end
