/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib

/-!
# Domains and cutoffs for Gaussian integration

Define the bounded symmetric neighborhoods of zero and the bounded even cutoffs
used in the Gaussian estimates. The cutoffs equal one near zero.
Both definitions include the measurability required for integration.
The estimate theorems impose the smallness threshold on the domain.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set

namespace EyringKramer

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A Gaussian domain is a bounded measurable neighborhood of zero invariant under negation. -/
structure IsGaussianDomain (D : Set E) : Prop where
  /-- The domain is bounded. -/
  isBounded : Bornology.IsBounded D
  /-- The domain is measurable. -/
  measurableSet : MeasurableSet D
  /-- The domain is invariant under negation. -/
  neg_mem : ∀ x ∈ D, -x ∈ D
  /-- The domain contains a neighborhood of zero. -/
  mem_nhds : D ∈ 𝓝 (0 : E)

/-- A Gaussian cutoff is measurable, bounded, even and equal to one near zero. -/
structure IsGaussianCutoff (χ : E → ℝ) : Prop where
  /-- The cutoff is measurable. -/
  measurable : Measurable χ
  /-- The cutoff is bounded in absolute value. -/
  bounded : ∃ M : ℝ, ∀ x, |χ x| ≤ M
  /-- The cutoff is even. -/
  even : ∀ x, χ (-x) = χ x
  /-- The cutoff is one near zero. -/
  eventually_eq_one : ∀ᶠ x in 𝓝 (0 : E), χ x = 1

/-- The constant function one is a cutoff; inserting it recovers the plain estimates. -/
theorem isGaussianCutoff_one : IsGaussianCutoff (fun _ : E ↦ (1 : ℝ)) where
  measurable := measurable_const
  bounded := ⟨1, fun _ ↦ abs_one.le⟩
  even := fun _ ↦ rfl
  eventually_eq_one := Eventually.of_forall fun _ ↦ rfl

/-- An open ball about zero is a Gaussian domain. -/
theorem isGaussianDomain_ball [OpensMeasurableSpace E] {ρ : ℝ} (hρ : 0 < ρ) :
    IsGaussianDomain (Metric.ball (0 : E) ρ) where
  isBounded := Metric.isBounded_ball
  measurableSet := measurableSet_ball
  neg_mem := fun x hx ↦ by simpa only [Metric.mem_ball, dist_zero_right, norm_neg] using hx
  mem_nhds := Metric.ball_mem_nhds 0 hρ

/-- The indicator of a Gaussian domain is a Gaussian cutoff. -/
theorem IsGaussianDomain.isGaussianCutoff_indicator {D : Set E} (hD : IsGaussianDomain D) :
    IsGaussianCutoff (D.indicator fun _ => (1 : ℝ)) := by
  classical
  refine ⟨measurable_const.indicator hD.measurableSet, ⟨1, ?_⟩, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ D <;> simp only [indicator, hx, ite_true, ite_false,
      abs_one, abs_zero, zero_le_one, le_refl]
  · intro x
    have hx : -x ∈ D ↔ x ∈ D := by
      constructor
      · intro h
        simpa only [neg_neg] using hD.neg_mem (-x) h
      · exact hD.neg_mem x
    simp only [indicator, hx]
  · filter_upwards [hD.mem_nhds] with x hx
    exact indicator_of_mem hx _

end EyringKramer

end
