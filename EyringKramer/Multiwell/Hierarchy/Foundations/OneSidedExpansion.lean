/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Module.Basic

/-! # Finite one-sided expansions in a real normed space -/

@[expose] public section

namespace EyringKramer.Multiwell.Hierarchy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An expansion through degree `N` with an order-`N + 1` remainder on a positive window. -/
def HasOneSidedExpansion (f : ℝ → X) (a : ℕ → X) (N : ℕ) : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ δ →
    ‖f t - ∑ j ∈ Finset.range (N + 1), (t ^ j) • a j‖ ≤ C * t ^ (N + 1)

/-- The same expansion bound can be evaluated on the positive noise subtype. -/
theorem hasOneSidedExpansion_iff_noise (f : ℝ → X) (a : ℕ → X) (N : ℕ) :
    HasOneSidedExpansion f a N ↔
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ t : Set.Ioc (0 : ℝ) 1, t.val ≤ δ →
        ‖f t.val - ∑ j ∈ Finset.range (N + 1), (t.val ^ j) • a j‖ ≤ C * t.val ^ (N + 1) := by
  constructor
  · rintro ⟨C, δ, hC, hδ, hδ₁, h⟩
    exact ⟨C, δ, hC, hδ, hδ₁, fun t ht => h t.val t.property.1 ht⟩
  · rintro ⟨C, δ, hC, hδ, hδ₁, h⟩
    exact ⟨C, δ, hC, hδ, hδ₁, fun t ht htδ => h ⟨t, ht, htδ.trans hδ₁⟩ htδ⟩

end EyringKramer.Multiwell.Hierarchy

end
