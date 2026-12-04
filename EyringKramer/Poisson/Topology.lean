/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Order.Compact

/-!
# Compact extrema and finite subcovers

Continuous functions attain extrema on nonempty compact sets, and open covers of compact
sets admit finite subcovers.
-/

public section

namespace EyringKramer.Poisson

/-- A continuous real function on a nonempty compact set attains both extrema. If the function
is positive there, its attained minimum is positive. -/
theorem compact_extrema {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK : IsCompact K) (hne : K.Nonempty) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : ContinuousOn f K) :
    ∃ a ∈ K, ∃ b ∈ K, (∀ x ∈ K, f a ≤ f x ∧ f x ≤ f b) ∧
      ((∀ x ∈ K, 0 < f x) → 0 < f a) := by
  obtain ⟨a, ha, hmin⟩ := hK.exists_isMinOn hne hf
  obtain ⟨b, hb, hmax⟩ := hK.exists_isMaxOn hne hf
  exact ⟨a, ha, b, hb, fun x hx => ⟨hmin hx, hmax hx⟩, fun hpos => hpos a ha⟩

/-- Every open cover of a compact set has a finite subcover. -/
theorem compact_finite_subcover {X : Type*} [TopologicalSpace X] {ι : Type*}
    (K : Set X) (hK : IsCompact K) (O : ι → Set X) (hO : ∀ i, IsOpen (O i))
    (hcov : K ⊆ ⋃ i, O i) : ∃ s : Finset ι, K ⊆ ⋃ i ∈ s, O i :=
  hK.elim_finite_subcover O hO hcov

end EyringKramer.Poisson

end
