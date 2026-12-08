/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import EyringKramer.Poisson.Hilbert

/-!
# Hilbert-space variational results
-/

public section

namespace EyringKramer.Multiwell.Analytic

open Filter Set Topology

/-- A continuous coercive bilinear form on a real Hilbert space determines a unique
solution for each continuous linear functional. -/
theorem lax_milgram_existsUnique {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (a : H →L[ℝ] H →L[ℝ] ℝ) (ha : IsCoercive a) (l : H →L[ℝ] ℝ) :
    ∃! w : H, ∀ v : H, a w v = l v := by
  obtain ⟨w, hw, hunique, _⟩ := EyringKramer.Poisson.lax_milgram a ha l
  exact ⟨w, hw, hunique⟩

/-- Every bounded sequence in a real Hilbert space has a weakly convergent subsequence. -/
theorem hilbert_weak_subsequence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (v : ℕ → H) (hv : Bornology.IsBounded (range v)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ w : H,
      ∀ l : H →L[ℝ] ℝ, Tendsto (fun n => l (v (s n))) atTop (𝓝 (l w)) :=
  EyringKramer.Poisson.hilbert_weak_subsequence v hv

end EyringKramer.Multiwell.Analytic

end
