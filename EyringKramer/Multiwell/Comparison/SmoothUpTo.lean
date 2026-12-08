/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Poisson.Objects

/-! # Transfer of one-sided smoothness along equality on a closure -/

public section

open Set

namespace EyringKramer.Poisson

/-- Equality on the closure preserves smoothness up to the boundary from the interior.
Extracted from the Poisson representative argument for reuse by the target extension. -/
theorem SmoothUpTo.congr_closure {d : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {v w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv : SmoothUpTo v D (frontier D)) (hvw : EqOn v w (closure D)) :
    SmoothUpTo w D (frontier D) := by
  intro x hx
  obtain ⟨O, hO, hxO, q, hq, heq⟩ := hv x hx
  refine ⟨O, hO, hxO, q, hq, fun y hy => ?_⟩
  exact (heq hy).trans (hvw (by rw [closure_eq_self_union_frontier]; exact hy.2))

end EyringKramer.Poisson

end
