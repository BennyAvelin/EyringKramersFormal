/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.MinimumMassLeading

import EyringKramer.Provider.Multiwell.Hierarchy.MinimumBallRealization
/-! # Minimum balls below a regular level -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- There is a regular level strictly above all the given minimum balls, with a minimum-ball
family at that level preserving the minima and radii. Its leading masses have the Hessian
determinant formula, and its Dirichlet min–max values agree for every pin set, noise and index. -/
theorem minimumBallRealization {d : ℕ} {U : MorsePotential d} (A : MinimumBallFamily U) :
  ∃ (L : CommonHeight U) (A' : MinimumBalls L) (h : A'.minima = minima U),
    (∀ x, U.U x = L.H → fderiv ℝ U.U x ≠ 0) ∧
    (∀ m : ↥(minima U), Metric.closedBall m.val (A.radius m) ⊆ {x | U.U x < L.H}) ∧
    (∀ m : ↥(minima U), A'.radius ⟨m.val, h.symm ▸ m.property⟩ = A.radius m) ∧
    (∀ m : ↥(minima U), minimumMassLeading A' ⟨m.val, h.symm ▸ m.property⟩ =
      (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (hessianMatrix U.U U.smooth m.val).det) ∧
    ∀ (D : Finset ↥(minima U)) (ε : Ioc (0 : ℝ) 1) (k : ℕ+),
      minmaxValue A D ε k = Spectral.minmaxValue A' (D.image fun m => ({m.val} : Set _)) ε k :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.Hierarchy.minimumBallRealization A
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN


end EyringKramer.Multiwell.Hierarchy

end
-- FROZEN_ANCHOR_SUFFIX_END
