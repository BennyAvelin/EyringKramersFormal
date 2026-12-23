/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.MinimumMassLeading

import EyringKramer.Multiwell.Hierarchy.Geometry.MinimumBallTransport

/-!
# Minimum balls below a regular level

Passing to a regular level preserves the minimum balls, leading mass coefficients
and pinned Dirichlet min–max values.
-/

set_option autoImplicit false

public section

open Set EyringKramer.Multiwell EyringKramer.Multiwell.Hierarchy

namespace EyringKramer.Provider.Multiwell.Hierarchy

open Classical in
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
      minmaxValue A D ε k = Spectral.minmaxValue A' (D.image fun m => ({m.val} : Set _)) ε k := by
  obtain ⟨L, A', h, hregular, hcomponent, hr⟩ := exists_minimum_balls_same_radii A
  exact ⟨L, A', h, hregular,
    fun m => (hcomponent m).trans (connectedComponentIn_subset _ _), hr,
    minimum_mass_leading_at_original_minimum L A' h,
    minmax_value_eq_of_same_minimum_balls A L A' h hr⟩

end EyringKramer.Provider.Multiwell.Hierarchy

end
