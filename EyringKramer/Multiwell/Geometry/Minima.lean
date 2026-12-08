/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls

import EyringKramer.Setting.HessianTests

/-! # Local minima of a multiwell potential -/

public section

namespace EyringKramer.Multiwell.Geometry

/-- The local minima are exactly the supplied ball centers, so they form a compact finite set. -/
theorem local_minima_eq_finset {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) :
    {x | IsLocalMin U.U x} = (A.minima : Set (EuclideanSpace ℝ (Fin d))) ∧
      IsCompact {x | IsLocalMin U.U x} ∧ Set.Finite {x | IsLocalMin U.U x} := by
  have h : {x | IsLocalMin U.U x} = (A.minima : Set (EuclideanSpace ℝ (Fin d))) :=
    Set.ext fun x => (A.mem_minima x).symm
  refine ⟨h, ?_⟩
  rw [h]
  exact ⟨A.minima.finite_toSet.isCompact, A.minima.finite_toSet⟩

/-- At any local minimum of a Morse potential, the Hessian is positive definite. -/
theorem hessian_posDef_of_isLocalMin {d : ℕ} (U : MorsePotential d)
    (m : EuclideanSpace ℝ (Fin d)) (hm : IsLocalMin U.U m) :
    (hessianMatrix U.U U.smooth m).PosDef := by
  have hC2 : ContDiffAt ℝ 2 U.U m :=
    (U.smooth.of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  exact ((hessian_tests U.U m hC2).2 hm).2 (U.morse m hm.fderiv_eq_zero)

end EyringKramer.Multiwell.Geometry

end
