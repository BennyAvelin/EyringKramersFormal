/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.IsMeanHittingTime

import EyringKramer.Poisson.Exhaustion
import EyringKramer.Poisson.Regularity
import EyringKramer.Poisson.Variational

/-!
# Existence and uniqueness for the mean hitting time

The continuous representative of the variational solution, together with comparison on
bounded exhaustions, yields the pointwise minimal nonnegative classical solution.
-/

public section

open Set

namespace EyringKramer.Provider

/-- At each noise `ε ∈ (0, 1]`, there is a unique pointwise minimal nonnegative classical
solution of `-L_ε T = 1` off `B` with `T = 0` on `B`. -/
theorem meanHittingTime_existsUnique {d : ℕ} (V : EKPotential d) (Tm : Terminals V)
    (ε : Ioc (0 : ℝ) 1) : ∃! T, IsMeanHittingTime Tm ε T := by
  obtain ⟨T, g, hT, _⟩ := Poisson.weak_poisson_exists_unique V Tm ε
  obtain ⟨S, _, hSweak, hS⟩ := Poisson.weak_poisson_classical_representative V Tm ε T g hT
  have hSminimal := Poisson.weak_poisson_minimal V Tm ε S g hSweak
  refine ⟨S, ⟨hS, hSminimal⟩, ?_⟩
  intro U hU
  exact funext fun x => le_antisymm (hU.2 S hS x) (hSminimal U hU.1 x)

end EyringKramer.Provider

end
