/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance
import EyringKramer.Multiwell.LocalSaddle.BoxMinimization

/-!
# Provider for `EyringKramer.Multiwell.saddleConductance_existsUnique`

This module proves the existence, uniqueness and positivity of the local saddle conductance
stated in `EyringKramer/Frozen/Thm/Multiwell/SaddleConductanceExistsUnique.lean`.
-/

public section

open Set EyringKramer.Multiwell

namespace EyringKramer.Provider.Multiwell

/-- A local box with fixed Dirichlet data has a unique positive conductance at each ε. -/
theorem saddleConductance_existsUnique {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (ε : Ioc (0 : ℝ) 1) :
    (∃! κ, IsSaddleConductance N ε κ) ∧
      ∀ κ, IsSaddleConductance N ε κ → 0 < κ :=
  LocalSaddle.conductance_exists_unique N ε

end EyringKramer.Provider.Multiwell
