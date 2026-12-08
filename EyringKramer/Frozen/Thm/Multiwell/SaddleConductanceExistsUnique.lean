/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.Multiwell.IsSaddleConductance

import EyringKramer.Provider.Multiwell.SaddleConductanceExistsUnique
/-!
# `EyringKramer.Multiwell.saddleConductance_existsUnique`

A local box with fixed Dirichlet data has a unique positive conductance at each ε.
-/
set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- A local box with fixed Dirichlet data has a unique positive conductance at each ε. -/
theorem saddleConductance_existsUnique {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {z : HeightSaddle L} (N : SaddleBox z) (ε : Ioc (0 : ℝ) 1) :
    (∃! κ, IsSaddleConductance N ε κ) ∧
      ∀ κ, IsSaddleConductance N ε κ → 0 < κ :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.saddleConductance_existsUnique N ε
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer.Multiwell

end
-- FROZEN_ANCHOR_SUFFIX_END
