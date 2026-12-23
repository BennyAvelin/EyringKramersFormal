/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.MorsePotential

/-! # `EyringKramer.Multiwell.Hierarchy.thermalScale` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The normalization K_t at potential level t. -/
def thermalScale (d : ℕ) (t : ℝ) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  (ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-t / ε)

end EyringKramer.Multiwell.Hierarchy

end
