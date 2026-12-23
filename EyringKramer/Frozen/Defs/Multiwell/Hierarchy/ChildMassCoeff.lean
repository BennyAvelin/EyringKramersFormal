/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ChildBottom
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.Minima
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.Jet

/-! # `EyringKramer.Multiwell.Hierarchy.childMassCoeff` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The coefficient of the mass of a child normalized at its own bottom. -/
def childMassCoeff {d : ℕ} {U : MorsePotential d}
    (P : Merger U) (v : ↥P.children)
    (Q : ∀ m : ↥(minima U), (hessianMatrix U.U U.smooth m.val).PosDef) (n : ℕ) : ℝ :=
  let b := childBottom P v
  ∑ m ∈ Finset.univ.filter (fun m : ↥(minima U) => m.val ∈ v.val ∧ U.U m.val = b),
    ((2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (hessianMatrix U.U U.smooth m.val).det) *
      massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) n

end EyringKramer.Multiwell.Hierarchy

end
