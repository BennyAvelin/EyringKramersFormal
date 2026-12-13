/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.MorsePotential
public import EyringKramer.Frozen.Defs.IsWeakGradient

/-!
# The weighted Dirichlet Sobolev carrier
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

/-- A weighted L² function and its weighted L² weak gradient, with zero data on B. -/
def DirichletGradient {d : ℕ} (U : MorsePotential d) (ε : Ioc (0 : ℝ) 1)
    (B : Set (EuclideanSpace ℝ (Fin d)))
    (f : Lp ℝ 2 (volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U.U x / ε))))
    (g : Lp (EuclideanSpace ℝ (Fin d)) 2
      (volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U.U x / ε)))) : Prop :=
  IsWeakGradient (fun x => f x) (fun x => g x) ∧
    ∀ᵐ x ∂volume, x ∈ B → f x = 0

end EyringKramer.Multiwell.Spectral

end
