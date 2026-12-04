/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.Terminals
public import EyringKramer.Frozen.Defs.Gibbs
public import EyringKramer.Frozen.Defs.IsWeakGradient

/-!
# `EyringKramer.capacity`

The capacity of a terminal pair is the infimum of its weighted Dirichlet energies over
admissible Sobolev functions.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The capacity `cap_ε(A,B) = inf {ε ∫ |∇u|² dμ_ε : u ∈ H¹(μ_ε), u = 1 on A, u = 0 on B}`.
`H¹(μ_ε)`: locally Sobolev `u` with `u, ∇u ∈ L²(μ_ε)`; the terminal values are almost-everywhere
equalities on the interiors of `A` and `B`. -/
def capacity {d : ℕ} {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1) : ℝ≥0∞ :=
  ⨅ (u : EuclideanSpace ℝ (Fin d) → ℝ) (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (_ : IsWeakGradient u g ∧ MemLp u 2 (gibbs V ε) ∧ MemLp g 2 (gibbs V ε) ∧
      (∀ᵐ x, x ∈ interior Tm.A → u x = 1) ∧ (∀ᵐ x, x ∈ interior Tm.B → u x = 0)),
    ENNReal.ofReal ε * ∫⁻ x, ‖g x‖ₑ ^ 2 ∂gibbs V ε

end EyringKramer

end
