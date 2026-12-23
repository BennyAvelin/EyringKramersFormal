/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MinimumBallFamily
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DirichletGradient

/-! # Dirichlet min–max values -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- Infimum over admissible subspaces of dimension `k` of the supremum of the Gibbs-weighted
Rayleigh quotient on their nonzero vectors. The Dirichlet condition is imposed on the union
of the closed minimum balls indexed by `D`. -/
def minmaxValue {d : ℕ} {U : MorsePotential d} (A : MinimumBallFamily U)
    (D : Finset ↥(minima U)) (ε : Ioc (0 : ℝ) 1) (k : ℕ+) : ℝ :=
  let μ := volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U.U x / ε))
  let B := ⋃ m ∈ D, Metric.closedBall m.val (A.radius m)
  sInf {r : ℝ | ∃ W : Submodule ℝ (Lp ℝ 2 μ),
    Module.finrank ℝ W = (k : ℕ) ∧
    (∀ f ∈ W, ∃ g : Lp (EuclideanSpace ℝ (Fin d)) 2 μ,
      Spectral.DirichletGradient U ε B f g) ∧
    r = sSup {q : ℝ | ∃ f ∈ W, f ≠ 0 ∧
      ∃ g : Lp (EuclideanSpace ℝ (Fin d)) 2 μ,
        Spectral.DirichletGradient U ε B f g ∧
        q = (ε : ℝ) * (∫ x, ‖g x‖ ^ 2 ∂μ) / (∫ x, (f x) ^ 2 ∂μ)}}

end EyringKramer.Multiwell.Hierarchy

end
