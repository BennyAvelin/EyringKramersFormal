/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DirichletGradient
public import EyringKramer.Frozen.Defs.Multiwell.MinimumBalls

/-!
# The continuum min–max values
-/

set_option autoImplicit false

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Spectral

/-- The infimum over k-dimensional weighted H¹ subspaces, followed by the Rayleigh supremum. -/
def minmaxValue {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (ε : Ioc (0 : ℝ) 1)
    (k : ℕ+) : ℝ :=
  let μ := volume.withDensity fun x => ENNReal.ofReal (Real.exp (-U.U x / ε))
  let B := ⋃ m : ↥A.minima, ⋃ _ : ∃ v ∈ D, m.val ∈ v,
    Metric.closedBall m.val (A.radius m)
  sInf {r : ℝ | ∃ W : Submodule ℝ (Lp ℝ 2 μ),
    Module.finrank ℝ W = (k : ℕ) ∧
    (∀ f ∈ W, ∃ g : Lp (EuclideanSpace ℝ (Fin d)) 2 μ,
      DirichletGradient U ε B f g) ∧
    r = sSup {q : ℝ | ∃ f ∈ W, f ≠ 0 ∧
      ∃ g : Lp (EuclideanSpace ℝ (Fin d)) 2 μ,
        DirichletGradient U ε B f g ∧
        q = (ε : ℝ) * (∫ x, ‖g x‖ ^ 2 ∂μ) / (∫ x, (f x) ^ 2 ∂μ)}}

end EyringKramer.Multiwell.Spectral

end
