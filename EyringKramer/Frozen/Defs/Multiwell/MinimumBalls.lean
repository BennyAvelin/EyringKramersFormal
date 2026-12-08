/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.CommonHeight
public import TauCeti.Analysis.ODE.ForwardSemiflow.Basic
/-!
# `EyringKramer.Multiwell.MinimumBalls`

Fixed small closed balls at all local minima, forward invariant under the gradient flow and
attracted to their centers.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- Fixed small closed balls at all local minima, forward invariant under the gradient flow and
attracted to their centers. -/
structure MinimumBalls {d : ℕ} {U : MorsePotential d} (L : CommonHeight U) where
  minima : Finset (EuclideanSpace ℝ (Fin d))
  mem_minima : ∀ x, x ∈ minima ↔ IsLocalMin U.U x
  radius : ↥minima → ℝ
  radius_pos : ∀ m, 0 < radius m
  disjoint : Pairwise fun m n : ↥minima =>
    Disjoint (Metric.closedBall m.val (radius m)) (Metric.closedBall n.val (radius n))
  below : ∀ m : ↥minima, U.U m.val < L.H →
    Metric.closedBall m.val (radius m) ⊆ connectedComponentIn {x | U.U x < L.H} m.val
  above : ∀ m : ↥minima, L.H < U.U m.val →
    Metric.closedBall m.val (radius m) ⊆ {x | L.H < U.U x}
  invariant : ∀ m : ↥minima, ∀ x ∈ Metric.closedBall m.val (radius m), ∀ t ≥ (0 : ℝ),
    TauCeti.forwardSemiflow (fun y => -gradient U.U y) univ t x ∈
      Metric.closedBall m.val (radius m)
  attracts : ∀ m : ↥minima, ∀ x ∈ Metric.closedBall m.val (radius m),
    Tendsto (fun t => TauCeti.forwardSemiflow (fun y => -gradient U.U y) univ t x)
      atTop (𝓝 m.val)

end EyringKramer.Multiwell

end
