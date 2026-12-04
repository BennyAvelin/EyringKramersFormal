/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.Terminals
public import EyringKramer.Frozen.Defs.SeparatingSurfaces

/-!
# `EyringKramer.minCut`

The infimum of Gibbs-weighted hypersurface areas separating a terminal pair.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The separating area `V_ε(A,B) = inf_{Σ ∈ 𝒮(A,B)} ∫_Σ e^{-U/ε} d𝓗^{d-1}`, with the Euclidean
(Lebesgue-normalized) Hausdorff measure `μHE[d-1]`. -/
def minCut {d : ℕ} {V : EKPotential d} (Tm : Terminals V) (ε : Ioc (0 : ℝ) 1) : ℝ≥0∞ :=
  ⨅ S ∈ separatingSurfaces Tm.A Tm.B,
    ∫⁻ x in S, ENNReal.ofReal (Real.exp (-V.U x / ε)) ∂μHE[d - 1]

end EyringKramer

end
