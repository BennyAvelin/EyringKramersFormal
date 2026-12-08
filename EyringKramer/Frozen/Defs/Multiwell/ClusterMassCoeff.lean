/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.MinimumMassLeading
public import EyringKramer.Frozen.Defs.Multiwell.IsCluster
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.Jet
/-!
# `EyringKramer.Multiwell.clusterMassCoeff`

The coefficient of the cluster mass normalized at the common minimum height h.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The coefficient of the cluster mass normalized at the common minimum height h. -/
def clusterMassCoeff {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (A : MinimumBalls L) (h : ℝ) {v : Set (EuclideanSpace ℝ (Fin d))} (_hv : IsCluster L v)
    (Q : ∀ m : ↥A.minima, (hessianMatrix U.U U.smooth m.val).PosDef) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.univ.filter (fun m : ↥A.minima => m.val ∈ v ∧ U.U m.val = h),
    minimumMassLeading A m *
      massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) n

end EyringKramer.Multiwell

end
