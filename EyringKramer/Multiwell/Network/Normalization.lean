/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterMass
public import EyringKramer.Frozen.Defs.Multiwell.GroundedLaplacian

/-!
# Normalized network data

The conductance and mass scales remove the original saddle height and minimum depth,
respectively. The matrix coefficient uses the grounded Laplacian with signed weights.
-/

@[expose] public noncomputable section

open Set

namespace EyringKramer.Multiwell.Network

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

/-- The exact saddle conductance divided by its common saddle-height scale. -/
def normalizedConductance (L : CommonHeight U) (ε : Ioc (0 : ℝ) 1) (κ : ℝ) : ℝ :=
  κ / ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L.H / ε))

/-- The exact mass of a cluster divided by the common minimum-depth scale. -/
def normalizedClusterMass (A : MinimumBalls L) (h : ℝ)
    {v : Set (EuclideanSpace ℝ (Fin d))} (hv : IsCluster L v) (ε : Ioc (0 : ℝ) 1) : ℝ :=
  clusterMass A hv ε / ((ε : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-h / ε))

/-- The coefficient of the grounded matrix at order `n` from local relative coefficients. -/
def networkMatrixCoeff (G : ClusterGraph L) (D : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (g₀ : ↥G.E → ℝ) (b : ↥G.E → ℕ → ℝ) (n : ℕ) :
    Matrix {v : ↥G.V // v.val ∉ D} {v : ↥G.V // v.val ∉ D} ℝ :=
  groundedLaplacian G D (fun z => g₀ z * b z n)

end EyringKramer.Multiwell.Network

end
