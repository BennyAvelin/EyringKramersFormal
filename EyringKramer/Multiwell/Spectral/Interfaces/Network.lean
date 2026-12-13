/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.GroundedGreen
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import EyringKramer.Multiwell.Network.GroundedForm

/-! # The grounded network matrix -/

public section

open Matrix
open scoped BigOperators

namespace EyringKramer.Multiwell.Spectral.Interfaces

/-- The grounded Laplacian is symmetric and its quadratic form sums weighted edge squares. -/
theorem groundedLaplacian_quadratic {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (D : Finset (Set (Point d))) (w : ↥G.E → ℝ) :
    (groundedLaplacian G D w).IsSymm ∧ ∀ f : FreeVertex G D → ℝ,
      dotProduct f (groundedLaplacian G D w *ᵥ f) = ∑ z, w z * (edgeDifference G D z f)^2 := by
  constructor
  · apply Matrix.IsSymm.ext
    intro i j
    simp only [groundedLaplacian, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _
  · intro f
    exact (groundedEdgeForm_eq_dotProduct_mulVec G D w f f).symm.trans
      (networkEnergy_eq_sum G D w f)

/-- Scaling all edge weights scales the grounded Laplacian. -/
theorem groundedLaplacian_smul {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (D : Finset (Set (Point d))) (w : ↥G.E → ℝ) (a : ℝ) :
    groundedLaplacian G D (fun e => a * w e) = a • groundedLaplacian G D w := by
  ext i j
  simp only [groundedLaplacian, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-- The grounded Green matrix and its action on loads are the grounded inverse. -/
theorem groundedGreen_eq_inverse {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (D : Finset (Set (Point d))) (w : ↥G.E → ℝ)
    (h0 : IsUnit (groundedLaplacian G D w).det) :
    groundedGreen G D w h0 = (groundedLaplacian G D w)⁻¹ ∧
      ∀ m : FreeVertex G D → ℝ,
        groundedGreen G D w h0 *ᵥ m = (groundedLaplacian G D w)⁻¹ *ᵥ m := by
  exact ⟨rfl, fun _ => rfl⟩

end EyringKramer.Multiwell.Spectral.Interfaces

end
