/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.GroundedLaplacian

/-!
# Grounded edge pairings

The finite edge pairing takes arbitrary signed weights, so it applies to exact and leading
conductances as well as to higher-order coefficients.
-/

@[expose] public noncomputable section

open Set
open scoped BigOperators

namespace EyringKramer.Multiwell

variable {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}

/-- The bilinear pairing of grounded vectors obtained by summing weighted edge differences. -/
def groundedEdgeForm (G : ClusterGraph L) (D : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (g : ↥G.E → ℝ) (f k : {v : ↥G.V // v.val ∉ D} → ℝ) : ℝ :=
  ∑ z, g z * edgeDifference G D z f * edgeDifference G D z k

/-- The energy of a grounded vector. With exact conductance weights this is the network energy. -/
def networkEnergy (G : ClusterGraph L) (D : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (g : ↥G.E → ℝ) (f : {v : ↥G.V // v.val ∉ D} → ℝ) : ℝ :=
  groundedEdgeForm G D g f f

theorem networkEnergy_eq_sum (G : ClusterGraph L) (D : Finset (Set (EuclideanSpace ℝ (Fin d))))
    (g : ↥G.E → ℝ) (f : {v : ↥G.V // v.val ∉ D} → ℝ) :
    networkEnergy G D g f = ∑ z, g z * edgeDifference G D z f ^ 2 := by
  simp only [networkEnergy, groundedEdgeForm, pow_two, mul_assoc]

/-- The pairing on coordinate vectors gives the entries of the grounded Laplacian. -/
theorem groundedEdgeForm_coordinate (G : ClusterGraph L)
    (D : Finset (Set (EuclideanSpace ℝ (Fin d)))) (g : ↥G.E → ℝ)
    (v w : {v : ↥G.V // v.val ∉ D}) :
    groundedEdgeForm G D g (fun a => if a = v then 1 else 0)
      (fun a => if a = w then 1 else 0) = groundedLaplacian G D g v w := by
  rw [groundedLaplacian, Matrix.of_apply]
  rfl

end EyringKramer.Multiwell

end
