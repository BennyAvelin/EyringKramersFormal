/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Lib.Geometry.Hypersurface
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-! # The tangential Jacobian bound

The intrinsic tangent span of a regular hypersurface has dimension `d - 1`.
Each singular value of the restricted derivative is bounded by the ambient
derivative norm, so their product gives the desired bound.
-/

public noncomputable section

open Filter Set Topology

namespace EyringKramer

/-- For a `C¹` map `π` into dimension `d - 1` at a point `x` on a regular hypersurface
in dimension `d`, the tangential Jacobian is at most `‖fderiv ℝ π x‖ ^ (d - 1)`.
In particular, it is at most one if the ambient derivative norm is at most one. -/
theorem tangentialJacobian_le_derivative_norm {d : ℕ}
    (S : Set (EuclideanSpace ℝ (Fin d))) (hS : IsC1Hypersurface S)
    (π : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1)))
    (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ S) (_hπ : ContDiffAt ℝ 1 π x) :
    tangentialJacobian S π x ≤ ‖fderiv ℝ π x‖ ^ (d - 1) ∧
      (‖fderiv ℝ π x‖ ≤ 1 → tangentialJacobian S π x ≤ 1) := by
  let A := (fderiv ℝ π x).comp (tangentSpan S x).subtypeL
  have hsing (i : ℕ) : A.toLinearMap.singularValues i ≤ ‖fderiv ℝ π x‖ := by
    apply LinearMap.singularValues_le_of_norm_apply_le (norm_nonneg _)
    intro v
    exact (fderiv ℝ π x).le_opNorm v
  have hbound : tangentialJacobian S π x ≤ ‖fderiv ℝ π x‖ ^ (d - 1) := by
    change A.toLinearMap.normDet ≤ _
    rw [LinearMap.normDet_eq_prod_singularValues]
    calc
      _ ≤ ∏ _i ∈ Finset.range (Module.finrank ℝ (tangentSpan S x)),
          ‖fderiv ℝ π x‖ :=
        Finset.prod_le_prod₀ (fun i _ ↦ A.toLinearMap.singularValues_nonneg i)
          (fun i _ ↦ hsing i)
      _ = _ := by simp only [Finset.prod_const, Finset.card_range, hS.finrank_tangentSpan hx]
  refine ⟨hbound, fun hnorm ↦ hbound.trans ?_⟩
  exact pow_le_one₀ (norm_nonneg _) hnorm

end EyringKramer

end
