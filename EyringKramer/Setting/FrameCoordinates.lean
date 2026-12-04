/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Foundations.SaddleCoordinates

/-!
# Transverse coordinates in an orthogonal saddle frame

The coordinates split into the first axis and its orthogonal complement.
`frameTransverse` maps the transverse coordinates into the ambient space, and
`frameTransverseHessian` represents the saddle Hessian on the transverse frame vectors.
-/

@[expose] public noncomputable section

open Matrix

namespace EyringKramer

/-- The coordinate following the longitudinal coordinate, for `y ∈ ℝ^(d-1)`. -/
def transverseIdx {d : ℕ} (j : Fin (d - 1)) : Fin d :=
  ⟨j.val + 1, by have := j.isLt; omega⟩

/-- Distinct transverse indices give distinct ambient coordinates. -/
theorem transverseIdx_injective {d : ℕ} : Function.Injective (transverseIdx (d := d)) := by
  intro i j h
  exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))

/-- Insert zero as the first coordinate: `y ↦ (0,y)`. -/
def transverseInsert {d : ℕ} (y : EuclideanSpace ℝ (Fin (d - 1))) :
    EuclideanSpace ℝ (Fin d) :=
  ∑ j, y j • EuclideanSpace.single (transverseIdx j) 1

/-- Apply the orthogonal map `O` to the vector obtained by inserting zero as the first
coordinate of `y`. -/
def frameTransverse {d : ℕ}
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin (d - 1))) : EuclideanSpace ℝ (Fin d) :=
  O (transverseInsert y)

/-- The matrix of the Hessian of `V.U` at `V.z` on the transverse columns of `O`. -/
def frameTransverseHessian {d : ℕ} (V : EKPotential d)
    (O : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ :=
  Matrix.of fun i j =>
    WithLp.ofLp (O (EuclideanSpace.single (transverseIdx i) 1)) ⬝ᵥ
      hessianMatrix V.U V.isEKPotential.smooth V.z *ᵥ
        WithLp.ofLp (O (EuclideanSpace.single (transverseIdx j) 1))

end EyringKramer

end
