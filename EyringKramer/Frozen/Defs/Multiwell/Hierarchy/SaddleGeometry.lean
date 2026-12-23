/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IndexOnePoint

/-! # `EyringKramer.Multiwell.Hierarchy.saddleGeometry` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The canonical unstable unit axis, negative eigenvalue magnitude, and reflected Hessian. -/
def saddleGeometry {d : ℕ} {U : MorsePotential d} (z : IndexOnePoint U) :
    EuclideanSpace ℝ (Fin d) × ℝ × Matrix (Fin d) (Fin d) ℝ :=
  let H := hessianMatrix U.U U.smooth z.val
  let proj := cfc (fun x : ℝ => if x < 0 then (1 : ℝ) else 0) H
  have hd : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, U.dim_pos⟩, Finset.mem_univ _⟩
  let k := (Finset.univ.filter fun i => proj i i =
      Finset.univ.sup' hd fun j => proj j j).min' (by
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hd fun j => proj j j
    exact ⟨j, by simp [hjeq]⟩)
  let e : EuclideanSpace ℝ (Fin d) :=
    (Real.sqrt (proj k k))⁻¹ • WithLp.toLp 2 (proj *ᵥ Pi.single k 1)
  let lam := -(WithLp.ofLp e ⬝ᵥ H *ᵥ WithLp.ofLp e)
  (e, lam, H + (2 * lam) • Matrix.vecMulVec (WithLp.ofLp e) (WithLp.ofLp e))


end EyringKramer.Multiwell.Hierarchy

end
