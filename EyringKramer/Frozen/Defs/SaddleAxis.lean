/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import Mathlib
public import EyringKramer.Frozen.Defs.SaddleProj

/-!
# `EyringKramer.saddleAxis`

A canonical unstable unit vector at the saddle, chosen by a fixed coordinate and sign
convention.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer

/-- The canonical unit vector `e` spanning the unstable direction at the saddle. With
`Π = saddleProj V = e eᵀ`, let `k` be the first coordinate at which the diagonal entry
`Π_kk = e_k²` is largest; then `e = Π e_k / √Π_kk`. Sign convention: the coordinate of `e` of
largest absolute value (the first such) is positive. -/
def saddleAxis {d : ℕ} (V : EKPotential d) : EuclideanSpace ℝ (Fin d) :=
  have hd : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, Nat.lt_of_lt_of_le (Nat.succ_pos 1) V.isEKPotential.two_le_dim⟩, Finset.mem_univ _⟩
  let k := (Finset.univ.filter fun i => saddleProj V i i =
      Finset.univ.sup' hd fun j => saddleProj V j j).min' (by
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hd fun j => saddleProj V j j
    exact ⟨j, by simp [hjeq]⟩)
  (Real.sqrt (saddleProj V k k))⁻¹ • WithLp.toLp 2 (saddleProj V *ᵥ Pi.single k 1)

end EyringKramer

end
