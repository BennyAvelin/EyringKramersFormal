/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.HeightSaddleProj

/-!
# HeightSaddleAxis

The canonical unstable direction at an arbitrary common-height saddle.
-/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Filter Topology Set Matrix MvPolynomial
open scoped ENNReal NNReal Laplacian InnerProductSpace RealInnerProductSpace

namespace EyringKramer.Multiwell

/-- The canonical unstable axis. Choose the first coordinate maximizing the diagonal
of the negative spectral projection and normalize the corresponding column, as in
`EyringKramer.saddleAxis`. -/
def HeightSaddle.axis {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (z : HeightSaddle L) : EuclideanSpace ℝ (Fin d) :=
  have hd : (Finset.univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0, U.dim_pos⟩, Finset.mem_univ _⟩
  let k := (Finset.univ.filter fun i => z.proj i i =
      Finset.univ.sup' hd fun j => z.proj j j).min' (by
    obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_sup' hd fun j => z.proj j j
    exact ⟨j, by simp [hjeq]⟩)
  (Real.sqrt (z.proj k k))⁻¹ • WithLp.toLp 2 (z.proj *ᵥ Pi.single k 1)

end EyringKramer.Multiwell

end
