/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterGraph
public import EyringKramer.Frozen.Defs.Multiwell.SaddleLeading

import EyringKramer.Multiwell.Geometry.SaddleSpectrum

/-!
# Positivity of the leading saddle conductances

The canonical unstable eigenvalue is positive and the Morse Hessian is nonsingular.
These facts give strict positivity of the leading conductance at every edge.
-/

public section

namespace EyringKramer.Multiwell.Network

/-- Every retained saddle has a strictly positive leading conductance. -/
theorem saddle_leading_pos {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    (G : ClusterGraph L) (z : ↥G.E) : 0 < saddleLeading z.val := by
  have hpi : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hlam : 0 < z.val.lam := (Geometry.height_saddle_axis_spec z.val).1
  have hdet : 0 < |(hessianMatrix U.U U.smooth z.val.val).det| :=
    abs_pos.mpr (U.morse z.val.val z.val.property.1)
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hpi _) hlam)
    (mul_pos hpi (Real.sqrt_pos.mpr hdet))

end EyringKramer.Multiwell.Network
