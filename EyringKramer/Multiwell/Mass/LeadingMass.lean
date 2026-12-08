/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterMassLeading
public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart

import EyringKramer.Multiwell.Geometry.Minima

/-! # Positivity of the starting cluster's leading mass -/

public section

namespace EyringKramer.Multiwell.Mass

/-- The designated starting minimum contributes a positive factor to the depth-filtered sum. -/
theorem starting_cluster_massLeading_pos {d : ℕ} {U : MorsePotential d}
    {L : CommonHeight U} {G : ClusterGraph L} {A : MinimumBalls L}
    (P : ClusterStart G A) :
    0 < clusterMassLeading A P.h (G.vertex_cluster P.u.val.val P.u.val.property) := by
  classical
  unfold clusterMassLeading
  apply Finset.sum_pos
  · intro m _
    have hdet : 0 < (hessianMatrix U.U U.smooth m.val).det :=
      (Geometry.hessian_posDef_of_isLocalMin U m.val
        ((A.mem_minima m.val).mp m.property)).det_pos
    exact div_pos
      (Real.rpow_pos_of_pos (mul_pos two_pos Real.pi_pos) _)
      (Real.sqrt_pos.mpr hdet)
  · exact ⟨P.m, Finset.mem_filter.mpr
      ⟨Finset.mem_univ P.m, P.m_mem, P.m_height⟩⟩

end EyringKramer.Multiwell.Mass

end
