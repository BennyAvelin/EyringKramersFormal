/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Comparison.ReferenceObjects
import EyringKramer.Multiwell.Comparison.ReferenceBounds

/-! # Common loss and level parameters for the pairing estimate -/

public section

open Set

namespace EyringKramer.Multiwell.Comparison

/-- Choose the anchor loss and the level split within the collar and internal-level margins. -/
theorem exists_pairing_parameters {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (N : SaddleNeighborhoods A P.h) (ref : ∀ v : ↥G.V, ClusterMinimum A v.val)
    (_hminRef : ∀ v (m : ClusterMinimum A v.val), U.U (ref v).val.val ≤ U.U m.val.val)
    (_hstart : (ref P.u.val).val = P.m) (σ : ℝ) (hσ : 0 < σ) :
    ∃ η α : ℝ, 0 < η ∧ η < σ / 4 ∧
      (∀ v : {v : ↥G.V // v.val ∉ P.D},
        referenceClimb v.val (ref v.val) + η < L.H - P.h) ∧
      0 < α ∧ α < min (σ / 4) (L.H - N.s) := by
  classical
  -- The internal-level bound works for every reference minimum.
  obtain ⟨η, hη, hηbound⟩ := exists_between
    (lt_min (div_pos hσ (by norm_num : (0 : ℝ) < 4)) (sub_pos.mpr N.below_H))
  refine ⟨η, η, hη, (lt_min_iff.mp hηbound).1, ?_, hη, hηbound⟩
  intro v
  have hclimb :=
    reference_climb_le_sub_of_minimum_heights N v.val (ref v.val)
      (cluster_minimum_depth_of_nontarget P v.val v.property)
  linarith only [hclimb, (lt_min_iff.mp hηbound).2]

end EyringKramer.Multiwell.Comparison

end
