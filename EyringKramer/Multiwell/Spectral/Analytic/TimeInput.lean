/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.ClusterStart
public import EyringKramer.Frozen.Defs.Multiwell.IsMinimumBallTarget
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.DepthCondition
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PathCondition
public import EyringKramer.Multiwell.Spectral.Foundations.Forms
import EyringKramer.Multiwell.Geometry.Targets

/-! # Depth and target geometry for the single slow well -/

set_option autoImplicit false

public section

namespace EyringKramer.Multiwell.Spectral.Analytic

set_option linter.unusedVariables false in
/-- A cluster start satisfies the depth condition, has a nonempty grounded target, and
contains a minimum at the reference height in its free starting cluster. -/
theorem clusterStart_depth_and_targets {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A)
    (hpath : PathCondition G A P.D P.targets_subset P.targets_nonempty P.h)
    (hsingle : slowVertices G A P.D P.h = {P.u}) :
    DepthCondition G A P.D P.h ∧ P.h < L.H ∧ P.D ⊆ G.V ∧ P.D.Nonempty ∧ P.u.val.val ∉ P.D ∧
      (∃ m : ↥A.minima, m.val ∈ P.u.val.val ∧ U.U m.val = P.h) := by
  refine ⟨?_, P.h_lt_H, P.targets_subset, P.targets_nonempty, P.u.property,
    ⟨P.m, P.m_mem, P.m_height⟩⟩
  intro m hm
  refine ⟨P.nontarget_depth m hm, ?_⟩
  intro h_height
  obtain ⟨v, hv, hmv⟩ := P.depth_in_component m hm h_height
  exact ⟨v, hv, fun hvD => hm v hvD hmv, hmv⟩

/-- The absorbing set is the union of the target minimum balls. -/
theorem absorbingSet_target {d : ℕ} {U : MorsePotential d} {L : CommonHeight U}
    {G : ClusterGraph L} {A : MinimumBalls L} (P : ClusterStart G A) :
    absorbingSet P = targetSet A P.D ∧ Nonempty (IsMinimumBallTarget U (absorbingSet P)) :=
  ⟨rfl, ⟨Geometry.absorbingSet_isMinimumBallTarget P⟩⟩

end EyringKramer.Multiwell.Spectral.Analytic

end
