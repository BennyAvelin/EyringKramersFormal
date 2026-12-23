/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerLabelling
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MergerLabellingDescending
import EyringKramer.Multiwell.Hierarchy.Geometry.ChildBottom
import EyringKramer.Multiwell.Hierarchy.Geometry.MinimumBalls
import EyringKramer.Multiwell.Hierarchy.Geometry.SaddleBoxes
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels

/-! # Original geometry and descending labels for spectral assembly -/

public section

namespace EyringKramer.Multiwell.Hierarchy

/-- Minimum balls and descending labels exist, with saddle boxes for every minimum-ball family. -/
theorem assembly_geometry_exists {d : ℕ} (U : MorsePotential d) :
    Nonempty (MinimumBallFamily U) ∧ Nonempty (MergerLabelling U) ∧
      ∀ A : MinimumBallFamily U, Nonempty (SaddleBoxFamily A) := by
  obtain ⟨initial, hinitial⟩ := exists_global_minimum U
  obtain ⟨_, _, pick, hpick⟩ := exists_descending_minimum_choices U
  obtain ⟨M, _, _⟩ :=
    (mergerLabellingDescending U).2.1 initial (fun m => hinitial m.val) pick hpick
  exact ⟨exists_minimumBallFamily U, ⟨M⟩, exists_saddleBoxFamily⟩

end EyringKramer.Multiwell.Hierarchy

end
