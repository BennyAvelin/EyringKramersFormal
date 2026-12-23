/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Network.MergerForms

/-! # Oriented endpoints for merger Laplacians -/

public noncomputable section

namespace EyringKramer.Multiwell.Hierarchy

/-- Select the unique oriented pair of children incident to each saddle edge. -/
def MergerEndpoints.canonical {d : ℕ} {U : MorsePotential d} (P : Merger U) :
    MergerEndpoints P :=
  let pair := fun z => ((mergerEdge_endpoints_and_walks P).2.2.1 z).exists
  ⟨fun z => (pair z).choose.1, fun z => (pair z).choose.2, fun z => (pair z).choose_spec.2⟩

end EyringKramer.Multiwell.Hierarchy

end
