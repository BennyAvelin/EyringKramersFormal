/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ActiveChildren
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerEdges
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.RelayChildren
public import EyringKramer.Multiwell.Spectral.Foundations.Carriers

/-! # The finite index carriers of the hierarchy -/

@[expose] public noncomputable section

namespace EyringKramer.Multiwell.Hierarchy

variable {d : ℕ} {U : MorsePotential d}

/-- A local minimum of the original potential. -/
abbrev Minimum (U : MorsePotential d) := ↥(minima U)

/-- The selected original minima whose balls are pinned. -/
abbrev Pins (U : MorsePotential d) := Finset (Minimum U)

/-- A saddle with distinct descending clusters. -/
abbrev SeparatingSaddle (U : MorsePotential d) :=
  {z : Spectral.Point d // IsSeparatingSaddle U z}

/-- An original minimum outside the pinned set. -/
abbrev FreeMinimum (D : Pins U) := {m : Minimum U // m ∉ D}

/-- A full strict sublevel component in the merger. -/
abbrev Child (P : Merger U) := ↥P.children

/-- An edge of the merger, indexed by its own separating saddle. -/
abbrev MergerEdge (P : Merger U) := ↥P.edges

/-- One of the distinct bottoms available at a merger for these pins. -/
abbrev Bottom (D : Pins U) (P : Merger U) := ↥(availableBottoms D P)

/-- An unpinned child at the selected bottom. -/
abbrev ActiveChild (D : Pins U) (P : Merger U) (b : Bottom D P) :=
  ↥(activeChildren D P b)

/-- An unpinned child with bottom strictly above the selected bottom. -/
abbrev RelayChild (D : Pins U) (P : Merger U) (b : Bottom D P) :=
  ↥(relayChildren D P b)

open Classical in
/-- The original minima lying in the full child component. -/
def childMinima (P : Merger U) (v : Child P) : Finset (Minimum U) :=
  (Finset.univ : Finset (Minimum U)).filter (fun m => m.val ∈ v.val)

variable {D : Pins U} {P : Merger U} {b : Bottom D P}

/-- The point underlying a minimum belongs to the finite set of minima. -/
theorem Minimum.val_mem_minima (m : Minimum U) : m.val ∈ minima U := m.property

/-- A child forgets to a component in the merger's child finset. -/
theorem Child.val_mem_children (v : Child P) : v.val ∈ P.children := v.property

/-- An edge forgets to a separating saddle in the merger's edge finset. -/
theorem MergerEdge.val_mem_edges (z : MergerEdge P) : z.val ∈ P.edges := z.property

/-- The level of a bottom belongs to the available bottom finset. -/
theorem Bottom.val_mem_availableBottoms (b : Bottom D P) :
    b.val ∈ availableBottoms D P := b.property

/-- Membership in the leaf finset is membership of the point in the full component. -/
@[simp] theorem mem_childMinima {v : Child P} {m : Minimum U} :
    m ∈ childMinima P v ↔ m.val ∈ v.val := by
  classical
  simp only [childMinima, Finset.mem_filter, Finset.mem_univ, true_and]

end EyringKramer.Multiwell.Hierarchy

end
