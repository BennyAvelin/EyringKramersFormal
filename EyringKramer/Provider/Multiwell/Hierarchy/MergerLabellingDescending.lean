/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.Depth
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ChildBottom
import EyringKramer.Multiwell.Hierarchy.Geometry.DepthCount
import EyringKramer.Multiwell.Hierarchy.Geometry.LabellingFold
import EyringKramer.Multiwell.Hierarchy.Geometry.MergerLabelling

/-! # The descending labelling of the finite merger tree -/

set_option autoImplicit false

public noncomputable section

open Set
open EyringKramer.Multiwell EyringKramer.Multiwell.Hierarchy

namespace EyringKramer.Provider.Multiwell.Hierarchy

open Classical in
/-- A list of all mergers without duplicates exists in nonincreasing height order. A choice
of global lowest minimum and lowest minimum in each child determines a unique labelling
using the chosen initial minimum and the given choices on noninherited children.

Every child representative attains its child bottom. Traversing the mergers strictly above
a cutoff assigns exactly the minima labelled strictly above it. The full traversal assigns
all minima. Their number is one plus the sum over mergers of `P.children.card - 1`.
Among a merger's leaves only its inherited minimum has label strictly above the merger
height. Each strict-sublevel component at a separating height or at the top level has a
unique representative with label at least that level. The representative persists between
such levels when the components have the same leaf set.

A child's representative has depth at least the merger height minus the child bottom,
with strict inequality exactly in the inherited child. Every other minimum in the child
has depth strictly below that difference. -/
theorem mergerLabellingDescending {d : ℕ} (U : MorsePotential d) :
  let Min := ↥(minima U)
  let lowest := fun (P : Merger U) (v : ↥P.children) (m : Min) =>
    m.val ∈ v.val ∧ U.U m.val = childBottom P v
  let heights := {H : WithTop ℝ | H = ⊤ ∨ ∃ z, IsSeparatingSaddle U z ∧ H = ↑(U.U z)}
  let cluster := fun (H : WithTop ℝ) (v : Set (EuclideanSpace ℝ (Fin d))) =>
    ∃ x, (U.U x : WithTop ℝ) < H ∧
      v = connectedComponentIn {y | (U.U y : WithTop ℝ) < H} x
  let leaves := fun (v : Set (EuclideanSpace ℝ (Fin d))) => {m : Min | m.val ∈ v}
  let order := fun (ps : List (Merger U)) =>
    ps.Nodup ∧ ps.Pairwise (fun P Q => Q.val.1 ≤ P.val.1) ∧ ∀ P, P ∈ ps
  let assigned := fun (initial : Min) (pick : (P : Merger U) → ↥P.children → Min)
      (ps : List (Merger U)) =>
    ps.foldl (fun (old : Finset Min) P => old ∪
      ((P.children.attach.filter fun v => ∀ m ∈ old, m.val ∉ v.val).image (pick P)))
      {initial}
  (∃ ps, order ps) ∧
  (∀ (initial : Min), (∀ m : Min, U.U initial.val ≤ U.U m.val) →
    ∀ (pick : (P : Merger U) → ↥P.children → Min), (∀ P v, lowest P v (pick P v)) →
    ∃! M : MergerLabelling U, M.val.initial = initial ∧
      ∀ P v, (M.val.inherited P).val ∉ v.val → M.val.representative P v = pick P v) ∧
  ∀ M : MergerLabelling U,
    (∀ P v, lowest P v (M.val.representative P v)) ∧
    (∀ ps, order ps →
      (∀ H, assigned M.val.initial M.val.representative (ps.filter (fun P => H < P.val.1)) =
        Finset.univ.filter (fun m => (H : WithTop ℝ) < M.val.label m)) ∧
      assigned M.val.initial M.val.representative ps = Finset.univ ∧
      1 + (ps.map (fun P => P.children.card - 1)).sum = (minima U).card) ∧
    (∀ P m, ((P.val.1 : WithTop ℝ) < M.val.label m ∧
        (∃ v ∈ P.children, m.val ∈ v)) ↔ m = M.val.inherited P) ∧
    (∀ H ∈ heights, ∀ v, cluster H v → ∃! m : Min, m ∈ leaves v ∧ H ≤ M.val.label m) ∧
    (∀ H ∈ heights, ∀ K ∈ heights, H ≤ K → ∀ v w,
      cluster H v → cluster K w → leaves v = leaves w →
      {m ∈ leaves v | H ≤ M.val.label m} = {m ∈ leaves w | K ≤ M.val.label m}) ∧
    ∀ (P : Merger U) (v : ↥P.children),
      (∀ m : Min, m.val ∈ v.val → m ≠ M.val.representative P v →
        depth M m < (↑(P.val.1 - childBottom P v) : WithTop ℝ)) ∧
      (↑(P.val.1 - childBottom P v) : WithTop ℝ) ≤ depth M (M.val.representative P v) ∧
      ((↑(P.val.1 - childBottom P v) : WithTop ℝ) < depth M (M.val.representative P v) ↔
        (M.val.inherited P).val ∈ v.val) := by
  dsimp only
  have hexists := (exists_descendingMergerOrder_and_commute U).1
  refine ⟨hexists, existsUnique_mergerLabelling_of_choices, ?_⟩
  intro M
  obtain ⟨ps, hps⟩ := hexists
  obtain ⟨_, _, _, hinherited, hchild, _⟩ :=
    mergerLabelling_descending_invariant M ps hps
  obtain ⟨hweak, hpersistent⟩ := mergerLabelling_weak_height_persistence M ps hps
  refine ⟨fun P v => ⟨(hchild P v).1, (hchild P v).2.1⟩, ?_, hinherited,
    hweak, hpersistent, depth_in_mergerChild M⟩
  intro qs hqs
  obtain ⟨_, hprefix, hfull, _⟩ := mergerLabelling_descending_invariant M qs hqs
  exact ⟨hprefix, hfull, merger_child_count M qs hqs⟩

end EyringKramer.Provider.Multiwell.Hierarchy
