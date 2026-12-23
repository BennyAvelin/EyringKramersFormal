/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerChildren
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerEdges
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.Minima
import EyringKramer.Multiwell.Hierarchy.Geometry.MergerTree
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels

/-! # The finite merger tree on the original minima -/

public section

open Set
open EyringKramer.Multiwell EyringKramer.Multiwell.Hierarchy

namespace EyringKramer.Provider.Multiwell.Hierarchy

/-- Distinct components of a strict sublevel have intersecting closures exactly when joined
by a separating saddle at that height. A separating edge belongs to a unique merger at its
height whose children are the components reachable from its endpoint by edges at that height.
At the next separating level, with the top level included, there is a unique component whose
contained components at the merger height are exactly the merger's children.

Each child's leaf set is a singleton or equals the leaf set of a unique lower merger.
A merger missing some minima has the same leaf set as a unique child of a higher merger.
The tree is finite and the minima are nonempty. There is a unique merger covering all minima
when there are at least two minima, and there are no mergers when there is a single minimum. -/
theorem mergerTree {d : ℕ} (U : MorsePotential d) :
  let cluster := fun (H : WithTop ℝ) (v : Set (EuclideanSpace ℝ (Fin d))) =>
    ∃ x, (U.U x : WithTop ℝ) < H ∧
      v = connectedComponentIn {y | (U.U y : WithTop ℝ) < H} x
  let leaves := fun (v : Set (EuclideanSpace ℝ (Fin d))) =>
    {m : ↥(minima U) | m.val ∈ v}
  let below := fun (P : Merger U) => {m : ↥(minima U) | ∃ v ∈ P.children, m.val ∈ v}
  let heights := {H : WithTop ℝ | H = ⊤ ∨ ∃ z, IsSeparatingSaddle U z ∧ H = ↑(U.U z)}
  Finite (Merger U) ∧ (minima U).Nonempty ∧
  (∀ (H : ℝ) v w, cluster H v → cluster H w → v ≠ w →
    ((closure v ∩ closure w).Nonempty ↔ ∃ z, U.U z = H ∧
      (SeparatingEdge U z v w ∨ SeparatingEdge U z w v))) ∧
  (∀ z : {z : EuclideanSpace ℝ (Fin d) // IsSeparatingSaddle U z},
    ∀ v w, SeparatingEdge U z.val v w →
      ∃! P : Merger U, z ∈ P.edges ∧ P.val.1 = U.U z.val ∧
        ∀ x, x ∈ P.children ↔ Relation.ReflTransGen (fun a b =>
          ∃ y, U.U y = U.U z.val ∧ (SeparatingEdge U y a b ∨ SeparatingEdge U y b a)) v x) ∧
  (∀ (P : Merger U) (v : ↥P.children), cluster P.val.1 v.val) ∧
  (∀ (P : Merger U) H, H ∈ heights → (P.val.1 : WithTop ℝ) < H →
    (∀ t ∈ heights, (P.val.1 : WithTop ℝ) < t → H ≤ t) →
    ∃! W, cluster H W ∧ ∀ v, v ∈ P.children ↔ cluster P.val.1 v ∧ v ⊆ W) ∧
  (∀ (P : Merger U) (v : ↥P.children),
    (∃ m, leaves v.val = {m}) ∨
      ∃! Q : Merger U, Q.val.1 < P.val.1 ∧ below Q = leaves v.val) ∧
  (∀ Q : Merger U, below Q = univ ∨
    ∃! pv : (P : Merger U) × ↥P.children,
      Q.val.1 < pv.1.val.1 ∧ below Q = leaves pv.2.val) ∧
  (2 ≤ (minima U).card → ∃! P : Merger U, below P = univ) ∧
  ((minima U).card = 1 → IsEmpty (Merger U)) := by
  dsimp only
  obtain ⟨_, _, _, hlower, hparent, hroot, hsingle, hupper, hadj⟩ :=
    strictSublevel_mergers U
  obtain ⟨m, _⟩ := exists_global_minimum U
  obtain ⟨hlevels, _, hfinite, _⟩ := finite_separatingLevels_edges_mergers U
  refine ⟨hfinite, ⟨m.val, m.property⟩, hadj, ?_, ?_, ?_, hlower, hparent, hroot, hsingle⟩
  · intro z v w hz
    exact existsUnique_merger_of_edge z v w hz
  · intro P v
    obtain ⟨t, ⟨ht, hlt⟩, hmin⟩ := Set.exists_min_image _ id
      (hlevels.inter_of_left (Ioi (P.val.1 : WithTop ℝ))) ⟨⊤, Or.inl rfl, WithTop.coe_lt_top _⟩
    obtain ⟨_, ⟨_, hchildren⟩, _⟩ := hupper P t ⟨ht, hlt, fun s hs h => hmin s ⟨hs, h⟩⟩
    exact ((hchildren v.val).mp v.property).1
  · intro P H hH hlt hmin
    exact hupper P H ⟨hH, hlt, hmin⟩

end EyringKramer.Provider.Multiwell.Hierarchy
