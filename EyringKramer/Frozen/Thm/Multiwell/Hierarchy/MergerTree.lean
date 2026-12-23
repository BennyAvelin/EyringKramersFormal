/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerChildren
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerEdges
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.Minima

import EyringKramer.Provider.Multiwell.Hierarchy.MergerTree
/-! # `EyringKramer.Multiwell.Hierarchy.mergerTree` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- Closure adjacency and the containment tree between successive separating levels. -/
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
  ((minima U).card = 1 → IsEmpty (Merger U)) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.Hierarchy.mergerTree U
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN


end EyringKramer.Multiwell.Hierarchy

end
-- FROZEN_ANCHOR_SUFFIX_END
