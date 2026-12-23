/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.Depth
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ChildBottom

import EyringKramer.Provider.Multiwell.Hierarchy.MergerLabellingDescending
/-! # `EyringKramer.Multiwell.Hierarchy.mergerLabellingDescending` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- Descending traversal realizes every legal tie choice and gives exactly the labels. -/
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
        (M.val.inherited P).val ∈ v.val) :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.Hierarchy.mergerLabellingDescending U
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN


end EyringKramer.Multiwell.Hierarchy

end
-- FROZEN_ANCHOR_SUFFIX_END
