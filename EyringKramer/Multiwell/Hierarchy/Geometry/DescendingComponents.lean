/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EyringKramer.Multiwell.Hierarchy.Geometry.MergerComponents
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels
import Mathlib.Data.List.Sort

/-! # Descending order and the child slots that receive a new minimum -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace EyringKramer.Multiwell.Hierarchy

variable {d : ℕ} {U : MorsePotential d}

/-- A complete enumeration of the mergers in nonincreasing height. -/
def IsDescendingMergerOrder (ps : List (Merger U)) : Prop :=
  ps.Nodup ∧ ps.Pairwise (fun P Q => Q.val.1 ≤ P.val.1) ∧ ∀ P, P ∈ ps

open Classical in
/-- Children that contain no minimum assigned before this merger. -/
def unassignedChildren (P : Merger U) (old : Finset (Minimum U)) : Finset (Child P) :=
  P.children.attach.filter (fun v => ∀ m ∈ old, m.val ∉ v.val)

open Classical in
/-- At a merger insert the chosen minimum of each child that needs a new label. -/
def assignMinimumStep (pick : (P : Merger U) → Child P → Minimum U)
    (old : Finset (Minimum U)) (P : Merger U) : Finset (Minimum U) :=
  old ∪ (unassignedChildren P old).image (pick P)

open Classical in
/-- The same insertion records the height of the merger with each new minimum. -/
def assignLabelStep (pick : (P : Merger U) → Child P → Minimum U)
    (old : Finset (Minimum U × WithTop ℝ)) (P : Merger U) :
    Finset (Minimum U × WithTop ℝ) :=
  old ∪ ((unassignedChildren P (old.image Prod.fst)).image
    (fun v => (pick P v, (P.val.1 : WithTop ℝ))))

/-- A multileaf cluster at the next separating level either keeps its leaves in one
lower component or splits into the children of a unique merger at the current height. -/
theorem successiveCluster_persists_or_splits {d : ℕ} (U : MorsePotential d)
    (H : ℝ) (hH : (H : WithTop ℝ) ∈ separatingLevels U) (t : WithTop ℝ)
    (ht : IsNextSeparatingLevel U H t) (W : Set (Spectral.Point d))
    (hW : IsStrictClusterAt U t W)
    (hmulti : ∃ m ∈ clusterLeaves U W, ∃ n ∈ clusterLeaves U W, m ≠ n) :
    (∀ m ∈ clusterLeaves U W, ∀ n ∈ clusterLeaves U W, ∀ hmn : m ≠ n,
      U.U m.val < communicationHeight m n hmn ∧ U.U n.val < communicationHeight m n hmn ∧
        communicationHeight m n hmn ≤ H) ∧
    ((∃ V : Set (Spectral.Point d), IsStrictClusterAt U H V ∧ V ⊆ W ∧
        clusterLeaves U V = clusterLeaves U W ∧
        ∀ v, IsStrictClusterAt U H v → v ⊆ W → v = V) ∨
      ∃! P : Merger U, P.val.1 = H ∧
        ∀ v, v ∈ P.children ↔ IsStrictClusterAt U H v ∧ v ⊆ W) := by
  classical
  -- The stage specifies hH. The upper bound uses the minimality clause of ht.
  have _ := hH
  let S (s : WithTop ℝ) : Set (Spectral.Point d) := {x | (U.U x : WithTop ℝ) < s}
  obtain ⟨x, _, hWx⟩ := hW
  have hWbase {y : Spectral.Point d} (hy : y ∈ W) :
      W = connectedComponentIn (S t) y :=
    hWx.trans (connectedComponentIn_eq (hWx ▸ hy))
  have compare (m : Minimum U) (hm : m ∈ clusterLeaves U W)
      (n : Minimum U) (hn : n ∈ clusterLeaves U W) (hmn : m ≠ n) :
      U.U m.val < communicationHeight m n hmn ∧ U.U n.val < communicationHeight m n hmn ∧
        communicationHeight m n hmn ≤ H := by
    obtain ⟨_, _, hmHeight, hnHeight, hthreshold⟩ :=
      communication_height_strict_threshold m n hmn
    have hWm := hWbase hm
    have hlt : (communicationHeight m n hmn : WithTop ℝ) < t := by
      cases t with
      | top => exact WithTop.coe_lt_top _
      | coe s =>
        have hsub : S s = {y | U.U y < s} := Set.ext fun _ => WithTop.coe_lt_coe
        rw [hsub] at hWm
        exact WithTop.coe_lt_coe.mpr ((hthreshold s).mp
          ⟨connectedComponentIn_subset _ _ (hWm ▸ hm), hWm ▸ hn⟩)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hlevel⟩ :=
      communicationHeight_joins_at_closedLevel m n hmn
    exact ⟨hmHeight, hnHeight, le_of_not_gt fun h =>
      hlt.not_ge (ht.2.2 _ hlevel (WithTop.coe_lt_coe.mpr h))⟩
  refine ⟨compare, ?_⟩
  by_cases hsplit : ∃ m ∈ clusterLeaves U W, ∃ n ∈ clusterLeaves U W,
      ∃ hmn : m ≠ n, communicationHeight m n hmn = H
  · right
    obtain ⟨m, hm, n, _, hmn, hheight⟩ := hsplit
    obtain ⟨v, w, _, _, hmv, _, hvw, _, _, _, hchain, _⟩ :=
      communicationHeight_joins_at_closedLevel m n hmn
    rw [hheight] at hchain
    obtain h | ⟨c, ⟨z, hz, he⟩, _⟩ := hchain.cases_head
    · exact (hvw h).elim
    have hmerger : ∃ P : Merger U, P.val.1 = H ∧ v ∈ P.children := by
      rcases he with he | he
      · obtain ⟨P, ⟨_, hP, hchildren⟩, _⟩ :=
          existsUnique_merger_of_edge ⟨z, ⟨v, c, he⟩⟩ v c he
        exact ⟨P, hP.trans hz, (hchildren v).mpr .refl⟩
      · obtain ⟨P, ⟨_, hP, hchildren⟩, _⟩ :=
          existsUnique_merger_of_edge ⟨z, ⟨c, v, he⟩⟩ c v he
        exact ⟨P, hP.trans hz, (hchildren v).mpr (.single ⟨z, rfl, Or.inl he⟩)⟩
    obtain ⟨P, hP, hvP⟩ := hmerger
    obtain ⟨Z, ⟨hZ, hchildren⟩, _⟩ :=
      existsUnique_upperCluster_of_merger P t (hP.symm ▸ ht)
    have hZeq : Z = W := by
      obtain ⟨y, _, hZy⟩ := hZ
      have hmZ : m.val ∈ Z := ((hchildren v).mp hvP).2 hmv
      exact (hZy.trans (connectedComponentIn_eq (hZy ▸ hmZ))).trans (hWbase hm).symm
    rw [hZeq, hP] at hchildren
    refine ⟨P, ⟨hP, hchildren⟩, ?_⟩
    rintro Q ⟨hQ, hQchildren⟩
    apply Subtype.ext
    refine Prod.ext (hQ.trans hP.symm) (Set.ext fun v => ?_)
    simpa only [Merger.children, Set.Finite.mem_toFinset] using
      (hQchildren v).trans (hchildren v).symm
  · left
    obtain ⟨m, hm, n, hn, hmn⟩ := hmulti
    obtain ⟨hmHeight, _, hheight⟩ := compare m hm n hn hmn
    have hmH : U.U m.val < H := hmHeight.trans_le hheight
    let V := connectedComponentIn (S H) m.val
    have hmS : m.val ∈ S H := WithTop.coe_lt_coe.mpr hmH
    have hVW : V ⊆ W := by
      rw [hWbase hm]
      exact connectedComponentIn_mono _ fun _ hy => hy.trans ht.2.1
    have hS : S H = {y | U.U y < H} := Set.ext fun _ => WithTop.coe_lt_coe
    have hleaves : clusterLeaves U V = clusterLeaves U W := by
      refine Set.Subset.antisymm (fun _ hk => hVW hk) ?_
      intro k hk
      by_cases hmk : m = k
      · subst k
        exact mem_connectedComponentIn hmS
      have hlt : communicationHeight m k hmk < H :=
        lt_of_le_of_ne (compare m hm k hk hmk).2.2 (fun heq =>
          hsplit ⟨m, hm, k, hk, hmk, heq⟩)
      have hkV := ((communication_height_strict_threshold m k hmk).2.2.2.2 H).mpr hlt
      change k.val ∈ connectedComponentIn (S H) m.val
      rw [hS]
      exact hkV.2
    refine ⟨V, ⟨m.val, hmS, rfl⟩, hVW, hleaves, ?_⟩
    rintro v ⟨y, hy, hv⟩ hvW
    obtain ⟨k, hk, _⟩ :=
      ((strict_sublevel_components U H).1 y (WithTop.coe_lt_coe.mp hy)).2.2.2
    rw [← hS] at hk
    have hkv : k.val ∈ v := hv.symm ▸ hk
    have hkW : k ∈ clusterLeaves U W := hvW hkv
    have hkV : k ∈ clusterLeaves U V := hleaves.symm ▸ hkW
    exact (hv.trans (connectedComponentIn_eq hk)).trans (connectedComponentIn_eq hkV).symm

/-- A singleton cluster has a unique child at the lower level exactly when its minimum
lies strictly below that level. -/
theorem singletonCluster_persists_iff_minimum_below {d : ℕ} (U : MorsePotential d)
    (H : ℝ) (hH : (H : WithTop ℝ) ∈ separatingLevels U) (t : WithTop ℝ)
    (ht : IsNextSeparatingLevel U H t) (W : Set (Spectral.Point d))
    (hW : IsStrictClusterAt U t W) (m : Minimum U) (hm : clusterLeaves U W = {m}) :
    (U.U m.val < H → ∃ V : Set (Spectral.Point d),
      IsStrictClusterAt U H V ∧ V ⊆ W ∧ clusterLeaves U V = {m} ∧
        ∀ v, IsStrictClusterAt U H v → v ⊆ W → v = V) ∧
    (H ≤ U.U m.val → ∀ v, IsStrictClusterAt U H v → ¬ v ⊆ W) := by
  -- The descending stage specifies hH, but nesting uses only the strict gap in ht.
  have _ := hH
  let S : Set (Spectral.Point d) := {x | U.U x < H}
  have hS : {x : Spectral.Point d | (U.U x : WithTop ℝ) < H} = S :=
    Set.ext fun _ => WithTop.coe_lt_coe
  have hchild (v : Set (Spectral.Point d)) (hv : IsStrictClusterAt U H v) (hvW : v ⊆ W) :
      U.U m.val < H ∧ v = connectedComponentIn S m.val := by
    obtain ⟨x, hx, hvEq⟩ := hv
    rw [hS] at hvEq
    have hxS : x ∈ S := WithTop.coe_lt_coe.mp hx
    obtain ⟨n, hn, _⟩ := ((strict_sublevel_components U H).1 x hxS).2.2.2
    have hnW : n ∈ clusterLeaves U W := by
      apply hvW
      rw [hvEq]
      exact hn
    rw [hm, Set.mem_singleton_iff] at hnW
    subst n
    exact ⟨connectedComponentIn_subset S x hn, hvEq.trans (connectedComponentIn_eq hn)⟩
  constructor
  · intro hmH
    have hmS : m.val ∈ S := hmH
    have hmW : m.val ∈ W := by
      change m ∈ clusterLeaves U W
      rw [hm]
      exact Set.mem_singleton m
    have hVW : connectedComponentIn S m.val ⊆ W := by
      obtain ⟨x, _, rfl⟩ := hW
      rw [connectedComponentIn_eq hmW]
      exact connectedComponentIn_mono _ fun y hy =>
        (WithTop.coe_lt_coe.mpr (show U.U y < H from hy)).trans ht.2.1
    refine ⟨connectedComponentIn S m.val, ⟨m.val, WithTop.coe_lt_coe.mpr hmH, ?_⟩,
      hVW, ?_, fun v hv hvW => (hchild v hv hvW).2⟩
    · rw [hS]
    · apply Set.Subset.antisymm
      · intro n hn
        have hnW : n ∈ clusterLeaves U W := hVW hn
        rwa [hm] at hnW
      · intro n hn
        obtain rfl := Set.mem_singleton_iff.mp hn
        exact mem_connectedComponentIn hmS
  · intro hHm v hv hvW
    exact (not_lt_of_ge hHm) (hchild v hv hvW).1

/-- Each cluster has a unique containing cluster at the next level and a lowest leaf.
At the lowest separating height its leaf set is a singleton. -/
theorem successiveCluster_cover_and_lowest_singletons {d : ℕ} (U : MorsePotential d)
    (H : ℝ) (hH : (H : WithTop ℝ) ∈ separatingLevels U) (t : WithTop ℝ)
    (ht : IsNextSeparatingLevel U H t) (v : Set (Spectral.Point d))
    (hv : IsStrictClusterAt U H v) :
    (∃! W : Set (Spectral.Point d), IsStrictClusterAt U t W ∧ v ⊆ W) ∧
      (∃ m ∈ clusterLeaves U v,
        ∀ n ∈ clusterLeaves U v, U.U m.val ≤ U.U n.val) ∧
      ((∀ K : ℝ, (K : WithTop ℝ) ∈ separatingLevels U → H ≤ K) →
        ∃ m : Minimum U, clusterLeaves U v = {m}) := by
  -- The stage specifies hH, but nesting only needs the strict gap in ht.
  have _ := hH
  obtain ⟨x, hx, rfl⟩ := hv
  let S : Set (Spectral.Point d) := {y | U.U y < H}
  have hS : {y : Spectral.Point d | (U.U y : WithTop ℝ) < H} = S :=
    Set.ext fun _ => WithTop.coe_lt_coe
  have hxS : x ∈ S := WithTop.coe_lt_coe.mp hx
  obtain ⟨m, hm, hmin⟩ := ((strict_sublevel_components U H).1 x hxS).2.2.2
  rw [hS]
  refine ⟨?_, ⟨m, hm, fun n hn => hmin n.val hn⟩, ?_⟩
  · refine ⟨connectedComponentIn {y | (U.U y : WithTop ℝ) < t} x,
      ⟨⟨x, hx.trans ht.2.1, rfl⟩, ?_⟩, ?_⟩
    · exact connectedComponentIn_mono x fun y hy =>
        (WithTop.coe_lt_coe.mpr (show U.U y < H from hy)).trans ht.2.1
    · rintro W ⟨⟨y, _, rfl⟩, hVW⟩
      exact connectedComponentIn_eq (hVW (mem_connectedComponentIn hxS))
  · intro hlowest
    refine ⟨m, Set.eq_singleton_iff_unique_mem.mpr ⟨hm, ?_⟩⟩
    intro n hn
    by_contra hnm
    have hmn : m ≠ n := Ne.symm hnm
    have hnS : n.val ∈ connectedComponentIn S m.val := by
      rw [← connectedComponentIn_eq hm]
      exact hn
    obtain ⟨_, _, _, _, hthreshold⟩ := communication_height_strict_threshold m n hmn
    have hTH : communicationHeight m n hmn < H :=
      (hthreshold H).mp ⟨connectedComponentIn_subset S x hm, hnS⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hT⟩ :=
      communicationHeight_joins_at_closedLevel m n hmn
    exact hTH.not_ge (hlowest _ hT)

private theorem unassignedChildren_union_of_avoids (P : Merger U)
    (old added : Finset (Minimum U))
    (hadded : ∀ m ∈ added, m ∉ mergerLeaves P) :
    unassignedChildren P (old ∪ added) = unassignedChildren P old := by
  classical
  ext v
  simp only [unassignedChildren, Finset.mem_filter, Finset.mem_attach, true_and]
  rw [Finset.forall_mem_union]
  exact and_iff_left fun m hm hmv => hadded m hm ⟨v.val, v.property, hmv⟩

/-- All mergers can be listed in descending order, and equal-height updates commute. -/
theorem exists_descendingMergerOrder_and_commute {d : ℕ} (U : MorsePotential d) :
    (∃ ps, IsDescendingMergerOrder (U := U) ps) ∧
      ∀ P Q : Merger U, P ≠ Q → P.val.1 = Q.val.1 →
        Disjoint (mergerLeaves P) (mergerLeaves Q) ∧
        ∀ (pick : (R : Merger U) → Child R → Minimum U),
          (∀ R v, (pick R v).val ∈ v.val ∧ U.U (pick R v).val = childBottom R v) →
          Function.Commute (fun old => assignMinimumStep pick old P)
            (fun old => assignMinimumStep pick old Q) ∧
          Function.Commute (fun old => assignLabelStep pick old P)
            (fun old => assignLabelStep pick old Q) := by
  classical
  have hfinite := (finite_separatingLevels_edges_mergers U).2.2.1
  constructor
  · let := hfinite
    let := Fintype.ofFinite (Merger U)
    let xs := (Finset.univ : Finset (Merger U)).toList
    let cmp := fun P Q : Merger U => decide (Q.val.1 ≤ P.val.1)
    refine ⟨xs.mergeSort cmp, ?_, ?_, ?_⟩
    · exact List.nodup_mergeSort.mpr Finset.univ.nodup_toList
    · have hsorted := List.pairwise_mergeSort (le := cmp)
        (fun a b c hab hbc => by
          simpa only [cmp, decide_eq_true_eq] using
            (le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
        (fun a b => by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
        xs
      simpa only [cmp, decide_eq_true_eq] using hsorted
    · intro P
      exact (List.mergeSort_perm xs cmp).mem_iff.mpr
        (Finset.mem_toList.mpr (Finset.mem_univ P))
  · intro P Q hne hheight
    have hdis : Disjoint (mergerLeaves P) (mergerLeaves Q) :=
      Set.disjoint_left.mpr fun _ hmP hmQ =>
        hne (merger_eq_of_height_eq_of_common_leaf hheight hmP hmQ)
    refine ⟨hdis, ?_⟩
    intro pick hpick
    have avoid (R S : Merger U) (hRS : Disjoint (mergerLeaves R) (mergerLeaves S))
        (v : Child S) : pick S v ∉ mergerLeaves R :=
      fun hm => Set.disjoint_left.mp hRS hm ⟨v.val, v.property, (hpick S v).1⟩
    have unchanged (R S : Merger U)
        (hRS : Disjoint (mergerLeaves R) (mergerLeaves S))
        (old : Finset (Minimum U)) (vs : Finset (Child S)) :
        unassignedChildren R (old ∪ vs.image (pick S)) = unassignedChildren R old := by
      apply unassignedChildren_union_of_avoids
      intro m hm
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hm
      exact avoid R S hRS v
    constructor
    · intro old
      simp only [assignMinimumStep, unchanged P Q hdis, unchanged Q P hdis.symm]
      exact Finset.union_right_comm _ _ _
    · intro old
      have projected (R : Merger U) (vs : Finset (Child R)) :
          (vs.image (fun v => (pick R v, (R.val.1 : WithTop ℝ)))).image Prod.fst =
            vs.image (pick R) := by
        rw [Finset.image_image]
        rfl
      simp only [assignLabelStep, Finset.image_union, projected,
        unchanged P Q hdis, unchanged Q P hdis.symm]
      exact Finset.union_right_comm _ _ _

end EyringKramer.Multiwell.Hierarchy

end
