/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerLabelling
public import EyringKramer.Multiwell.Hierarchy.Geometry.DescendingComponents
import EyringKramer.Multiwell.Hierarchy.Geometry.MergerLabelling
import EyringKramer.Multiwell.Hierarchy.Geometry.MergerTree
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Sum

/-! # Counting minima by descending labels and merger tree edges -/

set_option autoImplicit false

public section

namespace EyringKramer.Multiwell.Hierarchy

variable {d : ℕ} {U : MorsePotential d}

open Classical in
/-- Each merger assigns one new minimum per child other than the inherited child. -/
theorem merger_child_count {d : ℕ} {U : MorsePotential d} (M : MergerLabelling U)
    (ps : List (Merger U)) (hps : IsDescendingMergerOrder ps) :
    1 + (ps.map (fun P => P.children.card - 1)).sum = (minima U).card := by
  let newChildren (P : Merger U) := P.children.attach.filter (fun v =>
    (M.val.inherited P).val ∉ v.val)
  let newPairs (P : Merger U) := (newChildren P).image
    (fun v => (M.val.representative P v, (P.val.1 : WithTop ℝ)))
  -- The certificate's complete traversal describes the graph of the label function.
  obtain ⟨_, qs, _, _, hcomplete, hstep, hlabel⟩ := M.property
  change ∀ m h, (m, h) ∈ qs.foldl (fun old P => old ∪ newPairs P)
    {(M.val.initial, ⊤)} ↔ M.val.label m = h at hlabel
  have hfold (ls : List (Merger U)) (old : Finset (Minimum U × WithTop ℝ)) :
      ls.foldl (fun acc P => acc ∪ newPairs P) old = old ∪ ls.toFinset.biUnion newPairs := by
    induction ls generalizing old with
    | nil =>
      simp only [List.foldl_nil, List.toFinset_nil, Finset.biUnion_empty, Finset.union_empty]
    | cons P ls ih =>
      rw [List.foldl_cons, ih, List.toFinset_cons, Finset.biUnion_insert, Finset.union_assoc]
  rw [hfold] at hlabel
  have step (P : Merger U) :
      (∃ v : Child P, (M.val.inherited P).val ∈ v.val) ∧
        ∀ v ∈ newChildren P, (M.val.representative P v).val ∈ v.val := by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (hcomplete P)
    obtain ⟨⟨v, hv, hmem⟩, _, hrep⟩ := hstep i
    refine ⟨⟨⟨v, hv⟩, hmem⟩, fun w hw => ?_⟩
    have hn := (Finset.mem_filter.mp hw).2
    exact (ite_eq_right hn ▸ hrep w).1
  have hcount (P : Merger U) : (newChildren P).card = P.children.card - 1 := by
    obtain ⟨v, hv⟩ := (step P).1
    have hfilter : newChildren P = P.children.attach.erase v := by
      ext w
      simp only [newChildren, Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_erase,
        and_true]
      refine ⟨fun hn (he : w = v) => hn (he.symm ▸ hv), fun hne hw => hne (Subtype.ext ?_)⟩
      exact (child_eq_connectedComponentIn w hw).trans (child_eq_connectedComponentIn v hv).symm
    rw [hfilter, Finset.card_erase_of_mem (Finset.mem_attach _ _), Finset.card_attach]
  let slots := ps.toFinset.sigma newChildren
  let others := (Finset.univ : Finset (Minimum U)).erase M.val.initial
  have hinitial : M.val.label M.val.initial = ⊤ :=
    (hlabel _ _).mp (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  have hnew {P : Merger U} {v : Child P} (hv : v ∈ newChildren P) :
      M.val.label (M.val.representative P v) = (P.val.1 : WithTop ℝ) :=
    (hlabel _ _).mp (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨P, List.mem_toFinset.mpr (hcomplete P), Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩))
  -- The supplied list indexes the same slots by completeness.
  have hbij : slots.card = others.card := by
    refine Finset.card_bij (fun pv _ => M.val.representative pv.1 pv.2) ?_ ?_ ?_
    · intro pv hpv
      have h := hnew (Finset.mem_sigma.mp hpv).2
      refine Finset.mem_erase.mpr ⟨fun he => ?_, Finset.mem_univ _⟩
      rw [he, hinitial] at h
      exact WithTop.coe_ne_top h.symm
    · rintro ⟨P, v⟩ hpv ⟨Q, w⟩ hqw he
      have hv := (Finset.mem_sigma.mp hpv).2
      have hw := (Finset.mem_sigma.mp hqw).2
      have hH := WithTop.coe_injective
        ((hnew hv).symm.trans ((congrArg M.val.label he).trans (hnew hw)))
      have hvm := (step P).2 v hv
      have hwm : (M.val.representative P v).val ∈ w.val := he ▸ (step Q).2 w hw
      have hwc := child_eq_connectedComponentIn w hwm
      rw [← hH] at hwc
      have hvw := (child_eq_connectedComponentIn v hvm).trans hwc.symm
      obtain rfl := merger_eq_of_common_child hH hvw
      exact congrArg (Sigma.mk P) (Subtype.ext hvw)
    · intro m hm
      rcases Finset.mem_union.mp ((hlabel m (M.val.label m)).mpr rfl) with h | h
      · exact ((Finset.mem_erase.mp hm).1 (congrArg Prod.fst (Finset.mem_singleton.mp h))).elim
      · obtain ⟨P, _, hv⟩ := Finset.mem_biUnion.mp h
        obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hv
        exact ⟨⟨P, v⟩, Finset.mem_sigma.mpr ⟨List.mem_toFinset.mpr (hps.2.2 P), hv⟩,
          congrArg Prod.fst he⟩
  rw [Finset.card_sigma, Finset.sum_congr rfl (fun P _ => hcount P),
    List.sum_toFinset _ hps.1] at hbij
  rw [hbij, Nat.add_comm]
  exact (Finset.card_erase_add_one (Finset.mem_univ M.val.initial)).trans
    (Fintype.card_coe (minima U))

open Classical in
/-- The new labels at each merger count its noninherited children, and the initial label
completes the count of all minima. -/
theorem merger_child_count_by_labels {d : ℕ} {U : MorsePotential d} (M : MergerLabelling U)
    (ps : List (Merger U)) (hps : IsDescendingMergerOrder ps) :
    (∀ P : Merger U, (((P.children.attach.filter
      (fun v => (M.val.inherited P).val ∉ v.val)).image (M.val.representative P)).card =
        P.children.card - 1)) ∧
      1 + (ps.map (fun P => P.children.card - 1)).sum = (minima U).card := by
  obtain ⟨_, _, _, hinherited, _, hbij, _, htop⟩ :=
    mergerLabelling_descending_invariant M ps hps
  let newChildren (P : Merger U) := P.children.attach.filter (fun v =>
    (M.val.inherited P).val ∉ v.val)
  have child_count (P : Merger U) : (newChildren P).card = P.children.card - 1 := by
    obtain ⟨C, hC, hmem⟩ := ((hinherited P (M.val.inherited P)).mpr rfl).2
    let v : Child P := ⟨C, hC⟩
    have hfilter : newChildren P = P.children.attach.erase v := by
      rw [← Finset.filter_ne']
      apply Finset.filter_congr
      intro w _
      refine not_congr ⟨fun hw => Subtype.ext ?_, fun he => he.symm ▸ hmem⟩
      exact (child_eq_connectedComponentIn w hw).trans
        (child_eq_connectedComponentIn v hmem).symm
    rw [hfilter, Finset.card_erase_of_mem (Finset.mem_attach _ _), Finset.card_attach]
  refine ⟨fun P => ?_, ?_⟩
  · change ((newChildren P).image (M.val.representative P)).card = P.children.card - 1
    rw [← child_count P]
    apply Finset.card_image_of_injOn
    intro v hv w hw he
    exact sigma_mk_injective (β := fun Q : Merger U => Child Q) (i := P)
      (hbij.injOn (x₁ := ⟨P, v⟩) (x₂ := ⟨P, w⟩)
        (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2 he)
  let slots := ps.toFinset.sigma newChildren
  let others := (Finset.univ : Finset (Minimum U)).erase M.val.initial
  have mem_slots (pv : (P : Merger U) × Child P) :
      pv ∈ slots ↔ (M.val.inherited pv.1).val ∉ pv.2.val := by
    simp only [slots, Finset.mem_sigma, List.mem_toFinset, hps.2.2, newChildren, Finset.mem_filter,
      Finset.mem_attach, true_and]
  have mem_others (m : Minimum U) : m ∈ others ↔ M.val.label m ≠ ⊤ := by
    simpa only [others, Finset.mem_erase, Finset.mem_univ, and_true] using
      (not_congr (htop m)).symm
  have card_slots : slots.card = others.card := by
    refine Finset.card_bij (fun pv _ => M.val.representative pv.1 pv.2) ?_ ?_ ?_
    · intro pv hpv
      exact (mem_others _).mpr (hbij.mapsTo ((mem_slots pv).mp hpv))
    · intro pv hpv qw hqw he
      exact hbij.injOn ((mem_slots pv).mp hpv) ((mem_slots qw).mp hqw) he
    · intro m hm
      obtain ⟨pv, hpv, he⟩ := hbij.surjOn ((mem_others m).mp hm)
      exact ⟨pv, (mem_slots pv).mpr hpv, he⟩
  rw [Finset.card_sigma, Finset.sum_congr rfl (fun P _ => child_count P),
    List.sum_toFinset _ hps.1] at card_slots
  rw [card_slots, Nat.add_comm]
  exact (Finset.card_erase_add_one (Finset.mem_univ M.val.initial)).trans
    (Fintype.card_coe (minima U))

-- A leaf in a different child communicates with the given leaf exactly at the merger height.
private theorem exists_other_merger_leaf (P : Merger U) {m : Minimum U}
    (hm : m ∈ mergerLeaves P) :
    ∃ n ∈ mergerLeaves P, ∃ hmn : m ≠ n, communicationHeight m n hmn = P.val.1 := by
  obtain ⟨A, hA, hmA⟩ := hm
  let v : Child P := ⟨A, hA⟩
  have hcard := (mergerEdge_endpoints_and_walks P).2.1
  obtain ⟨B, hB, hBA⟩ := Finset.exists_mem_ne hcard A
  let w : Child P := ⟨B, hB⟩
  obtain ⟨n, hnB⟩ : ∃ n : Minimum U, n.val ∈ B := by
    rcases childLeaves_singleton_or_lowerMerger P w with ⟨n, hn⟩ | ⟨_, _, _, _, n, hn, _⟩
    · exact ⟨n, show n ∈ clusterLeaves U w.val from hn.symm ▸ Set.mem_singleton n⟩
    · exact ⟨n, hn⟩
  have hchain := (mem_merger_children_iff_reachable P v B).mp hB
  exact ⟨n, ⟨B, hB, hnB⟩,
    communicationHeight_eq_of_separatingChain P.val.1 A B hBA.symm hchain m n hmA hnB⟩

/-- Every child slot is one edge of the rooted merger tree. -/
theorem merger_child_count_by_tree_edges {d : ℕ} {U : MorsePotential d}
    (ps : List (Merger U)) (hps : IsDescendingMergerOrder ps) :
    let slots : Set ((P : Merger U) × Child P) := {pv | pv.1 ∈ ps};
    slots.ncard = (ps.map (fun P => P.children.card)).sum ∧
      slots.ncard = (minima U).card + ps.length - 1 := by
  classical
  let edges := ps.toFinset.sigma fun P => P.children.attach
  have hslots : {pv : (P : Merger U) × Child P | pv.1 ∈ ps} = (edges : Set _) := by
    ext pv
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, edges, Finset.mem_sigma,
      List.mem_toFinset, Finset.mem_attach, and_true]
  dsimp only
  rw [hslots, Set.ncard_coe_finset]
  refine ⟨?_, ?_⟩
  · dsimp only [edges]
    rw [Finset.card_sigma]
    simp only [Finset.card_attach, List.sum_toFinset _ hps.1]
  obtain ⟨hchild, hparent, htop, hsingle⟩ := mergerTree_nesting U
  obtain ⟨m₀, _⟩ := exists_global_minimum U
  have hpos : 0 < (minima U).card := Finset.card_pos.mpr ⟨m₀.val, m₀.property⟩
  by_cases hn : 2 ≤ (minima U).card
  swap
  · have hone : (minima U).card = 1 := by omega
    have hnil : ps = [] := by
      cases ps with
      | nil => rfl
      | cons P _ => exact ((hsingle hone).false P).elim
    simp only [edges, hnil, List.toFinset_nil, Finset.card_sigma, Finset.sum_empty,
      List.length_nil, hone, Nat.add_zero, Nat.sub_self]
  obtain ⟨root, hroot, hroot_unique⟩ := htop hn
  -- Two minima in one child communicate strictly below its parent height.
  have below {P : Merger U} {v : Child P} {m n : Minimum U} (hmn : m ≠ n)
      (hm : m ∈ clusterLeaves U v.val) (hn : n ∈ clusterLeaves U v.val) :
      communicationHeight m n hmn < P.val.1 := by
    have hv := child_eq_connectedComponentIn v hm
    have hm' := connectedComponentIn_subset _ _ (hv ▸ hm)
    exact ((communication_height_strict_threshold m n hmn).2.2.2.2 _).mp ⟨hm', hv ▸ hn⟩
  have child_proper (P : Merger U) (v : Child P) :
      clusterLeaves U v.val ≠ Set.univ := by
    intro hv
    have hm : m₀ ∈ clusterLeaves U v.val := hv.symm ▸ Set.mem_univ _
    obtain ⟨n, _, hmn, hheight⟩ := exists_other_merger_leaf P ⟨v.val, v.property, hm⟩
    exact (below hmn hm (hv.symm ▸ Set.mem_univ n)).ne hheight
  have merger_ne_singleton (Q : Merger U) (m : Minimum U) :
      mergerLeaves Q ≠ {m} := by
    intro hQ
    obtain ⟨n, hn, hmn, _⟩ := exists_other_merger_leaf Q (hQ.symm ▸ Set.mem_singleton m)
    exact hmn (Set.mem_singleton_iff.mp (hQ ▸ hn)).symm
  -- A singleton child is attached to the lowest merger containing its minimum.
  have leaf_height {pv : (P : Merger U) × Child P} {m : Minimum U}
      (hv : clusterLeaves U pv.2.val = {m}) {Q : Merger U} (hmQ : m ∈ mergerLeaves Q) :
      pv.1.val.1 ≤ Q.val.1 := by
    obtain ⟨n, _, hmn, hheight⟩ := exists_other_merger_leaf Q hmQ
    apply le_of_not_gt
    intro hlt
    have hm : m ∈ clusterLeaves U pv.2.val := hv.symm ▸ Set.mem_singleton _
    have hnv := (((communication_height_strict_threshold m n hmn).2.2.2.2 _).mpr
      (hheight.symm ▸ hlt)).2
    have hn' : n ∈ clusterLeaves U pv.2.val :=
      (child_eq_connectedComponentIn pv.2 hm).symm ▸ hnv
    exact hmn (Set.mem_singleton_iff.mp (hv ▸ hn')).symm
  have leaf_slot (m : Minimum U) :
      ∃! pv : (P : Merger U) × Child P, clusterLeaves U pv.2.val = {m} := by
    let contains := {P : Merger U | P ∈ ps ∧ m ∈ mergerLeaves P}
    have hfinite : contains.Finite :=
      (ps.toFinset.finite_toSet).subset fun P hP => List.mem_toFinset.mpr hP.1
    obtain ⟨P, hP, hmin⟩ := Set.exists_min_image contains (fun P => P.val.1) hfinite
      ⟨root, hps.2.2 root, hroot.symm ▸ Set.mem_univ m⟩
    obtain ⟨A, hA, hmA⟩ := hP.2
    let v : Child P := ⟨A, hA⟩
    have hv : clusterLeaves U v.val = {m} := by
      rcases hchild P v with ⟨a, ha⟩ | ⟨Q, ⟨hlt, hQ⟩, _⟩
      · have ham : m = a := Set.mem_singleton_iff.mp (ha ▸ hmA : m ∈ ({a} : Set _))
        exact ha.trans (congrArg (fun x : Minimum U => ({x} : Set _)) ham.symm)
      · exact (hlt.not_ge (hmin Q ⟨hps.2.2 Q, hQ.symm ▸ hmA⟩)).elim
    refine ⟨⟨P, v⟩, hv, ?_⟩
    rintro ⟨Q, w⟩ hw
    have hmw : m ∈ clusterLeaves U w.val := hw.symm ▸ Set.mem_singleton _
    have hH : Q.val.1 = P.val.1 := le_antisymm (leaf_height hw ⟨A, hA, hmA⟩)
      (hmin Q ⟨hps.2.2 Q, w.val, w.property, hmw⟩)
    have hwc := child_eq_connectedComponentIn w hmw
    rw [hH] at hwc
    have hwv := hwc.trans (child_eq_connectedComponentIn v hmA).symm
    obtain rfl := merger_eq_of_common_child hH hwv
    exact congrArg (Sigma.mk Q) (Subtype.ext hwv)
  let endsAt (pv : (P : Merger U) × Child P) : Minimum U ⊕ Merger U → Prop
    | .inl m => clusterLeaves U pv.2.val = {m}
    | .inr Q => Q.val.1 < pv.1.val.1 ∧ mergerLeaves Q = clusterLeaves U pv.2.val
  have endpoint (pv : (P : Merger U) × Child P) : ∃! x, endsAt pv x := by
    rcases hchild pv.1 pv.2 with ⟨m, hm⟩ | ⟨Q, hQ, huniq⟩
    · refine ⟨.inl m, hm, ?_⟩
      rintro (n | R) h
      · exact congrArg Sum.inl (Set.singleton_injective (h.symm.trans hm))
      · exact (merger_ne_singleton R m (h.2.trans hm)).elim
    · refine ⟨.inr Q, hQ, ?_⟩
      rintro (m | R) h
      · exact (merger_ne_singleton Q m (hQ.2.trans h)).elim
      · exact congrArg Sum.inr (huniq R h)
  let vertices := (Finset.univ : Finset (Minimum U)).disjSum ps.toFinset
  let nonroot := vertices.erase (Sum.inr root)
  have incoming (x : Minimum U ⊕ Merger U) (hx : x ∈ nonroot) :
      ∃! pv, endsAt pv x := by
    cases x with
    | inl m => exact leaf_slot m
    | inr Q =>
      refine (hparent Q).resolve_left fun h => ?_
      exact (Finset.mem_erase.mp hx).1 (congrArg Sum.inr (hroot_unique Q h))
  -- Send each edge to its lower endpoint, which has exactly one incoming edge.
  let lower (pv : (P : Merger U) × Child P) := (endpoint pv).exists.choose
  have hlower (pv : (P : Merger U) × Child P) : endsAt pv (lower pv) :=
    (endpoint pv).exists.choose_spec
  have lower_mem (pv : (P : Merger U) × Child P) : lower pv ∈ nonroot := by
    have h := hlower pv
    cases he : lower pv with
    | inl m =>
      exact Finset.mem_erase.mpr
        ⟨Sum.inl_ne_inr, Finset.inl_mem_disjSum.mpr (Finset.mem_univ m)⟩
    | inr Q =>
      rw [he] at h
      refine Finset.mem_erase.mpr ⟨fun hQr => ?_, Finset.inr_mem_disjSum.mpr
        (List.mem_toFinset.mpr (hps.2.2 Q))⟩
      obtain rfl := Sum.inr.inj hQr
      exact child_proper pv.1 pv.2 (h.2.symm.trans hroot)
  have hbij : edges.card = nonroot.card := by
    refine Finset.card_nbij lower (fun pv _ => lower_mem pv) ?_ ?_
    · intro pv _ qw _ he
      exact (incoming (lower pv) (lower_mem pv)).unique (hlower pv) (he ▸ hlower qw)
    · intro x hx
      obtain ⟨pv, hpv, _⟩ := incoming x hx
      exact ⟨pv, Finset.mem_sigma.mpr
        ⟨List.mem_toFinset.mpr (hps.2.2 pv.1), Finset.mem_attach _ _⟩,
        (endpoint pv).unique (hlower pv) hpv⟩
  have hr : Sum.inr root ∈ vertices :=
    Finset.inr_mem_disjSum.mpr (List.mem_toFinset.mpr (hps.2.2 root))
  rw [hbij]
  dsimp only [nonroot]
  rw [Finset.card_erase_of_mem hr]
  dsimp only [vertices]
  rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_coe, List.toFinset_card_of_nodup hps.1]

end EyringKramer.Multiwell.Hierarchy

end
