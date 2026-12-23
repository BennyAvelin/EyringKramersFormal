/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EyringKramer.Multiwell.Hierarchy.Geometry.DescendingTransition
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerLabelling
import EyringKramer.Multiwell.Hierarchy.Geometry.ChildBottom
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MergerTree

/-! # Prefix invariants and exhaustion for the descending labelling fold -/

set_option autoImplicit false

public noncomputable section

namespace EyringKramer.Multiwell.Hierarchy

private theorem get_not_mem_take {α : Type*} (xs : List α) (hn : xs.Nodup)
    (i : Fin xs.length) : xs.get i ∉ xs.take i.val := by
  intro hi
  exact List.disjoint_take_drop hn le_rfl hi
    (List.mem_drop_iff_getElem.mpr ⟨0, by simp, by simp [List.get_eq_getElem]⟩)

private theorem labelling_unassigned_iff {d : ℕ} {U : MorsePotential d}
    (P : Merger U) (old : Finset (Minimum U × WithTop ℝ))
    (p : Minimum U × WithTop ℝ) (hp : p ∈ old)
    (hunique : ∀ q ∈ old, q.1 ∈ mergerLeaves P → q = p) (v : Child P) :
    v ∈ unassignedChildren P (old.image Prod.fst) ↔ p.1.val ∉ v.val := by
  classical
  constructor
  · intro hv
    exact (Finset.mem_filter.mp hv).2 p.1 (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
  · intro hv
    refine Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩
    intro m hm hmv
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hm
    exact hv (hunique q hq ⟨v.val, v.property, hmv⟩ ▸ hmv)

open Classical in
/-- Each prefix records precisely the assigned minima and preserves the representative
on every as yet unprocessed merger at the current height. -/
theorem assignedLabelPairs_prefix_invariant {d : ℕ} {U : MorsePotential d}
    (initial : Minimum U) (hmin : ∀ m : Minimum U, U.U initial.val ≤ U.U m.val)
    (pick : (P : Merger U) → Child P → Minimum U)
    (hpick : ∀ P v, (pick P v).val ∈ v.val ∧ U.U (pick P v).val = childBottom P v)
    (ps : List (Merger U)) (hps : IsDescendingMergerOrder ps) :
    let pairs := assignedLabelPairs initial pick;
    pairs [] = {(initial, ⊤)} ∧
      (∀ k : ℕ, (pairs (ps.take k)).image Prod.fst = assignedMinima initial pick (ps.take k)) ∧
      (∀ i : Fin ps.length,
        let P := ps.get i;
        let H := P.val.1;
        let old := pairs (ps.take i.val);
        let pre := pairs (ps.filter (fun Q => H < Q.val.1));
        let new := pairs (ps.take (i.val + 1));
        (∀ Q : Merger U, Q.val.1 = H → Q ∉ ps.take i.val →
          ∀ p : Minimum U × WithTop ℝ, p.1 ∈ mergerLeaves Q → (p ∈ old ↔ p ∈ pre)) ∧
        (∃ p ∈ old, p.1 ∈ mergerLeaves P ∧ (H : WithTop ℝ) < p.2 ∧
          (∀ q ∈ old, q.1 ∈ mergerLeaves P → q = p) ∧
          ∃ v : Child P, p.1.val ∈ v.val ∧
            (∀ w : Child P, w ∈ unassignedChildren P (old.image Prod.fst) ↔ w ≠ v) ∧
            (∀ w : Child P, w ≠ v → pick P w ∉ old.image Prod.fst)) ∧
        old ⊆ new ∧ new = assignLabelStep pick old P) ∧
      ∀ H : ℝ, (H : WithTop ℝ) ∈ separatingLevels U → ∀ t, IsNextSeparatingLevel U H t →
        (∀ W, IsStrictClusterAt U t W →
          ∃ p, IsAssignedRepresentative (pairs (ps.filter (fun Q => H < Q.val.1))) W p ∧
            (H : WithTop ℝ) < p.2) ∧
        ∀ v, IsStrictClusterAt U H v →
          ∃ p, IsAssignedRepresentative (pairs (ps.filter (fun Q => H ≤ Q.val.1))) v p ∧
            (H : WithTop ℝ) ≤ p.2 := by
  classical
  let pairs := assignedLabelPairs initial pick
  -- Cut a descending traversal just before its first merger at or below H.
  have foldBatch (H : ℝ) (xs : List (Merger U))
      (hs : xs.Pairwise (fun P Q => Q.val.1 ≤ P.val.1)) :
      pairs (xs.filter (fun Q => H ≤ Q.val.1)) =
        (xs.filter (fun Q => Q.val.1 = H)).foldl (assignLabelStep pick)
          (pairs (xs.filter (fun Q => H < Q.val.1))) := by
    let above := fun Q : Merger U => decide (H < Q.val.1)
    have hhigh (Q : Merger U) (hQ : Q ∈ xs.takeWhile above) : H < Q.val.1 :=
      of_decide_eq_true (List.all_eq_true.mp List.all_takeWhile Q hQ)
    have hlow (Q : Merger U) (hQ : Q ∈ xs.dropWhile above) : Q.val.1 ≤ H := by
      have hhead := List.head_dropWhile_not above (List.ne_nil_of_mem hQ)
      have hrest := hs.sublist (List.dropWhile_sublist above)
      exact (hrest.rel_head_of_rel_head_head hQ le_rfl).trans
        (le_of_not_gt (of_decide_eq_false hhead))
    have hbatch : (xs.dropWhile above).filter (fun Q => H ≤ Q.val.1) =
        (xs.dropWhile above).filter (fun Q => Q.val.1 = H) :=
      List.filter_congr fun Q hQ =>
        decide_eq_decide.mpr ⟨le_antisymm (hlow Q hQ), fun heq => heq.ge⟩
    rw [← List.takeWhile_append_dropWhile (p := above) (l := xs)]
    simp only [List.filter_append, hbatch,
      List.filter_eq_self.mpr (fun Q hQ => decide_eq_true (hhigh Q hQ).le),
      List.filter_eq_self.mpr (fun Q hQ => decide_eq_true (hhigh Q hQ)),
      List.filter_eq_nil_iff.mpr (fun Q hQ heq => (hhigh Q hQ).ne' (of_decide_eq_true heq)),
      List.filter_eq_nil_iff.mpr (fun Q hQ hlt => (hlow Q hQ).not_gt (of_decide_eq_true hlt)),
      List.nil_append, List.append_nil, pairs, assignedLabelPairs, List.foldl_append]
  let levels := (finite_separatingLevels_edges_mergers U).1
  let beforeBatch (H : ℝ) (t : WithTop ℝ) : Prop :=
    ∀ W, IsStrictClusterAt U t W →
      ∃ p, IsAssignedRepresentative (pairs (ps.filter (fun Q => H < Q.val.1))) W p ∧
        (H : WithTop ℝ) < p.2
  let afterBatch (H : ℝ) : Prop :=
    ∀ v, IsStrictClusterAt U H v →
      ∃ p, IsAssignedRepresentative (pairs (ps.filter (fun Q => H ≤ Q.val.1))) v p ∧
        (H : WithTop ℝ) ≤ p.2
  have batchInvariant (H : ℝ) (hH : (H : WithTop ℝ) ∈ separatingLevels U) :
      ∀ t, IsNextSeparatingLevel U H t → beforeBatch H t ∧ afterBatch H := by
    let heights : Set ℝᵒᵈ := {H | ((OrderDual.ofDual H : ℝ) : WithTop ℝ) ∈ separatingLevels U}
    have hfinite : heights.Finite := levels.preimage
      (WithTop.coe_injective.comp OrderDual.ofDual.injective).injOn
    refine hfinite.isWF.induction (x := OrderDual.toDual H) (P := fun h =>
      ∀ t, IsNextSeparatingLevel U (OrderDual.ofDual h) t →
        beforeBatch (OrderDual.ofDual h) t ∧ afterBatch (OrderDual.ofDual h)) hH ?_
    intro h hh ih t ht
    let H := OrderDual.ofDual h
    change IsNextSeparatingLevel U H t at ht
    have before : beforeBatch H t := by
      cases t using WithTop.recTopCoe with
      | top =>
        have hempty : ps.filter (fun Q => H < Q.val.1) = [] :=
          List.filter_eq_nil_iff.mpr fun Q _ hQ =>
            WithTop.coe_ne_top (top_le_iff.mp
              (ht.2.2 _ (merger_height_mem_separatingLevels Q)
                (WithTop.coe_lt_coe.mpr (of_decide_eq_true hQ))))
        intro W hW
        obtain ⟨x, _, rfl⟩ := hW
        have hsub : {y : Spectral.Point d | (U.U y : WithTop ℝ) < ⊤} = Set.univ :=
          Set.eq_univ_of_forall fun _ => WithTop.coe_lt_top _
        rw [hempty, hsub, connectedComponentIn_univ,
          PreconnectedSpace.connectedComponent_eq_univ]
        exact ⟨(initial, ⊤), (assignedRepresentative_at_top initial hmin).2.1,
          WithTop.coe_lt_top _⟩
      | coe T =>
        -- The pairs just before H are the pairs just after the next separating height.
        have hHT := WithTop.coe_lt_coe.mp ht.2.1
        have heq : ps.filter (fun Q => H < Q.val.1) = ps.filter (fun Q => T ≤ Q.val.1) := by
          apply List.filter_congr
          intro Q _
          exact decide_eq_decide.mpr ⟨fun hQ =>
            WithTop.coe_le_coe.mp
              (ht.2.2 _ (merger_height_mem_separatingLevels Q) (WithTop.coe_lt_coe.mpr hQ)),
            hHT.trans_le⟩
        obtain ⟨s, hs⟩ := exists_nextSeparatingLevel U T
        intro W hW
        obtain ⟨p, hp, hpHeight⟩ := (ih (OrderDual.toDual T) ht.1 hHT s hs).2 W hW
        exact ⟨p, heq ▸ hp, ht.2.1.trans_le hpHeight⟩
    refine ⟨before, ?_⟩
    let batch := ps.filter (fun Q => Q.val.1 = H)
    have hbatch : batch.Nodup ∧ ∀ P, P ∈ batch ↔ P.val.1 = H :=
      ⟨hps.1.filter _, fun P => by simp [batch, hps.2.2 P]⟩
    have hfold := foldBatch H ps hps.2.1
    change afterBatch H
    simpa only [afterBatch, hfold] using
      (assignedRepresentatives_step H hh t ht batch hbatch _ before pick hpick).2.2
  refine ⟨rfl, ?_, ?_, batchInvariant⟩
  · intro k
    unfold assignedLabelPairs assignedMinima
    simpa only [Finset.image_singleton] using
      (List.foldl_hom (fun s : Finset (Minimum U × WithTop ℝ) => s.image Prod.fst)
        (l := ps.take k) (init := {(initial, ⊤)}) (g₁ := assignLabelStep pick)
        (g₂ := assignMinimumStep pick) (fun old P => by
          simp only [assignLabelStep, assignMinimumStep, Finset.image_union, Finset.image_image]
          rfl)).symm
  · intro i
    dsimp only
    let P := ps.get i
    let H := P.val.1
    let old := pairs (ps.take i.val)
    let pre := pairs (ps.filter (fun Q => H < Q.val.1))
    have hdrop : ∀ Q ∈ ps.drop i.val, Q.val.1 ≤ H := by
      intro Q hQ
      obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.mp hQ
      by_cases hjz : j = 0
      · subst j
        simp only [Nat.add_zero, H, P, List.get_eq_getElem, le_refl]
      · exact hps.2.1.rel_get_of_lt (b := ⟨i.val + j, by omega⟩)
          (show i < ⟨i.val + j, by omega⟩ from Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hjz))
    have htake : ∀ Q ∈ ps.take i.val, H ≤ Q.val.1 := by
      intro Q hQ
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.mp hQ
      have hji : j < i.val := lt_of_lt_of_le hj (min_le_left _ _)
      exact hps.2.1.rel_get_of_lt (a := ⟨j, by omega⟩) (b := i) hji
    let batch := (ps.take i.val).filter (fun Q => Q.val.1 = H)
    have hpre : ps.filter (fun Q => H < Q.val.1) =
        (ps.take i.val).filter (fun Q => H < Q.val.1) := by
      conv_lhs => rw [← List.take_append_drop i.val ps, List.filter_append]
      rw [List.filter_eq_nil_iff.mpr (fun Q hQ hlt =>
        (not_lt_of_ge (hdrop Q hQ)) (of_decide_eq_true hlt)), List.append_nil]
    have hfold : old = batch.foldl (assignLabelStep pick) pre := by
      have hcut : (ps.take i.val).filter (fun Q => H ≤ Q.val.1) = ps.take i.val :=
        List.filter_eq_self.mpr fun Q hQ => decide_eq_true (htake Q hQ)
      simpa only [old, batch, pre, hpre, hcut] using
        foldBatch H (ps.take i.val) (hps.2.1.sublist (List.take_sublist _ _))
    have unchanged : ∀ Q : Merger U, Q.val.1 = H → Q ∉ ps.take i.val →
        ∀ p : Minimum U × WithTop ℝ, p.1 ∈ mergerLeaves Q → (p ∈ old ↔ p ∈ pre) := by
      intro Q hQ hQskip p hp
      rw [hfold]
      apply List.foldlRecOn (motive := fun s => p ∈ s ↔ p ∈ pre)
      · rfl
      · intro s hs R hR
        obtain ⟨hRtake, hRH⟩ := List.mem_filter.mp hR
        have hne : Q ≠ R := fun heq => hQskip (heq ▸ hRtake)
        have hd := ((exists_descendingMergerOrder_and_commute U).2 Q R hne
          (hQ.trans (of_decide_eq_true hRH).symm)).1
        refine ⟨fun hmem => hs.mp ?_, fun hmem => Finset.mem_union_left _ (hs.mpr hmem)⟩
        rcases Finset.mem_union.mp hmem with hmem | hmem
        · exact hmem
        · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hmem
          exact (Set.disjoint_left.mp hd hp ⟨w.val, w.property, (hpick R w).1⟩).elim
    have hnew : pairs (ps.take (i.val + 1)) = assignLabelStep pick old P := by
      simp only [pairs, old, P, assignedLabelPairs, List.take_succ_eq_append_getElem i.isLt,
        List.foldl_append, List.foldl_cons, List.foldl_nil, List.get_eq_getElem]
    have hsubset : old ⊆ pairs (ps.take (i.val + 1)) := by
      rw [hnew]
      exact Finset.subset_union_left
    refine ⟨unchanged, ?_, hsubset, hnew⟩
    have hPskip : P ∉ ps.take i.val := get_not_mem_take ps hps.1 i
    obtain ⟨t, ht⟩ := exists_nextSeparatingLevel U H
    obtain ⟨W, ⟨hW, hchildren⟩, _⟩ := existsUnique_upperCluster_of_merger P t ht
    obtain ⟨a, ha⟩ := Finset.card_pos.mp
      (lt_of_lt_of_le (by decide : 0 < 2) (mergerEdge_endpoints_and_walks P).2.1)
    have hleaves :=
      (mergerLeaves_eq_at_nextLevel P t ht W hW ⟨a, ha⟩ ((hchildren a).mp ha).2).2
    obtain ⟨p, hp, hpHeight⟩ :=
      (batchInvariant H (merger_height_mem_separatingLevels P) t ht).1 W hW
    have hpP : p.1 ∈ mergerLeaves P := hleaves ▸ hp.2.1
    have hpOld := (unchanged P rfl hPskip p hpP).mpr hp.1
    have unique (q : Minimum U × WithTop ℝ) (hq : q ∈ old) (hqP : q.1 ∈ mergerLeaves P) :
        q = p :=
      hp.2.2.2 q ((unchanged P rfl hPskip q hqP).mp hq)
        (show q.1 ∈ clusterLeaves U W from hleaves.symm ▸ hqP)
    have ⟨v, hv, hpv⟩ := hpP
    let iv : Child P := ⟨v, hv⟩
    have avoids (w : Child P) (hw : w ≠ iv) : p.1.val ∉ w.val := by
      intro hpw
      exact hw (Subtype.ext ((child_eq_connectedComponentIn w hpw).trans
        (child_eq_connectedComponentIn iv hpv).symm))
    have hunassigned (w : Child P) :
        w ∈ unassignedChildren P (old.image Prod.fst) ↔ w ≠ iv := by
      rw [labelling_unassigned_iff P old p hpOld unique w]
      exact ⟨fun h hEq => h (hEq.symm ▸ hpv), avoids w⟩
    refine ⟨p, hpOld, hpP, hpHeight, unique, iv, hpv, hunassigned, ?_⟩
    intro w hw hm
    exact (Finset.mem_filter.mp ((hunassigned w).mpr hw)).2 (pick P w) hm (hpick P w).1

open Classical in
/-- The completed fold labels every minimum once. The initial minimum has label `⊤`, and
each finite label comes from exactly one noninherited child at its merger height. -/
theorem assignedLabelPairs_functional_and_exhaustive {d : ℕ} {U : MorsePotential d}
    (initial : Minimum U) (hmin : ∀ m : Minimum U, U.U initial.val ≤ U.U m.val)
    (pick : (P : Merger U) → Child P → Minimum U)
    (hpick : ∀ P v, (pick P v).val ∈ v.val ∧ U.U (pick P v).val = childBottom P v)
    (ps : List (Merger U)) (hps : IsDescendingMergerOrder ps) :
    let pairs := assignedLabelPairs initial pick;
    let slots : Set ((P : Merger U) × Child P) := {pv | ∃ i : Fin ps.length,
      ps.get i = pv.1 ∧ pv.2 ∈ unassignedChildren pv.1 ((pairs (ps.take i.val)).image Prod.fst)};
    (∀ m : Minimum U, ∃! h : WithTop ℝ, (m, h) ∈ pairs ps) ∧
      (∀ m : Minimum U, (m, ⊤) ∈ pairs ps ↔ m = initial) ∧
      Set.BijOn (fun pv : (P : Merger U) × Child P => pick pv.1 pv.2) slots
        {m | ∃ H : ℝ, (m, (H : WithTop ℝ)) ∈ pairs ps} ∧
      ∀ pv ∈ slots, (pick pv.1 pv.2, (pv.1.val.1 : WithTop ℝ)) ∈ pairs ps := by
  classical
  intro pairs slots
  let atPrefix := fun k : ℕ => pairs (ps.take k)
  let slotPair := fun pv : (P : Merger U) × Child P =>
    (pick pv.1 pv.2, (pv.1.val.1 : WithTop ℝ))
  obtain ⟨hnil, _, hstep, _⟩ := assignedLabelPairs_prefix_invariant initial hmin pick hpick ps hps
  have monotonePrefix : Monotone atPrefix := by
    apply monotone_nat_of_le_succ
    intro k
    by_cases hk : k < ps.length
    · exact (hstep ⟨k, hk⟩).2.2.1
    · have hle := Nat.le_of_not_gt hk
      simp only [atPrefix, List.take_of_length_le hle,
        List.take_of_length_le (Nat.le_succ_of_le hle), le_refl]
  have full : atPrefix ps.length = pairs ps := congrArg pairs List.take_length
  have persist {k : ℕ} (hk : k ≤ ps.length) : atPrefix k ⊆ pairs ps :=
    full ▸ monotonePrefix hk
  have initialAt (k : ℕ) : (initial, ⊤) ∈ atPrefix k :=
    monotonePrefix (Nat.zero_le k) (by
      simpa only [atPrefix, List.take_zero, pairs, hnil] using
        Finset.mem_singleton_self (initial, ⊤))
  have insertAt (i : Fin ps.length) (v : Child (ps.get i))
      (hv : v ∈ unassignedChildren (ps.get i) ((atPrefix i.val).image Prod.fst)) :
      slotPair ⟨ps.get i, v⟩ ∈ atPrefix (i.val + 1) := by
    have heq : atPrefix (i.val + 1) = assignLabelStep pick (atPrefix i.val) (ps.get i) :=
      (hstep i).2.2.2
    rw [heq]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
  have inserted : ∀ pv ∈ slots, slotPair pv ∈ pairs ps := by
    rintro ⟨P, v⟩ ⟨i, rfl, hv⟩
    exact persist i.isLt (insertAt i v hv)
  have fresh (i : Fin ps.length) (v : Child (ps.get i))
      (hv : v ∈ unassignedChildren (ps.get i) ((atPrefix i.val).image Prod.fst)) :
      pick (ps.get i) v ∉ (atPrefix i.val).image Prod.fst :=
    fun hm => (Finset.mem_filter.mp hv).2 _ hm (hpick (ps.get i) v).1
  have pick_ne_initial : ∀ pv ∈ slots, pick pv.1 pv.2 ≠ initial := by
    rintro ⟨P, v⟩ ⟨i, rfl, hv⟩ heq
    exact fresh i v hv (Finset.mem_image.mpr ⟨_, initialAt i.val, heq.symm⟩)
  -- Every pair comes from the initial singleton or from an actual child insertion.
  have origin (k : ℕ) (hk : k ≤ ps.length) (p : Minimum U × WithTop ℝ)
      (hp : p ∈ atPrefix k) :
      p = (initial, ⊤) ∨ ∃ pv ∈ slots, slotPair pv = p := by
    induction k with
    | zero =>
      exact Or.inl (Finset.mem_singleton.mp (by simpa only
        [atPrefix, List.take_zero, pairs, hnil] using hp))
    | succ k ih =>
      let i : Fin ps.length := ⟨k, hk⟩
      have heq : atPrefix (k + 1) = assignLabelStep pick (atPrefix k) (ps.get i) :=
        (hstep i).2.2.2
      rw [heq] at hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact ih (Nat.le_of_succ_le hk) hp
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
        exact Or.inr ⟨⟨ps.get i, v⟩, ⟨i, rfl, hv⟩, rfl⟩
  have originFull (p : Minimum U × WithTop ℝ) (hp : p ∈ pairs ps) :
      p = (initial, ⊤) ∨ ∃ pv ∈ slots, slotPair pv = p :=
    origin ps.length le_rfl p (full.symm ▸ hp)
  obtain ⟨_, _, _, _, _, _, lowerChild, _, rootMerger, _⟩ := mergerTree U
  have inj : Set.InjOn (fun pv : (P : Merger U) × Child P => pick pv.1 pv.2) slots := by
    rintro ⟨P, v⟩ ⟨i, rfl, hv⟩ ⟨Q, w⟩ ⟨j, rfl, hw⟩ h
    have cannotRepeat {i j : Fin ps.length} {v : Child (ps.get i)} {w : Child (ps.get j)}
        (hv : v ∈ unassignedChildren (ps.get i) ((atPrefix i.val).image Prod.fst))
        (hw : w ∈ unassignedChildren (ps.get j) ((atPrefix j.val).image Prod.fst))
        (heq : pick (ps.get i) v = pick (ps.get j) w) : ¬ i.val < j.val := by
      intro hij
      exact fresh j w hw (Finset.mem_image.mpr
        ⟨_, monotonePrefix hij (insertAt i v hv), heq⟩)
    have hij : i = j := Fin.ext (le_antisymm (le_of_not_gt (cannotRepeat hw hv h.symm))
      (le_of_not_gt (cannotRepeat hv hw h)))
    subst j
    change pick (ps.get i) v = pick (ps.get i) w at h
    have hwv : (pick (ps.get i) v).val ∈ w.val := h.symm ▸ (hpick (ps.get i) w).1
    exact congrArg (Sigma.mk (ps.get i)) (Subtype.ext
      ((child_eq_connectedComponentIn v (hpick (ps.get i) v).1).trans
        (child_eq_connectedComponentIn w hwv).symm))
  have total (m : Minimum U) : ∃ h : WithTop ℝ, (m, h) ∈ pairs ps := by
    by_cases hm : m = initial
    · exact ⟨⊤, hm.symm ▸ persist (Nat.zero_le _) (initialAt 0)⟩
    have hcard : 2 ≤ (minima U).card := Finset.one_lt_card.mpr
      ⟨m.val, m.property, initial.val, initial.property, fun h => hm (Subtype.ext h)⟩
    obtain ⟨root, hroot, _⟩ := rootMerger hcard
    change mergerLeaves root = Set.univ at hroot
    -- At the lowest merger containing m, its child has a single leaf.
    let containing := {P : Merger U | P ∈ ps ∧ m ∈ mergerLeaves P}
    have finite : containing.Finite :=
      ps.toFinset.finite_toSet.subset fun _ h => List.mem_toFinset.mpr h.1
    obtain ⟨P, ⟨hP, hmP⟩, hlowest⟩ := Set.exists_min_image containing (fun P => P.val.1)
      finite ⟨root, hps.2.2 root, hroot.symm ▸ Set.mem_univ m⟩
    obtain ⟨A, hA, hmA⟩ := hmP
    let v : Child P := ⟨A, hA⟩
    have single : ∃ a : Minimum U, clusterLeaves U v.val = {a} := by
      rcases lowerChild P v with h | ⟨Q, ⟨hlt, hleaves⟩, _⟩
      · exact h
      · change mergerLeaves Q = clusterLeaves U v.val at hleaves
        exact (hlt.not_ge (hlowest Q ⟨hps.2.2 Q, hleaves.symm ▸ hmA⟩)).elim
    obtain ⟨a, ha⟩ := single
    have onlyLeaf (n : Minimum U) (hn : n.val ∈ v.val) : n = m :=
      (Set.mem_singleton_iff.mp (ha ▸ hn : n ∈ ({a} : Set _))).trans
        (Set.mem_singleton_iff.mp (ha ▸ hmA : m ∈ ({a} : Set _))).symm
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hP
    by_cases old : m ∈ (atPrefix i.val).image Prod.fst
    · obtain ⟨⟨n, h⟩, hmem, rfl⟩ := Finset.mem_image.mp old
      exact ⟨h, persist i.isLt.le hmem⟩
    · have hv : v ∈ unassignedChildren (ps.get i) ((atPrefix i.val).image Prod.fst) :=
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
          fun n hn hnv => old (onlyLeaf n hnv ▸ hn)⟩
      have hp := onlyLeaf (pick (ps.get i) v) (hpick (ps.get i) v).1
      exact ⟨(ps.get i).val.1, hp ▸ inserted ⟨ps.get i, v⟩ ⟨i, rfl, hv⟩⟩
  refine ⟨?_, ?_, ⟨?_, inj, ?_⟩, inserted⟩
  · intro m
    obtain ⟨h, hh⟩ := total m
    refine ⟨h, hh, fun k hk => ?_⟩
    rcases originFull _ hk with hk0 | ⟨pv, hpv, hkv⟩
    · rcases originFull _ hh with hh0 | ⟨qv, hqv, hhv⟩
      · exact congrArg Prod.snd (hk0.trans hh0.symm)
      · exact (pick_ne_initial qv hqv ((congrArg Prod.fst hhv).trans
          (congrArg Prod.fst hk0))).elim
    · rcases originFull _ hh with hh0 | ⟨qv, hqv, hhv⟩
      · exact (pick_ne_initial pv hpv ((congrArg Prod.fst hkv).trans
          (congrArg Prod.fst hh0))).elim
      · have heq := inj hpv hqv ((congrArg Prod.fst hkv).trans (congrArg Prod.fst hhv).symm)
        exact congrArg Prod.snd (hkv.symm.trans ((congrArg slotPair heq).trans hhv))
  · intro m
    constructor
    · intro hm
      rcases originFull _ hm with heq | ⟨pv, _, heq⟩
      · exact congrArg Prod.fst heq
      · exact (WithTop.coe_ne_top (congrArg Prod.snd heq)).elim
    · rintro rfl
      exact persist (Nat.zero_le _) (initialAt 0)
  · exact fun pv hpv => ⟨pv.1.val.1, inserted pv hpv⟩
  · rintro m ⟨H, hH⟩
    rcases originFull _ hH with heq | ⟨pv, hpv, heq⟩
    · exact (WithTop.coe_ne_top (congrArg Prod.snd heq)).elim
    · exact ⟨pv, hpv, congrArg Prod.fst heq⟩

private theorem labelling_fold_order_eq {d : ℕ} {U : MorsePotential d}
    (pick : (P : Merger U) → Child P → Minimum U)
    (hpick : ∀ P v, (pick P v).val ∈ v.val ∧ U.U (pick P v).val = childBottom P v)
    (xs ys : List (Merger U))
    (hx : xs.Pairwise (fun P Q => Q.val.1 ≤ P.val.1))
    (hy : ys.Pairwise (fun P Q => Q.val.1 ≤ P.val.1)) (hperm : xs.Perm ys)
    (old : Finset (Minimum U × WithTop ℝ)) :
    xs.foldl (assignLabelStep pick) old = ys.foldl (assignLabelStep pick) old := by
  have commute (P Q : Merger U) (h : P.val.1 = Q.val.1) :
      Function.Commute (fun s => assignLabelStep pick s P)
        (fun s => assignLabelStep pick s Q) := by
    by_cases heq : P = Q
    · subst Q
      exact fun _ => rfl
    · exact ((exists_descendingMergerOrder_and_commute U).2 P Q heq h).2 pick hpick |>.2
  induction xs generalizing ys old with
  | nil =>
    have heq : ys = [] := List.nil_perm.mp hperm
    subst ys
    rfl
  | cons P xs ih =>
    obtain ⟨as, bs, rfl⟩ := List.append_of_mem (hperm.mem_iff.mp List.mem_cons_self)
    have htail : xs.Perm (as ++ bs) := (hperm.trans List.perm_middle).cons_inv
    have hsub : List.Sublist (as ++ bs) (as ++ P :: bs) :=
      List.Sublist.append (List.Sublist.refl as) (List.sublist_cons_self P bs)
    have move (s : Finset (Minimum U × WithTop ℝ)) :
        assignLabelStep pick (as.foldl (assignLabelStep pick) s) P =
          as.foldl (assignLabelStep pick) (assignLabelStep pick s P) := by
      have heights : ∀ Q ∈ as, P.val.1 = Q.val.1 := by
        intro Q hQ
        have hPQ := (List.pairwise_cons.mp hx).1 Q
          (htail.mem_iff.mpr (List.mem_append_left bs hQ))
        have hQP := (List.pairwise_append.mp hy).2.2 Q hQ P List.mem_cons_self
        exact le_antisymm hQP hPQ
      have sameHeight (Q : Merger U) (hQ : Q ∈ as ++ [P]) : P.val.1 = Q.val.1 := by
        rcases List.mem_append.mp hQ with hQ | hQ
        · exact heights Q hQ
        · rw [List.mem_singleton.mp hQ]
      have hmove := (List.perm_middle (a := P) (l₁ := as) (l₂ := [])).foldl_eq'
        (f := assignLabelStep pick) (fun Q hQ R hR t =>
          commute R Q ((sameHeight R hR).symm.trans (sameHeight Q hQ)) t) s
      simpa only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.append_nil]
        using hmove
    simpa only [List.foldl_cons, List.foldl_append, move] using
      ih (as ++ bs) (List.pairwise_cons.mp hx).2 (hy.sublist hsub) htail
        (assignLabelStep pick old P)

open Classical in
private def labellingRecorded {d : ℕ} {U : MorsePotential d} (M : LabellingChoices U)
    (ps : List (Merger U)) : Finset (Minimum U × WithTop ℝ) :=
  ps.foldl (fun old P => old ∪
    ((P.children.attach.filter fun v => (M.inherited P).val ∉ v.val).image
      fun v => (M.representative P v, (P.val.1 : WithTop ℝ)))) {(M.initial, ⊤)}

open Classical in
private theorem labelling_step_eq {d : ℕ} {U : MorsePotential d}
    (M : LabellingChoices U) (pick : (P : Merger U) → Child P → Minimum U)
    (P : Merger U) (old : Finset (Minimum U × WithTop ℝ))
    (p : Minimum U × WithTop ℝ) (hp : p ∈ old)
    (hu : ∀ q ∈ old, q.1 ∈ mergerLeaves P → q = p) (hin : M.inherited P = p.1)
    (hext : ∀ v, (M.inherited P).val ∉ v.val → M.representative P v = pick P v) :
    old ∪ ((P.children.attach.filter fun v => (M.inherited P).val ∉ v.val).image
      fun v => (M.representative P v, (P.val.1 : WithTop ℝ))) =
        assignLabelStep pick old P := by
  classical
  have hf : (P.children.attach.filter fun v => (M.inherited P).val ∉ v.val) =
      unassignedChildren P (old.image Prod.fst) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_attach, true_and, hin]
    exact (labelling_unassigned_iff P old p hp hu v).symm
  unfold assignLabelStep
  congr 1
  rw [← hf]
  apply Finset.image_congr
  intro v hv
  exact congrArg (fun m => (m, (P.val.1 : WithTop ℝ)))
    (hext v (Finset.mem_filter.mp hv).2)

open Classical in
private theorem labelling_prefix_eq {d : ℕ} {U : MorsePotential d}
    (initial : Minimum U) (hmin : ∀ m : Minimum U, U.U initial.val ≤ U.U m.val)
    (pick : (P : Merger U) → Child P → Minimum U)
    (hpick : ∀ P v, (pick P v).val ∈ v.val ∧ U.U (pick P v).val = childBottom P v)
    (M : LabellingChoices U) (hini : M.initial = initial)
    (hext : ∀ P v, (M.inherited P).val ∉ v.val → M.representative P v = pick P v)
    (ps : List (Merger U)) (hps : IsDescendingMergerOrder ps)
    (hstep : ∀ i : Fin ps.length,
      labellingRecorded M (ps.take i.val) = assignedLabelPairs initial pick (ps.take i.val) →
      ∃ h, (M.inherited (ps.get i), h) ∈ assignedLabelPairs initial pick (ps.take i.val) ∧
        M.inherited (ps.get i) ∈ mergerLeaves (ps.get i)) :
    ∀ k, k ≤ ps.length →
      labellingRecorded M (ps.take k) = assignedLabelPairs initial pick (ps.take k) := by
  intro k hk
  induction k with
  | zero => simp only [List.take_zero, labellingRecorded, assignedLabelPairs,
      List.foldl_nil, hini]
  | succ k ih =>
    let i : Fin ps.length := ⟨k, hk⟩
    have prev := ih (Nat.le_of_succ_le hk)
    obtain ⟨h, hh, hleaf⟩ := hstep i prev
    obtain ⟨p, hp, _, _, hu, _⟩ :=
      (assignedLabelPairs_prefix_invariant initial hmin pick hpick ps hps).2.2.1 i |>.2.1
    have hin := congrArg Prod.fst (hu _ hh hleaf)
    simp only [labellingRecorded, assignedLabelPairs,
      List.take_succ_eq_append_getElem (show k < ps.length from hk),
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    change labellingRecorded M (ps.take k) ∪ _ =
      assignLabelStep pick (assignedLabelPairs initial pick (ps.take k)) (ps.get i)
    rw [prev]
    exact labelling_step_eq M pick (ps.get i) _ p hp hu hin (hext (ps.get i))

open Classical in
private theorem labelling_trace {d : ℕ} {U : MorsePotential d}
    (initial : Minimum U) (hmin : ∀ m : Minimum U, U.U initial.val ≤ U.U m.val)
    (pick : (P : Merger U) → Child P → Minimum U)
    (hpick : ∀ P v, (pick P v).val ∈ v.val ∧ U.U (pick P v).val = childBottom P v)
    (M : MergerLabelling U) (hini : M.val.initial = initial)
    (hext : ∀ P v, (M.val.inherited P).val ∉ v.val →
      M.val.representative P v = pick P v) :
    ∃ ps, IsDescendingMergerOrder (U := U) ps ∧
      (∀ i : Fin ps.length, ∃ h,
        (M.val.inherited (ps.get i), h) ∈ assignedLabelPairs initial pick (ps.take i.val) ∧
        M.val.inherited (ps.get i) ∈ mergerLeaves (ps.get i)) ∧
      (∀ P v, M.val.representative P v =
        if (M.val.inherited P).val ∈ v.val then M.val.inherited P else pick P v) ∧
      ∀ m h, (m, h) ∈ assignedLabelPairs initial pick ps ↔ M.val.label m = h := by
  classical
  obtain ⟨_, ps, hn, hs, hall, hsteps, hgraph⟩ := M.property
  have hps : IsDescendingMergerOrder ps := ⟨hn, hs, hall⟩
  have inheritedAt (i : Fin ps.length)
      (prev : labellingRecorded M.val (ps.take i.val) =
        assignedLabelPairs initial pick (ps.take i.val)) :
      ∃ h, (M.val.inherited (ps.get i), h) ∈ assignedLabelPairs initial pick (ps.take i.val) ∧
        M.val.inherited (ps.get i) ∈ mergerLeaves (ps.get i) := by
    obtain ⟨⟨v, hv, hmv⟩, ⟨h, hh⟩, _⟩ := hsteps i
    change (M.val.inherited (ps.get i), h) ∈ labellingRecorded M.val (ps.take i.val) at hh
    exact ⟨h, prev ▸ hh, ⟨v, hv, hmv⟩⟩
  have prefixEq := labelling_prefix_eq initial hmin pick hpick M.val hini hext ps hps inheritedAt
  refine ⟨ps, hps, fun i => inheritedAt i (prefixEq i.val i.isLt.le), ?_, ?_⟩
  · intro P v
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (hall P)
    have hc := (hsteps i).2.2 v
    split_ifs with hv
    · simpa only [ite_eq_left hv] using hc
    · exact hext _ v hv
  · have full := prefixEq ps.length le_rfl
    rw [List.take_length] at full
    exact fun m h => full ▸ hgraph m h

private theorem labelling_exists {d : ℕ} {U : MorsePotential d}
    (initial : Minimum U) (hmin : ∀ m : Minimum U, U.U initial.val ≤ U.U m.val)
    (pick : (P : Merger U) → Child P → Minimum U)
    (hpick : ∀ P v, (pick P v).val ∈ v.val ∧ U.U (pick P v).val = childBottom P v) :
    ∃ M : MergerLabelling U, M.val.initial = initial ∧
      ∀ P v, (M.val.inherited P).val ∉ v.val → M.val.representative P v = pick P v := by
  classical
  obtain ⟨ps, hps⟩ := (exists_descendingMergerOrder_and_commute U).1
  have hstep := (assignedLabelPairs_prefix_invariant initial hmin pick hpick ps hps).2.2.1
  have available (i : Fin ps.length) :
      ∃ p ∈ assignedLabelPairs initial pick (ps.take i.val),
        p.1 ∈ mergerLeaves (ps.get i) ∧
        ∀ q ∈ assignedLabelPairs initial pick (ps.take i.val),
          q.1 ∈ mergerLeaves (ps.get i) → q = p := by
    obtain ⟨p, hp, hleaf, _, hu, _⟩ := (hstep i).2.1
    exact ⟨p, hp, hleaf, hu⟩
  let selected (i : Fin ps.length) := Classical.choose (available i)
  have spec (i : Fin ps.length) := Classical.choose_spec (available i)
  let index (P : Merger U) := Classical.choose (List.mem_iff_get.mp (hps.2.2 P))
  have getIndex (P : Merger U) : ps.get (index P) = P :=
    Classical.choose_spec (List.mem_iff_get.mp (hps.2.2 P))
  have indexGet (i : Fin ps.length) : index (ps.get i) = i :=
    hps.1.injective_get (getIndex (ps.get i))
  have total := (assignedLabelPairs_functional_and_exhaustive initial hmin pick hpick ps hps).1
  let data : LabellingChoices U :=
    { initial := initial
      inherited := fun P => (selected (index P)).1
      representative := fun P v =>
        if (selected (index P)).1.val ∈ v.val then (selected (index P)).1 else pick P v
      label := fun m => Classical.choose (total m) }
  have inherited (i : Fin ps.length) : data.inherited (ps.get i) = (selected i).1 := by
    dsimp only [data]
    rw [indexGet]
  have repChoice (P : Merger U) (v : Child P) (hv : (data.inherited P).val ∉ v.val) :
      data.representative P v = pick P v := ite_eq_right hv
  have prefixEq := labelling_prefix_eq initial hmin pick hpick data rfl repChoice ps hps
    (by
      intro i _
      rw [inherited i]
      exact ⟨(selected i).2, (spec i).1, (spec i).2.1⟩)
  let M : MergerLabelling U := ⟨data, by
    refine ⟨hmin, ps, hps.1, hps.2.1, hps.2.2, ?_, ?_⟩
    · intro i
      have hp := (spec i).1
      have hleaf := (spec i).2.1
      change (selected i).1 ∈ mergerLeaves (ps.get i) at hleaf
      obtain ⟨v, hv, hmv⟩ := hleaf
      refine ⟨⟨v, hv, ?_⟩, ⟨(selected i).2, ?_⟩, ?_⟩
      · rw [inherited i]
        exact hmv
      · change (data.inherited (ps.get i), (selected i).2) ∈
          labellingRecorded data (ps.take i.val)
        rw [prefixEq i.val i.isLt.le, inherited i]
        exact hp
      · intro w
        split_ifs with hw
        · exact ite_eq_left hw
        · refine ⟨?_, ?_⟩
          · rw [repChoice _ w hw]
            exact (hpick _ w).1
          · intro m hm
            rw [repChoice _ w hw]
            obtain ⟨a, _, ha, hlow⟩ := exists_childBottom_minimum (ps.get i) w
            exact ((hpick _ w).2.trans ha.symm).le.trans
              (hlow m (mem_childMinima.mpr hm))
    · intro m h
      change (m, h) ∈ labellingRecorded data ps ↔ data.label m = h
      have full := prefixEq ps.length le_rfl
      rw [List.take_length] at full
      rw [full]
      have hlabel := Classical.choose_spec (total m)
      exact ⟨fun hh => (hlabel.2 h hh).symm, fun hh => hh ▸ hlabel.1⟩
    ⟩
  exact ⟨M, rfl, repChoice⟩

/-- The descending rule gives exactly one labelling for a fixed initial minimum and
fixed choices of a lowest minimum in each noninherited child. -/
theorem existsUnique_mergerLabelling_of_choices {d : ℕ} {U : MorsePotential d}
    (initial : Minimum U) (hmin : ∀ m : Minimum U, U.U initial.val ≤ U.U m.val)
    (pick : (P : Merger U) → Child P → Minimum U)
    (hpick : ∀ P v, (pick P v).val ∈ v.val ∧ U.U (pick P v).val = childBottom P v) :
    ∃! M : MergerLabelling U, M.val.initial = initial ∧
      ∀ P v, (M.val.inherited P).val ∉ v.val → M.val.representative P v = pick P v := by
  classical
  obtain ⟨M, hM⟩ := labelling_exists initial hmin pick hpick
  refine ⟨M, hM, ?_⟩
  intro N hN
  obtain ⟨ps, hps, hp, hr, hg⟩ := labelling_trace initial hmin pick hpick M hM.1 hM.2
  obtain ⟨qs, hqs, hq, hs, hk⟩ := labelling_trace initial hmin pick hpick N hN.1 hN.2
  have perm : ps.Perm qs := (List.perm_ext_iff_of_nodup hps.1 hqs.1).mpr
    fun P => ⟨fun _ => hqs.2.2 P, fun _ => hps.2.2 P⟩
  have cutoff (H : ℝ) :
      assignedLabelPairs initial pick (ps.filter (fun P => H < P.val.1)) =
        assignedLabelPairs initial pick (qs.filter (fun P => H < P.val.1)) :=
    labelling_fold_order_eq pick hpick _ _ (hps.2.1.filter _) (hqs.2.1.filter _)
      (perm.filter _) _
  have hinherited : N.val.inherited = M.val.inherited := by
    funext P
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hps.2.2 P)
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp (hqs.2.2 P)
    obtain ⟨a, ha, hla⟩ := hp i
    obtain ⟨b, hb, hlb⟩ := hq j
    have invP := (assignedLabelPairs_prefix_invariant initial hmin pick hpick ps hps).2.2.1 i
    have invQ := (assignedLabelPairs_prefix_invariant initial hmin pick hpick qs hqs).2.2.1 j
    have beforeQ := (invQ.1 (qs.get j) rfl (get_not_mem_take qs hqs.1 j)
      (N.val.inherited (qs.get j), b) hlb).mp hb
    have hheight : (qs.get j).val.1 = (ps.get i).val.1 :=
      congrArg (fun Q : Merger U => Q.val.1) (hj.trans hi.symm)
    rw [hheight] at beforeQ
    have cut := cutoff (ps.get i).val.1
    have beforeP : (N.val.inherited (qs.get j), b) ∈
        assignedLabelPairs initial pick (ps.filter (fun Q => (ps.get i).val.1 < Q.val.1)) :=
      cut ▸ beforeQ
    have hlbP : N.val.inherited (qs.get j) ∈ mergerLeaves (ps.get i) :=
      (hj.trans hi.symm) ▸ hlb
    have atP := (invP.1 (ps.get i) rfl (get_not_mem_take ps hps.1 i)
      (N.val.inherited (qs.get j), b) hlbP).mpr beforeP
    obtain ⟨p, _, _, _, hu, _⟩ := invP.2.1
    have eqPairs := (hu _ atP hlbP).trans (hu _ ha hla).symm
    simpa only [hi, hj] using congrArg Prod.fst eqPairs
  have hrepresentative : N.val.representative = M.val.representative := by
    funext P v
    rw [hs, hr]
    rw [congrFun hinherited P]
  have hlabel : N.val.label = M.val.label := by
    funext m
    have full : assignedLabelPairs initial pick ps = assignedLabelPairs initial pick qs :=
      labelling_fold_order_eq pick hpick ps qs hps.2.1 hqs.2.1 perm _
    have hm := (hk m (N.val.label m)).mpr rfl
    rw [← full] at hm
    exact ((hg m (N.val.label m)).mp hm).symm
  apply Subtype.ext
  cases hnv : N.val with
  | mk ni nin nr nl =>
    cases hmv : M.val with
    | mk mi min mr ml =>
      have hini := hN.1.trans hM.1.symm
      simp only [hnv, hmv] at hini hinherited hrepresentative hlabel
      cases hini
      cases hinherited
      cases hrepresentative
      cases hlabel
      rfl

end EyringKramer.Multiwell.Hierarchy

end
