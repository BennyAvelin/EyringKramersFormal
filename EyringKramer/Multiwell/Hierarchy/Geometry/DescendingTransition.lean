/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EyringKramer.Multiwell.Hierarchy.Geometry.DescendingComponents
import EyringKramer.Multiwell.Hierarchy.Geometry.MergerTree
import EyringKramer.Multiwell.Hierarchy.Geometry.ChildBottom
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MergerTree

/-! # Assigned minima and height pairs along the descending traversal -/

set_option autoImplicit false

@[expose] public noncomputable section

namespace EyringKramer.Multiwell.Hierarchy

variable {d : ℕ} {U : MorsePotential d}

open Classical in
/-- The assigned minima after a processed prefix, starting with the initial minimum. -/
def assignedMinima (initial : Minimum U) (pick : (P : Merger U) → Child P → Minimum U)
    (ps : List (Merger U)) : Finset (Minimum U) :=
  ps.foldl (assignMinimumStep pick) {initial}

open Classical in
/-- The initial minimum persists, and each successive prefix performs one assignment step. -/
theorem assignedMinima_prefix (initial : Minimum U)
    (pick : (P : Merger U) → Child P → Minimum U) (ps : List (Merger U)) :
    assignedMinima initial pick [] = {initial} ∧
      (∀ k : ℕ, initial ∈ assignedMinima initial pick (ps.take k)) ∧
      ∀ i : Fin ps.length,
        assignedMinima initial pick (ps.take (i.val + 1)) =
          assignMinimumStep pick (assignedMinima initial pick (ps.take i.val)) (ps.get i) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro k
    unfold assignedMinima
    apply List.foldlRecOn (motive := fun old => initial ∈ old)
    · exact Finset.mem_singleton_self initial
    · intro old hmem P _
      exact Finset.mem_union.mpr (Or.inl hmem)
  · intro i
    simp only [assignedMinima, List.take_succ_eq_append_getElem i.isLt,
      List.foldl_append, List.foldl_cons, List.foldl_nil, List.get_eq_getElem]

open Classical in
/-- The assigned minimum and height pairs after a processed prefix. -/
def assignedLabelPairs (initial : Minimum U) (pick : (P : Merger U) → Child P → Minimum U)
    (ps : List (Merger U)) : Finset (Minimum U × WithTop ℝ) :=
  ps.foldl (assignLabelStep pick) {(initial, ⊤)}

/-- This pair is the only assigned pair in the cluster and its minimum attains the bottom. -/
def IsAssignedRepresentative (old : Finset (Minimum U × WithTop ℝ))
    (v : Set (Spectral.Point d)) (p : Minimum U × WithTop ℝ) : Prop :=
  p ∈ old ∧ p.1.val ∈ v ∧
    (∀ m : Minimum U, m.val ∈ v → U.U p.1.val ≤ U.U m.val) ∧
    ∀ q ∈ old, q.1.val ∈ v → q = p

open Classical Set in
/-- The initial minimum represents the whole space at top and is the only leaf
when there is no finite separating height. -/
theorem assignedRepresentative_at_top (initial : Minimum U)
    (hmin : ∀ m : Minimum U, U.U initial.val ≤ U.U m.val) :
    IsStrictClusterAt U ⊤ (univ : Set (Spectral.Point d)) ∧
    IsAssignedRepresentative ({(initial, ⊤)} : Finset (Minimum U × WithTop ℝ))
      univ (initial, ⊤) ∧
    ((∀ H : ℝ, (H : WithTop ℝ) ∉ separatingLevels U) →
      (minima U).card = 1 ∧ ∀ m : Minimum U, m = initial) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨initial.val, WithTop.coe_lt_top _, ?_⟩
    have hsublevel : {x : Spectral.Point d | (U.U x : WithTop ℝ) < ⊤} = univ :=
      eq_univ_of_forall fun _ => WithTop.coe_lt_top _
    rw [hsublevel, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  · refine ⟨Finset.mem_singleton_self _, mem_univ _, fun m _ => hmin m, ?_⟩
    intro q hq _
    exact Finset.mem_singleton.mp hq
  · intro hlevels
    have hle : (minima U).card ≤ 1 := by
      apply le_of_not_gt
      intro hmany
      obtain ⟨⟨P, _, _⟩, _⟩ := (topMerger_and_singleLeaf U).1 hmany
      obtain ⟨v, ⟨w, z, hz, he⟩, _⟩ := P.property
      have hs : IsSeparatingSaddle U z :=
        he.elim (fun h => ⟨v, w, h⟩) (fun h => ⟨w, v, h⟩)
      exact hlevels P.val.1 (Or.inr ⟨z, hs, WithTop.coe_eq_coe.mpr hz.symm⟩)
    have hcard := le_antisymm hle (Finset.one_le_card.mpr ⟨initial.val, initial.property⟩)
    have hsingle : Subsingleton (Minimum U) := Finset.card_le_one_iff_subsingleton_coe.mp hle
    exact ⟨hcard, fun m => hsingle.elim m initial⟩

private theorem transition_unassigned_iff (P : Merger U)
    (old : Finset (Minimum U × WithTop ℝ)) (v : Child P) :
    v ∈ unassignedChildren P (old.image Prod.fst) ↔
      ∀ q ∈ old, q.1.val ∉ v.val := by
  classical
  simp [unassignedChildren]

private theorem transition_fold_subset
    (pick : (P : Merger U) → Child P → Minimum U)
    (ps : List (Merger U)) (old : Finset (Minimum U × WithTop ℝ)) :
    old ⊆ ps.foldl (assignLabelStep pick) old := by
  classical
  apply List.foldlRecOn (motive := fun new => old ⊆ new)
  · exact Finset.Subset.refl _
  · intro new hnew P _
    exact hnew.trans Finset.subset_union_left

private theorem transition_fold_origin
    (pick : (P : Merger U) → Child P → Minimum U)
    (ps : List (Merger U)) (old : Finset (Minimum U × WithTop ℝ))
    (q : Minimum U × WithTop ℝ) (hq : q ∈ ps.foldl (assignLabelStep pick) old) :
    q ∈ old ∨ ∃ P ∈ ps, ∃ v : Child P,
      (∀ r ∈ old, r.1.val ∉ v.val) ∧ q = (pick P v, (P.val.1 : WithTop ℝ)) := by
  classical
  induction ps generalizing old with
  | nil => exact Or.inl hq
  | cons P ps ih =>
    rcases ih _ hq with hq | ⟨Q, hQ, v, hv, heq⟩
    · rcases Finset.mem_union.mp hq with hq | hq
      · exact Or.inl hq
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
        exact Or.inr ⟨P, List.mem_cons_self, v,
          (transition_unassigned_iff P old v).mp hv, rfl⟩
    · exact Or.inr ⟨Q, List.mem_cons_of_mem P hQ, v,
        fun r hr => hv r (Finset.mem_union_left _ hr), heq⟩

private theorem transition_fold_insert (H : ℝ)
    (pick : (P : Merger U) → Child P → Minimum U)
    (hpick : ∀ P v, (pick P v).val ∈ v.val ∧ U.U (pick P v).val = childBottom P v)
    (ps : List (Merger U)) (hps : ∀ P ∈ ps, P.val.1 = H)
    (old : Finset (Minimum U × WithTop ℝ)) (P : Merger U) (hP : P ∈ ps)
    (v : Child P) (hv : ∀ q ∈ old, q.1.val ∉ v.val) :
    (pick P v, (H : WithTop ℝ)) ∈ ps.foldl (assignLabelStep pick) old := by
  classical
  have heq := (List.perm_cons_erase hP).foldl_eq' (f := assignLabelStep pick) (by
    intro Q hQ R hR new
    by_cases hQR : Q = R
    · rw [hQR]
    · exact ((exists_descendingMergerOrder_and_commute U).2 Q R hQR
        ((hps Q hQ).trans (hps R hR).symm)).2 pick hpick |>.2 new |>.symm) old
  rw [heq, List.foldl_cons]
  apply transition_fold_subset pick (ps.erase P) _
  apply Finset.mem_union_right
  apply Finset.mem_image.mpr
  refine ⟨v, (transition_unassigned_iff P old v).mpr hv, ?_⟩
  rw [hps P hP]

private theorem transition_child_eq (H : ℝ) (P : Merger U) (hP : P.val.1 = H)
    (w : Child P) (v : Set (Spectral.Point d)) (hv : IsStrictClusterAt U H v)
    (x : Spectral.Point d) (hxv : x ∈ v) (hxw : x ∈ w.val) : v = w.val := by
  have hw : IsStrictClusterAt U H w.val := hP ▸ (mergerTree U).2.2.2.2.1 P w
  obtain ⟨a, _, ha⟩ := hv
  obtain ⟨b, _, hb⟩ := hw
  exact (ha.trans (connectedComponentIn_eq (ha ▸ hxv))).trans
    (hb.trans (connectedComponentIn_eq (hb ▸ hxw))).symm

open Classical in
/-- A complete height batch retains inherited representatives and labels every other child. -/
theorem assignedRepresentatives_step {d : ℕ} {U : MorsePotential d}
    (H : ℝ) (hH : (H : WithTop ℝ) ∈ separatingLevels U) (t : WithTop ℝ)
    (ht : IsNextSeparatingLevel U H t) (batch : List (Merger U))
    (hbatch : batch.Nodup ∧ ∀ P, P ∈ batch ↔ P.val.1 = H)
    (old : Finset (Minimum U × WithTop ℝ))
    (hold : ∀ W, IsStrictClusterAt U t W →
      ∃ p, IsAssignedRepresentative old W p ∧ (H : WithTop ℝ) < p.2)
    (pick : (P : Merger U) → Child P → Minimum U)
    (hpick : ∀ P v, (pick P v).val ∈ v.val ∧ U.U (pick P v).val = childBottom P v) :
    let new := batch.foldl (assignLabelStep pick) old;
    old ⊆ new ∧
      (∀ W, IsStrictClusterAt U t W → ∃ p, IsAssignedRepresentative old W p ∧
        (∀ v, IsStrictClusterAt U H v → v ⊆ W →
          clusterLeaves U v = clusterLeaves U W → IsAssignedRepresentative new v p) ∧
        (clusterLeaves U W = {p.1} → H ≤ U.U p.1.val →
          p ∈ new ∧ ∀ v, IsStrictClusterAt U H v → ¬ v ⊆ W) ∧
        ∀ P ∈ batch, (∃ v : Child P, v.val ⊆ W) →
          ∃ iv : Child P, p.1.val ∈ iv.val ∧ IsAssignedRepresentative new iv.val p ∧
            ∀ v : Child P, childBottom P iv ≤ childBottom P v ∧
              (v ≠ iv → (pick P v) ∉ old.image Prod.fst ∧
                IsAssignedRepresentative new v.val (pick P v, (H : WithTop ℝ)))) ∧
      ∀ v, IsStrictClusterAt U H v →
        ∃ p, IsAssignedRepresentative new v p ∧ (H : WithTop ℝ) ≤ p.2 := by
  classical
  dsimp only
  let new := batch.foldl (assignLabelStep pick) old
  have height (P : Merger U) (hP : P ∈ batch) : P.val.1 = H := (hbatch.2 P).mp hP
  have subset : old ⊆ new := transition_fold_subset pick batch old
  have inherited (W : Set (Spectral.Point d)) (p : Minimum U × WithTop ℝ)
      (hp : IsAssignedRepresentative old W p) (v : Set (Spectral.Point d))
      (hv : IsStrictClusterAt U H v) (hvW : v ⊆ W) (hpv : p.1.val ∈ v) :
      IsAssignedRepresentative new v p := by
    refine ⟨subset hp.1, hpv, fun m hm => hp.2.2.1 m (hvW hm), ?_⟩
    intro q hq hqv
    rcases transition_fold_origin pick batch old q hq with hqo | ⟨P, hP, w, hw, heq⟩
    · exact hp.2.2.2 q hqo (hvW hqv)
    · have hvw := transition_child_eq H P (height P hP) w v hv q.1.val hqv
        (heq ▸ (hpick P w).1)
      exact (hw p hp.1 (hvw ▸ hpv)).elim
  have fresh (W : Set (Spectral.Point d)) (p : Minimum U × WithTop ℝ)
      (hp : IsAssignedRepresentative old W p) (P : Merger U) (hP : P ∈ batch)
      (v : Child P) (hvW : v.val ⊆ W) (hpv : p.1.val ∉ v.val) :
      (pick P v) ∉ old.image Prod.fst ∧
        IsAssignedRepresentative new v.val (pick P v, (H : WithTop ℝ)) := by
    have avoids : ∀ q ∈ old, q.1.val ∉ v.val := by
      intro q hq hqv
      exact hpv (hp.2.2.2 q hq (hvW hqv) ▸ hqv)
    refine ⟨?_, ?_⟩
    · intro hm
      obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp hm
      exact avoids q hq (heq ▸ (hpick P v).1)
    · refine ⟨transition_fold_insert H pick hpick batch height old P hP v avoids,
        (hpick P v).1, ?_, ?_⟩
      · obtain ⟨m, hm, hbottom, hmin⟩ := exists_childBottom_minimum P v
        intro n hn
        rw [(hpick P v).2, ← hbottom]
        exact hmin n (mem_childMinima.mpr hn)
      · intro q hq hqv
        rcases transition_fold_origin pick batch old q hq with hqo | ⟨Q, hQ, w, _, heq⟩
        · exact (avoids q hqo hqv).elim
        · have hPQ : P = Q := by
            by_contra hne
            have hd := ((exists_descendingMergerOrder_and_commute U).2 P Q hne
              ((height P hP).trans (height Q hQ).symm)).1
            exact Set.disjoint_left.mp hd ⟨v.val, v.property, hqv⟩
              ⟨w.val, w.property, heq ▸ (hpick Q w).1⟩
          subst Q
          have hv : IsStrictClusterAt U H v.val :=
            height P hP ▸ (mergerTree U).2.2.2.2.1 P v
          have hvw : v = w := Subtype.ext
            (transition_child_eq H P (height P hP) w v.val hv q.1.val hqv
              (heq ▸ (hpick P w).1))
          subst w
          simpa only [height P hP] using heq
  have split (W : Set (Spectral.Point d)) (hW : IsStrictClusterAt U t W)
      (p : Minimum U × WithTop ℝ) (hp : IsAssignedRepresentative old W p)
      (P : Merger U) (hP : P ∈ batch) (ha : ∃ v : Child P, v.val ⊆ W) :
      ∃ iv : Child P, p.1.val ∈ iv.val ∧ IsAssignedRepresentative new iv.val p ∧
        ∀ v : Child P, childBottom P iv ≤ childBottom P v ∧
          (v ≠ iv → (pick P v) ∉ old.image Prod.fst ∧
            IsAssignedRepresentative new v.val (pick P v, (H : WithTop ℝ))) := by
    obtain ⟨a, haW⟩ := ha
    have htP : IsNextSeparatingLevel U P.val.1 t := (height P hP).symm ▸ ht
    obtain ⟨Z, ⟨hZ, hchildren⟩, _⟩ := existsUnique_upperCluster_of_merger P t htP
    have haH : IsStrictClusterAt U H a.val :=
      height P hP ▸ (mergerTree U).2.2.2.2.1 P a
    have hZW : Z = W :=
      (successiveCluster_cover_and_lowest_singletons U H hH t ht a.val haH).1.unique
        ⟨hZ, ((hchildren a.val).mp a.property).2⟩ ⟨hW, haW⟩
    rw [hZW, height P hP] at hchildren
    have hleaves := (mergerLeaves_eq_at_nextLevel P t htP W hW a haW).2
    have hpm : p.1 ∈ mergerLeaves P := hleaves ▸ hp.2.1
    obtain ⟨iv, hiv, hpiv⟩ := hpm
    let i : Child P := ⟨iv, hiv⟩
    have hiH := ((hchildren iv).mp hiv).1
    have hiW := ((hchildren iv).mp hiv).2
    refine ⟨i, hpiv, inherited W p hp iv hiH hiW hpiv, ?_⟩
    have hbottom : U.U p.1.val = childBottom P i := by
      obtain ⟨m, hm, hmB, hmmin⟩ := exists_childBottom_minimum P i
      apply le_antisymm
      · rw [← hmB]
        exact hp.2.2.1 m (hiW (mem_childMinima.mp hm))
      · rw [← hmB]
        exact hmmin p.1 (mem_childMinima.mpr hpiv)
    intro v
    have hvH := ((hchildren v.val).mp v.property).1
    have hvW := ((hchildren v.val).mp v.property).2
    refine ⟨?_, ?_⟩
    · rw [← hbottom, ← (hpick P v).2]
      exact hp.2.2.1 (pick P v) (hvW (hpick P v).1)
    · intro hvi
      apply fresh W p hp P hP v hvW
      intro hpv
      exact hvi (Subtype.ext
        (transition_child_eq H P (height P hP) i v.val hvH p.1.val hpv hpiv))
  refine ⟨subset, ?_, ?_⟩
  · intro W hW
    obtain ⟨p, hp, _⟩ := hold W hW
    refine ⟨p, hp, ?_, ?_, split W hW p hp⟩
    · intro v hv hvW hleaves
      apply inherited W p hp v hv hvW
      exact (show p.1 ∈ clusterLeaves U v from hleaves.symm ▸ hp.2.1)
    · intro hsingle hvanish
      exact ⟨subset hp.1,
        (singletonCluster_persists_iff_minimum_below U H hH t ht W hW p.1 hsingle).2
          hvanish⟩
  · intro v hv
    obtain ⟨W, ⟨hW, hvW⟩, _⟩ :=
      (successiveCluster_cover_and_lowest_singletons U H hH t ht v hv).1
    obtain ⟨p, hp, hpHeight⟩ := hold W hW
    by_cases hpv : p.1.val ∈ v
    · exact ⟨p, inherited W p hp v hv hvW hpv, hpHeight.le⟩
    · have hmulti : ∃ m ∈ clusterLeaves U W, ∃ n ∈ clusterLeaves U W, m ≠ n := by
        obtain ⟨m, hm, _⟩ :=
          (successiveCluster_cover_and_lowest_singletons U H hH t ht v hv).2.1
        exact ⟨p.1, hp.2.1, m, hvW hm, fun heq => hpv (heq ▸ hm)⟩
      rcases (successiveCluster_persists_or_splits U H hH t ht W hW hmulti).2 with
        ⟨V, _, _, hleaves, unique⟩ | ⟨P, ⟨hPH, hchildren⟩, _⟩
      · have hpV : p.1 ∈ clusterLeaves U V := hleaves.symm ▸ hp.2.1
        exact (hpv (unique v hv hvW ▸ hpV)).elim
      · have hP : P ∈ batch := (hbatch.2 P).mpr hPH
        let w : Child P := ⟨v, (hchildren v).mpr ⟨hv, hvW⟩⟩
        exact ⟨(pick P w, (H : WithTop ℝ)), (fresh W p hp P hP w hvW hpv).2, le_rfl⟩

end EyringKramer.Multiwell.Hierarchy

end
