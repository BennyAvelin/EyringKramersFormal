/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EyringKramer.Multiwell.Hierarchy.Geometry.MergerComponents
import EyringKramer.Multiwell.Hierarchy.Geometry.DescendingComponents
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels

/-! # Children, parents and the root of the merger tree -/

public section

open Set

namespace EyringKramer.Multiwell.Hierarchy

section

variable {d : ℕ} {U : MorsePotential d}

private theorem child_clusterLeaves_nonempty (P : Merger U) {t : WithTop ℝ}
    (ht : IsNextSeparatingLevel U P.val.1 t) {C : Set (Spectral.Point d)}
    (hC : IsStrictClusterAt U P.val.1 C) : (clusterLeaves U C).Nonempty :=
  (successiveCluster_cover_and_lowest_singletons U _ (merger_height_mem_separatingLevels P)
    t ht C hC).2.1.imp fun _ hm => hm.1

-- The first edge fixes the merger. The whole chain places both endpoints in it.
private theorem exists_merger_with_child_of_chain {H : ℝ} {A B : Set (Spectral.Point d)}
    (hAB : A ≠ B) (hchain : Relation.ReflTransGen (separatingAdjacent U H) A B) :
    ∃ P : Merger U, P.val.1 = H ∧ A ∈ P.children ∧ B ∈ P.children := by
  obtain ⟨D, ⟨z, hz, he⟩, _⟩ := hchain.cases_head.resolve_left hAB
  subst H
  rcases he with he | he
  · obtain ⟨P, ⟨_, hP, hchildren⟩, _⟩ :=
      existsUnique_merger_of_edge ⟨z, A, D, he⟩ A D he
    exact ⟨P, hP, (hchildren A).mpr .refl, (hchildren B).mpr hchain⟩
  · obtain ⟨P, ⟨_, hP, hchildren⟩, _⟩ :=
      existsUnique_merger_of_edge ⟨z, D, A, he⟩ D A he
    have hDA : separatingAdjacent U (U.U z) D A := ⟨z, rfl, Or.inl he⟩
    exact ⟨P, hP, (hchildren A).mpr (.single hDA), (hchildren B).mpr (.head hDA hchain)⟩

private theorem strictCluster_subset_of_common_leaf {s t : WithTop ℝ}
    {A B : Set (Spectral.Point d)} (hA : IsStrictClusterAt U s A) (hB : IsStrictClusterAt U t B)
    (hst : s ≤ t) {m : Minimum U} (hmA : m ∈ clusterLeaves U A)
    (hmB : m ∈ clusterLeaves U B) : A ⊆ B := by
  obtain ⟨x, _, rfl⟩ := hA
  obtain ⟨y, _, rfl⟩ := hB
  rw [connectedComponentIn_eq (show m.val ∈ _ from hmA),
    connectedComponentIn_eq (show m.val ∈ _ from hmB)]
  exact connectedComponentIn_mono _ fun _ hx => hx.trans_le hst

private theorem strictCluster_eq_of_common_leaf {s : WithTop ℝ} {A B : Set (Spectral.Point d)}
    (hA : IsStrictClusterAt U s A) (hB : IsStrictClusterAt U s B) {m : Minimum U}
    (hmA : m ∈ clusterLeaves U A) (hmB : m ∈ clusterLeaves U B) : A = B :=
  Set.Subset.antisymm (strictCluster_subset_of_common_leaf hA hB le_rfl hmA hmB)
    (strictCluster_subset_of_common_leaf hB hA le_rfl hmB hmA)

private theorem mem_clusterLeaves_iff_communicationHeight_lt {H : ℝ}
    {A : Set (Spectral.Point d)} (hA : IsStrictClusterAt U H A)
    {m n : Minimum U} (hm : m ∈ clusterLeaves U A) (hmn : m ≠ n) :
    n ∈ clusterLeaves U A ↔ communicationHeight m n hmn < H := by
  obtain ⟨x, _, hAx⟩ := hA
  simp only [WithTop.coe_lt_coe] at hAx
  change m.val ∈ A at hm
  change n.val ∈ A ↔ _
  rw [hAx] at hm ⊢
  rw [connectedComponentIn_eq hm]
  exact (and_iff_right (connectedComponentIn_subset _ _ hm)).symm.trans
    ((communication_height_strict_threshold m n hmn).2.2.2.2 H)

end

/-- The leaves of a child form a singleton or the leaf set of a unique lower merger.
That merger occurs at the largest communication height between the child's leaves. -/
theorem childLeaves_singleton_or_lowerMerger {d : ℕ} {U : MorsePotential d}
    (P : Merger U) (v : Child P) :
    (∃ m, clusterLeaves U v.val = {m}) ∨ ∃ Q : Merger U,
      Q.val.1 < P.val.1 ∧ mergerLeaves Q = clusterLeaves U v.val ∧
      (∀ R : Merger U, R.val.1 < P.val.1 → mergerLeaves R = clusterLeaves U v.val → R = Q) ∧
      ∃ m ∈ clusterLeaves U v.val, ∃ n ∈ clusterLeaves U v.val, ∃ hmn : m ≠ n,
        Q.val.1 = communicationHeight m n hmn ∧
          ∀ a ∈ clusterLeaves U v.val, ∀ b ∈ clusterLeaves U v.val, ∀ hab : a ≠ b,
            communicationHeight a b hab ≤ Q.val.1 := by
  classical
  obtain ⟨p, hp⟩ := exists_nextSeparatingLevel U P.val.1
  obtain ⟨_, ⟨_, hPchildren⟩, _⟩ := existsUnique_upperCluster_of_merger P p hp
  have hv := ((hPchildren v.val).mp v.property).1
  by_cases hsingle : (clusterLeaves U v.val).Subsingleton
  · obtain ⟨m, hm⟩ := child_clusterLeaves_nonempty P hp hv
    exact Or.inl ⟨m, Set.eq_singleton_iff_unique_mem.mpr ⟨hm, fun _ hn => hsingle hn hm⟩⟩
  right
  -- Maximize over distinct ordered pairs so that the endpoints and their height stay together.
  obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hsingle
  let pairs := {p : Minimum U × Minimum U //
    p.1 ∈ clusterLeaves U v.val ∧ p.2 ∈ clusterLeaves U v.val ∧ p.1 ≠ p.2}
  let height (p : pairs) := communicationHeight p.val.1 p.val.2 p.property.2.2
  obtain ⟨⟨⟨m, n⟩, hm, hn, hmn⟩, _, hmax⟩ :=
    Set.exists_max_image (univ : Set pairs) height Set.finite_univ
      ⟨⟨(a, b), ha, hb, hab⟩, mem_univ _⟩
  let T := communicationHeight m n hmn
  have max_height (a b : Minimum U) (ha : a ∈ clusterLeaves U v.val)
      (hb : b ∈ clusterLeaves U v.val) (hab : a ≠ b) : communicationHeight a b hab ≤ T :=
    hmax ⟨(a, b), ha, hb, hab⟩ (mem_univ _)
  have hTP : T < P.val.1 := (mem_clusterLeaves_iff_communicationHeight_lt hv hm hmn).mp hn
  -- The first edge of the critical chain puts the strict cluster of m in a merger at T.
  obtain ⟨A, B, _, _, hmA, _, hAB, _, _, _, hchain, _⟩ :=
    communicationHeight_joins_at_closedLevel m n hmn
  obtain ⟨Q, hQT, hAQ, _⟩ := exists_merger_with_child_of_chain hAB hchain
  have hQP : Q.val.1 < P.val.1 := hQT.trans_lt hTP
  have hPlevel := merger_height_mem_separatingLevels P
  obtain ⟨t, ht⟩ := exists_nextSeparatingLevel U Q.val.1
  have htP := ht.2.2 _ hPlevel (WithTop.coe_lt_coe.mpr hQP)
  obtain ⟨s, rfl⟩ := WithTop.ne_top_iff_exists.mp
    (ne_top_of_le_ne_top (WithTop.coe_ne_top : (P.val.1 : WithTop ℝ) ≠ ⊤) htP)
  obtain ⟨W, ⟨hW, hQchildren⟩, _⟩ := existsUnique_upperCluster_of_merger Q s ht
  have hAW := ((hQchildren A).mp hAQ).2
  have hmW := hAW hmA
  have hWv := strictCluster_subset_of_common_leaf hW hv htP (m := m) hmW hm
  -- All leaves of v have already joined m by the next level of Q.
  have hWL : clusterLeaves U W = clusterLeaves U v.val := by
    refine Set.Subset.antisymm (fun _ hx => hWv hx) ?_
    intro k hk
    by_cases hmk : m = k
    · exact hmk ▸ hmW
    have hTs : T < s := hQT.symm.trans_lt (WithTop.coe_lt_coe.mp ht.2.1)
    have hks := max_height m k hm hk hmk |>.trans_lt hTs
    exact (mem_clusterLeaves_iff_communicationHeight_lt hW hmW hmk).mpr hks
  have hQleaves := (mergerLeaves_eq_at_nextLevel Q s ht W hW ⟨A, hAQ⟩ hAW).2.symm.trans hWL
  refine ⟨Q, hQP, hQleaves, ?_, m, hm, n, hn, hmn, hQT, ?_⟩
  · intro R _ hRleaves
    obtain ⟨r, hr⟩ := exists_nextSeparatingLevel U R.val.1
    obtain ⟨V, ⟨hV, hRchildren⟩, _⟩ := existsUnique_upperCluster_of_merger R r hr
    obtain ⟨D, hDR, hmD⟩ := hRleaves.symm ▸ hm
    have hDV := ((hRchildren D).mp hDR).2
    obtain ⟨hcompare, hVL⟩ := mergerLeaves_eq_at_nextLevel R r hr V hV ⟨D, hDR⟩ hDV
    have hnV : n ∈ clusterLeaves U V := (hVL.trans hRleaves).symm ▸ hn
    have hTR : T ≤ R.val.1 := (hcompare m hmD n hnV hmn).2.2.1
    obtain ⟨hzs, _, hendpoints, _⟩ := mergerEdge_endpoints_and_walks R
    obtain ⟨e, he⟩ := hzs
    obtain ⟨⟨i, j⟩, ⟨hij, hedge⟩, _⟩ := hendpoints ⟨e, he⟩
    obtain ⟨a, ha⟩ := child_clusterLeaves_nonempty R hr ((hRchildren i.val).mp i.property).1
    obtain ⟨b, hb⟩ := child_clusterLeaves_nonempty R hr ((hRchildren j.val).mp j.property).1
    have heR : U.U e.val = R.val.1 := height_eq_of_mem_merger_edges he
    obtain ⟨hab, hheight⟩ := communicationHeight_eq_of_separatingChain R.val.1 i.val j.val
      (fun h => hij (Subtype.ext h)) (.single ⟨e.val, heR, Or.inl hedge⟩) a b ha hb
    have haR : a ∈ mergerLeaves R := ⟨i.val, i.property, ha⟩
    have hbR : b ∈ mergerLeaves R := ⟨j.val, j.property, hb⟩
    have hRT : R.val.1 = T :=
      le_antisymm (hheight ▸ max_height a b (hRleaves ▸ haR) (hRleaves ▸ hbR) hab) hTR
    exact merger_eq_of_height_eq_of_common_leaf (hRT.trans hQT.symm) (m := m)
      (hRleaves.symm ▸ hm) (hQleaves.symm ▸ hm)
  · intro a ha b hb hab
    exact (max_height a b ha hb hab).trans_eq hQT.symm

/-- A merger either contains all minima or occupies a unique child slot above it.
The parent height is the least communication height across its leaf boundary. -/
theorem mergerLeaves_eq_univ_or_unique_parent {d : ℕ} {U : MorsePotential d}
    (Q : Merger U) :
    let parent := (fun pv : (P : Merger U) × Child P =>
      Q.val.1 < pv.1.val.1 ∧ mergerLeaves Q = clusterLeaves U pv.2.val)
    mergerLeaves Q = univ ∨ ∃ pv, parent pv ∧ (∀ rw, parent rw → rw = pv) ∧
      ∃ m ∈ mergerLeaves Q, ∃ n ∈ mergerLeaves pv.1, ∃ hmn : m ≠ n,
        n ∉ mergerLeaves Q ∧ pv.1.val.1 = communicationHeight m n hmn ∧
        ∀ a ∈ mergerLeaves Q, ∀ b : Minimum U, b ∉ mergerLeaves Q → ∀ hab : a ≠ b,
          pv.1.val.1 ≤ communicationHeight a b hab := by
  classical
  dsimp only
  by_cases hroot : mergerLeaves Q = univ
  · exact Or.inl hroot
  right
  obtain ⟨q, hq⟩ := exists_nextSeparatingLevel U Q.val.1
  obtain ⟨W, ⟨hW, hQchildren⟩, _⟩ := existsUnique_upperCluster_of_merger Q q hq
  obtain ⟨C, hC⟩ := Finset.card_pos.mp
    (lt_of_lt_of_le (by decide : 0 < 2) (mergerEdge_endpoints_and_walks Q).2.1)
  obtain ⟨a, ha⟩ := child_clusterLeaves_nonempty Q hq ((hQchildren C).mp hC).1
  have hWL := (mergerLeaves_eq_at_nextLevel Q q hq W hW ⟨C, hC⟩
    ((hQchildren C).mp hC).2).2
  have haQ : a ∈ mergerLeaves Q := ⟨C, hC, ha⟩
  obtain ⟨b, hb⟩ := (Set.ne_univ_iff_exists_notMem _).mp hroot
  let pairs := {p : Minimum U × Minimum U //
    p.1 ∈ mergerLeaves Q ∧ p.2 ∉ mergerLeaves Q}
  have distinct (p : pairs) : p.val.1 ≠ p.val.2 :=
    fun h => p.property.2 (h ▸ p.property.1)
  let height (p : pairs) := communicationHeight p.val.1 p.val.2 (distinct p)
  obtain ⟨⟨⟨m, n⟩, hm, hn⟩, _, hmin⟩ :=
    Set.exists_min_image (univ : Set pairs) height Set.finite_univ
      ⟨⟨(a, b), haQ, hb⟩, mem_univ _⟩
  have hmn : m ≠ n := fun h => hn (h ▸ hm)
  let T := communicationHeight m n hmn
  have min_height (a b : Minimum U) (ha : a ∈ mergerLeaves Q)
      (hb : b ∉ mergerLeaves Q) (hab : a ≠ b) : T ≤ communicationHeight a b hab :=
    hmin ⟨(a, b), ha, hb⟩ (mem_univ _)
  have hmW : m ∈ clusterLeaves U W := hWL.symm ▸ hm
  have hQT : Q.val.1 < T := by
    by_contra h
    -- A real intermediate level works even when the next level is infinite.
    have hTq : (T : WithTop ℝ) < q :=
      (WithTop.coe_le_coe.mpr (le_of_not_gt h)).trans_lt hq.2.1
    obtain ⟨s, hTs, hsq⟩ := WithTop.lt_iff_exists_coe_btwn.mp hTq
    obtain ⟨hmS, hnS⟩ := ((communication_height_strict_threshold m n hmn).2.2.2.2 s).mpr
      (WithTop.coe_lt_coe.mp hTs)
    let C := connectedComponentIn {x | U.U x < s} m.val
    have hC : IsStrictClusterAt U s C :=
      ⟨m.val, WithTop.coe_lt_coe.mpr hmS, by simp only [WithTop.coe_lt_coe]; rfl⟩
    have hCW := strictCluster_subset_of_common_leaf hC hW hsq.le (m := m)
      (mem_connectedComponentIn hmS) hmW
    exact hn (hWL ▸ hCW hnS)
  obtain ⟨A, B, hA, _, hmA, hnB, hAB, _, _, _, hchain, hlevel⟩ :=
    communicationHeight_joins_at_closedLevel m n hmn
  have hqT := hq.2.2 _ hlevel (WithTop.coe_lt_coe.mpr hQT)
  have hWA := strictCluster_subset_of_common_leaf hW hA hqT hmW hmA
  have hAL : clusterLeaves U A = mergerLeaves Q := by
    refine Set.Subset.antisymm ?_
      (fun k hx => hWA (show k ∈ clusterLeaves U W from hWL.symm ▸ hx))
    intro k hk
    by_contra hkQ
    have hmk : m ≠ k := fun h => hkQ (h ▸ hm)
    have hlt := (mem_clusterLeaves_iff_communicationHeight_lt hA hmA hmk).mp hk
    exact hlt.not_ge (min_height m k hm hkQ hmk)
  obtain ⟨P, hPT, hAP, hBP⟩ := exists_merger_with_child_of_chain hAB hchain
  change P.val.1 = T at hPT
  let v : Child P := ⟨A, hAP⟩
  have hnP : n ∈ mergerLeaves P := ⟨B, hBP, hnB⟩
  refine ⟨⟨P, v⟩, ⟨hQT.trans_eq hPT.symm, hAL.symm⟩, ?_,
    m, hm, n, hnP, hmn, hn, hPT, ?_⟩
  · rintro ⟨R, w⟩ ⟨_, hwL⟩
    obtain ⟨r, hr⟩ := exists_nextSeparatingLevel U R.val.1
    obtain ⟨Z, ⟨hZ, hRchildren⟩, _⟩ := existsUnique_upperCluster_of_merger R r hr
    have hw := ((hRchildren w.val).mp w.property).1
    have hmw : m ∈ clusterLeaves U w.val := hwL ▸ hm
    have hRT : R.val.1 ≤ T := by
      apply le_of_not_gt
      intro h
      exact hn (hwL.symm ▸ (mem_clusterLeaves_iff_communicationHeight_lt hw hmw hmn).mpr h)
    obtain ⟨D, hD, hDw⟩ :=
      Finset.exists_mem_ne (mergerEdge_endpoints_and_walks R).2.1 w.val
    obtain ⟨b, hbD⟩ := child_clusterLeaves_nonempty R hr ((hRchildren D).mp hD).1
    have hbQ : b ∉ mergerLeaves Q := by
      intro hbQ
      have hbw : b ∈ clusterLeaves U w.val := hwL ▸ hbQ
      exact hDw (strictCluster_eq_of_common_leaf ((hRchildren D).mp hD).1 hw hbD hbw)
    have hmb : m ≠ b := fun h => hbQ (h ▸ hm)
    have hbZ := ((hRchildren D).mp hD).2 hbD
    have hcompare := (mergerLeaves_eq_at_nextLevel R r hr Z hZ w
      ((hRchildren w.val).mp w.property).2).1 m hmw b hbZ hmb
    have hRP : R.val.1 = P.val.1 :=
      (le_antisymm hRT ((min_height m b hm hbQ hmb).trans hcompare.2.2.1)).trans hPT.symm
    have hwa : w.val = A := by
      rw [hRP, hPT] at hw
      exact strictCluster_eq_of_common_leaf hw hA hmw hmA
    have hRPeq := merger_eq_of_height_eq_of_common_leaf hRP (m := m)
      ⟨w.val, w.property, hmw⟩ ⟨A, hAP, hmA⟩
    subst R
    exact congrArg (fun w : Child P => (⟨P, w⟩ : (P : Merger U) × Child P))
      (Subtype.ext hwa)
  · intro a ha b hb hab
    exact hPT ▸ min_height a b ha hb hab

/-- With at least two minima the root covers all leaves and is strictly highest.
With one minimum there are no mergers or separating saddles. -/
theorem topMerger_and_singleLeaf {d : ℕ} (U : MorsePotential d) :
    (2 ≤ (minima U).card → (∃! P : Merger U, mergerLeaves P = univ) ∧
      ∀ P : Merger U, mergerLeaves P = univ →
        ∀ Q : Merger U, Q ≠ P → Q.val.1 < P.val.1) ∧
    ((minima U).card = 1 → IsEmpty (Merger U) ∧ IsEmpty (SeparatingSaddle U)) := by
  obtain ⟨_, hsaddles, _, realize⟩ := finite_separatingLevels_edges_mergers U
  constructor
  · intro hcard
    obtain ⟨g, _⟩ := exists_global_minimum U
    obtain ⟨n, hn, hng⟩ := (minima U).exists_mem_ne hcard g.val
    have hgn : g ≠ (⟨n, hn⟩ : Minimum U) := fun h => hng (congrArg Subtype.val h.symm)
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hlevel⟩ :=
      communicationHeight_joins_at_closedLevel g ⟨n, hn⟩ hgn
    obtain hfalse | ⟨z, hz, _⟩ := hlevel
    · exact (WithTop.coe_ne_top hfalse).elim
    let : Finite (SeparatingSaddle U) := hsaddles
    obtain ⟨s, _, hmax⟩ := Set.exists_max_image (univ : Set (SeparatingSaddle U))
      (fun z => U.U z.val) Set.finite_univ ⟨⟨z, hz⟩, mem_univ _⟩
    obtain ⟨v, w, he⟩ := s.property
    obtain ⟨P, ⟨_, hP, hchildren⟩, _⟩ := existsUnique_merger_of_edge s v w he
    have max_level {H : ℝ} (hH : (H : WithTop ℝ) ∈ separatingLevels U) : H ≤ P.val.1 := by
      obtain hfalse | ⟨z, hz, hEq⟩ := hH
      · exact (WithTop.coe_ne_top hfalse).elim
      rw [hP, WithTop.coe_eq_coe.mp hEq]
      exact hmax ⟨z, hz⟩ (mem_univ _)
    have next_top {H : ℝ} (hH : H = P.val.1) : IsNextSeparatingLevel U H ⊤ := by
      refine ⟨Or.inl rfl, WithTop.coe_lt_top _, ?_⟩
      rintro t (rfl | ⟨z, hz, rfl⟩) ht
      · exact le_rfl
      · exact ((WithTop.coe_lt_coe.mp ht).not_ge
          (hH.symm ▸ max_level (Or.inr ⟨z, hz, rfl⟩))).elim
    have hsublevel : {x : Spectral.Point d | (U.U x : WithTop ℝ) < ⊤} = univ :=
      eq_univ_of_forall fun _ => WithTop.coe_lt_top _
    have hcluster (W : Set (Spectral.Point d)) (hW : IsStrictClusterAt U ⊤ W) :
        W = univ := by
      obtain ⟨x, _, rfl⟩ := hW
      rw [hsublevel, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    have top_children (Q : Merger U) (hQ : Q.val.1 = P.val.1) (C : Set (Spectral.Point d)) :
        C ∈ Q.children ↔ IsStrictClusterAt U Q.val.1 C := by
      obtain ⟨W, ⟨hW, hCW⟩, _⟩ :=
        existsUnique_upperCluster_of_merger Q ⊤ (next_top hQ)
      simp only [hcluster W hW, subset_univ, and_true] at hCW
      exact hCW C
    have hv : v ∈ P.children := (hchildren v).mpr .refl
    have hleaves : mergerLeaves P = univ := by
      have hW : IsStrictClusterAt U ⊤ univ := by
        refine ⟨g.val, WithTop.coe_lt_top _, ?_⟩
        rw [hsublevel, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      exact (mergerLeaves_eq_at_nextLevel P ⊤ (next_top rfl) univ hW ⟨v, hv⟩
        (subset_univ v)).2.symm
    have eq_of_height (Q : Merger U) (hQ : Q.val.1 = P.val.1) : Q = P := by
      apply Subtype.ext
      refine Prod.ext hQ (Set.ext fun C => ?_)
      have hc := (top_children Q hQ C).trans (hQ ▸ (top_children P rfl C).symm)
      simpa only [Merger.children, Set.Finite.mem_toFinset] using hc
    have unique (Q : Merger U) (hQ : mergerLeaves Q = univ) : Q = P := by
      rcases (max_level (merger_height_mem_separatingLevels Q)).lt_or_eq with hlt | heq
      · -- A pair realizing the maximum height cannot lie in the leaves of a lower merger.
        obtain ⟨t, hnext⟩ := exists_nextSeparatingLevel U Q.val.1
        obtain ⟨W, ⟨hW, hCW⟩, _⟩ := existsUnique_upperCluster_of_merger Q t hnext
        obtain ⟨a, b, hab, hheight⟩ := realize P.val.1 (merger_height_mem_separatingLevels P)
        have ha : a ∈ mergerLeaves Q := hQ.symm ▸ mem_univ a
        obtain ⟨C, hC, haC⟩ := ha
        obtain ⟨hcompare, hleavesW⟩ :=
          mergerLeaves_eq_at_nextLevel Q t hnext W hW ⟨C, hC⟩ ((hCW C).mp hC).2
        have hbW : b ∈ clusterLeaves U W := (hleavesW.trans hQ).symm ▸ mem_univ b
        exact (hlt.not_ge (hheight ▸ (hcompare a haC b hbW hab).2.2.1)).elim
      · exact eq_of_height Q heq
    refine ⟨⟨P, hleaves, unique⟩, ?_⟩
    intro Q hQ R hR
    rw [unique Q hQ] at hR ⊢
    exact (max_level (merger_height_mem_separatingLevels R)).lt_of_ne
      (fun h => hR (eq_of_height R h))
  · intro hcard
    let : Subsingleton (Minimum U) := Finset.card_le_one_iff_subsingleton_coe.mp hcard.le
    have no_level (H : ℝ) (hH : (H : WithTop ℝ) ∈ separatingLevels U) : False := by
      obtain ⟨m, n, hmn, _⟩ := realize H hH
      exact hmn (Subsingleton.elim m n)
    exact ⟨⟨fun P => no_level P.val.1 (merger_height_mem_separatingLevels P)⟩,
      ⟨fun z => no_level (U.U z.val) (Or.inr ⟨z.val, z.property, rfl⟩)⟩⟩

/-- Every child is a leaf or a unique lower merger, every nonroot merger has a unique
parent slot, and the tree has a unique root unless there is only one minimum. -/
theorem mergerTree_nesting {d : ℕ} (U : MorsePotential d) :
    (∀ (P : Merger U) (v : Child P),
      (∃ m, clusterLeaves U v.val = {m}) ∨ ∃! Q : Merger U,
        Q.val.1 < P.val.1 ∧ mergerLeaves Q = clusterLeaves U v.val) ∧
    (∀ Q : Merger U, mergerLeaves Q = univ ∨ ∃! pv : (P : Merger U) × Child P,
      Q.val.1 < pv.1.val.1 ∧ mergerLeaves Q = clusterLeaves U pv.2.val) ∧
    (2 ≤ (minima U).card → ∃! P : Merger U, mergerLeaves P = univ) ∧
    ((minima U).card = 1 → IsEmpty (Merger U)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P v
    rcases childLeaves_singleton_or_lowerMerger P v with
      hsingle | ⟨Q, hlt, hleaves, hunique, _⟩
    · exact Or.inl hsingle
    · exact Or.inr ⟨Q, ⟨hlt, hleaves⟩, fun R hR => hunique R hR.1 hR.2⟩
  · intro Q
    rcases mergerLeaves_eq_univ_or_unique_parent Q with
      hroot | ⟨pv, hparent, hunique, _⟩
    · exact Or.inl hroot
    · exact Or.inr ⟨pv, hparent, hunique⟩
  · intro hcard
    exact ((topMerger_and_singleLeaf U).1 hcard).1
  · intro hcard
    exact ((topMerger_and_singleLeaf U).2 hcard).1

/-- The decreasing separating levels describe the merger tree, its upper clusters, and
the adjacency of distinct strict clusters. -/
theorem strictSublevel_mergers {d : ℕ} (U : MorsePotential d) :
    ∃ hs : List ℝ, hs.Pairwise (· > ·) ∧
      separatingLevels U = {t | t ∈ (⊤ :: hs.map fun H => (H : WithTop ℝ))} ∧
      (∀ (P : Merger U) (v : Child P),
        (∃ m, clusterLeaves U v.val = {m}) ∨ ∃! Q : Merger U,
          Q.val.1 < P.val.1 ∧ mergerLeaves Q = clusterLeaves U v.val) ∧
      (∀ Q : Merger U, mergerLeaves Q = univ ∨ ∃! pv : (P : Merger U) × Child P,
        Q.val.1 < pv.1.val.1 ∧ mergerLeaves Q = clusterLeaves U pv.2.val) ∧
      (2 ≤ (minima U).card → ∃! P : Merger U, mergerLeaves P = univ) ∧
      ((minima U).card = 1 → IsEmpty (Merger U)) ∧
      (∀ (P : Merger U) t, IsNextSeparatingLevel U P.val.1 t →
        ∃! W : Set (Spectral.Point d), IsStrictClusterAt U t W ∧
          ∀ v, v ∈ P.children ↔ IsStrictClusterAt U P.val.1 v ∧ v ⊆ W) ∧
      ∀ (H : ℝ) (v w : Set (Spectral.Point d)), IsStrictClusterAt U H v →
        IsStrictClusterAt U H w → v ≠ w →
        ((closure v ∩ closure w).Nonempty ↔ separatingAdjacent U H v w) := by
  have hfinite : {H : ℝ | (H : WithTop ℝ) ∈ separatingLevels U}.Finite :=
    (finite_separatingLevels_edges_mergers U).1.preimage WithTop.coe_injective.injOn
  obtain ⟨hlower, hparent, hroot, hsingle⟩ := mergerTree_nesting U
  refine ⟨hfinite.toFinset.sort (· ≥ ·), hfinite.toFinset.sortedGT_sort.pairwise, ?_,
    hlower, hparent, hroot, hsingle, existsUnique_upperCluster_of_merger, ?_⟩
  · ext t
    induction t using WithTop.recTopCoe with
    | top => exact iff_of_true (Or.inl rfl) (List.mem_cons_self ..)
    | coe H =>
      simp only [mem_ofPred_eq, List.mem_cons, WithTop.coe_ne_top, false_or, List.map_id']
      change (H : WithTop ℝ) ∈ separatingLevels U ↔
        (H : WithTop ℝ) ∈
          (hfinite.toFinset.sort (· ≥ ·)).flatMap (fun h : ℝ => [(h : WithTop ℝ)])
      rw [← List.map_eq_flatMap, List.mem_map_of_injective WithTop.coe_injective,
        Finset.mem_sort, Set.Finite.mem_toFinset]
      rfl
  · intro H v w hv hw hvw
    exact exists_congr fun z => mem_closure_inter_iff_separatingEdge U H v w hv hw hvw z

end EyringKramer.Multiwell.Hierarchy

end
