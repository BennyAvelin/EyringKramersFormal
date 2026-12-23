/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EyringKramer.Multiwell.Hierarchy.Geometry.CriticalPassage
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.SaddleSideIncidence
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels
import EyringKramer.Multiwell.Geometry.Sublevels

/-! # Leaves and successive levels of the merger hierarchy -/

set_option autoImplicit false

@[expose] public noncomputable section

open Set

namespace EyringKramer.Multiwell.Hierarchy

variable {d : ℕ} {U : MorsePotential d}

/-- The next designated level above a finite height. -/
def IsNextSeparatingLevel (U : MorsePotential d) (H : ℝ) (t : WithTop ℝ) : Prop :=
  t ∈ separatingLevels U ∧ (H : WithTop ℝ) < t ∧
    ∀ s ∈ separatingLevels U, (H : WithTop ℝ) < s → t ≤ s

/-- The original minimum indices in a cluster. -/
def clusterLeaves (U : MorsePotential d) (v : Set (Spectral.Point d)) : Set (Minimum U) :=
  {m | m.val ∈ v}

/-- All original minima belonging to the children of a merger. -/
def mergerLeaves (P : Merger U) : Set (Minimum U) :=
  {m | ∃ v ∈ P.children, m.val ∈ v}

/-- A step between two children using a specific edge of the merger. -/
def mergerEdgeJoins (P : Merger U) (v w : Child P) : Prop :=
  ∃ z : MergerEdge P,
    SeparatingEdge U z.val.val v.val w.val ∨ SeparatingEdge U z.val.val w.val v.val

private theorem strictClusterAt_eq_connectedComponentIn {s : WithTop ℝ}
    {C : Set (Spectral.Point d)} (hC : IsStrictClusterAt U s C)
    {x : Spectral.Point d} (hx : x ∈ C) :
    C = connectedComponentIn {y | (U.U y : WithTop ℝ) < s} x := by
  obtain ⟨y, _, hCy⟩ := hC
  exact hCy.trans (connectedComponentIn_eq (hCy ▸ hx))

private theorem separatingAdjacent_strict_endpoints {H : ℝ} {a b : Set (Spectral.Point d)}
    (hab : separatingAdjacent U H a b) :
    IsStrictClusterAt U H a ∧ IsStrictClusterAt U H b ∧ a ≠ b := by
  obtain ⟨z, hz, he⟩ := hab
  have endpoints {s t : Set (Spectral.Point d)} (hst : SeparatingEdge U z s t) :
      IsStrictClusterAt U H s ∧ IsStrictClusterAt U H t ∧ s ≠ t := by
    obtain ⟨_, _, hne, hs, ht, _⟩ := hst
    exact ⟨by simpa only [IsStrictClusterAt, WithTop.coe_lt_coe, mem_ofPred_eq, hz] using hs,
      by simpa only [IsStrictClusterAt, WithTop.coe_lt_coe, mem_ofPred_eq, hz] using ht, hne⟩
  rcases he with hab | hba
  · exact endpoints hab
  · obtain ⟨hb, ha, hne⟩ := endpoints hba
    exact ⟨ha, hb, hne.symm⟩

/-- Distinct strict components joined by a separating chain communicate at its height. -/
theorem communicationHeight_eq_of_separatingChain {d : ℕ} {U : MorsePotential d}
    (H : ℝ) (v w : Set (Spectral.Point d)) (hvw : v ≠ w)
    (hchain : Relation.ReflTransGen (separatingAdjacent U H) v w)
    (m n : Minimum U) (hm : m.val ∈ v) (hn : n.val ∈ w) :
    ∃ hmn : m ≠ n, communicationHeight m n hmn = H := by
  let V : Set (Spectral.Point d) := {x | U.U x < H}
  have adjacent {a b : Set (Spectral.Point d)} (hab : separatingAdjacent U H a b) :
      IsStrictClusterAt U H a ∧ IsStrictClusterAt U H b ∧
        (closure a ∩ closure b).Nonempty := by
    obtain ⟨ha, hb, hne⟩ := separatingAdjacent_strict_endpoints hab
    obtain ⟨z, hz, he⟩ := hab
    have hzab := (mem_closure_inter_iff_separatingEdge U H a b ha hb hne z).mpr ⟨hz, he⟩
    exact ⟨ha, hb, z, hzab⟩
  obtain ⟨_, hvEdge, _⟩ := hchain.cases_head.resolve_left hvw
  obtain ⟨_, _, hwEdge⟩ := hchain.cases_tail.resolve_left hvw.symm
  have hv := (adjacent hvEdge).1
  have hw := (adjacent hwEdge).2.1
  have component {s : Set (Spectral.Point d)} (hs : IsStrictClusterAt U H s) :
      ∃ x ∈ V, s = connectedComponentIn V x := by
    simpa only [IsStrictClusterAt, WithTop.coe_lt_coe, mem_ofPred_eq, V] using hs
  have atMember {s : Set (Spectral.Point d)} (hs : IsStrictClusterAt U H s)
      {x : Spectral.Point d} (hx : x ∈ s) : s = connectedComponentIn V x := by
    simpa only [V, WithTop.coe_lt_coe] using strictClusterAt_eq_connectedComponentIn hs hx
  have hvm := atMember hv hm
  have hwn := atMember hw hn
  have hnv : n.val ∉ v := fun h =>
    hvw (hvm.trans ((connectedComponentIn_eq (hvm ▸ h)).trans hwn.symm))
  have hmn : m ≠ n := fun h => hnv (h ▸ hm)
  have threshold := (communication_height_strict_threshold m n hmn).2.2.2.2
  have hlower : H ≤ communicationHeight m n hmn :=
    le_of_not_gt fun h => hnv (hvm.symm ▸ ((threshold H).mpr h).2)
  refine ⟨hmn, le_antisymm ?_ hlower⟩
  apply le_of_forall_gt
  intro t ht
  let W : Set (Spectral.Point d) := {x | U.U x < t}
  have closureData {s : Set (Spectral.Point d)} (hs : IsStrictClusterAt U H s) :
      IsPreconnected (closure s) ∧ closure s ⊆ W := by
    obtain ⟨x, _, rfl⟩ := component hs
    refine ⟨isPreconnected_connectedComponentIn.closure, ?_⟩
    have hbound : closure (connectedComponentIn V x) ⊆ {y | U.U y ≤ H} :=
      closure_minimal (fun y hy => (show U.U y < H from connectedComponentIn_subset V x hy).le)
        (isClosed_le U.smooth.continuous continuous_const)
    exact fun y hy => (show U.U y ≤ H from hbound hy).trans_lt ht
  have start := closureData hv
  have hmClosure : m.val ∈ closure v := subset_closure hm
  have along {s : Set (Spectral.Point d)}
      (hs : Relation.ReflTransGen (separatingAdjacent U H) v s) :
      closure s ⊆ connectedComponentIn W m.val := by
    induction hs with
    | refl => exact start.1.subset_connectedComponentIn hmClosure start.2
    | @tail a b _ hab ih =>
      obtain ⟨_, hb, z, hza, hzb⟩ := adjacent hab
      have hdata := closureData hb
      rw [connectedComponentIn_eq (ih hza)]
      exact hdata.1.subset_connectedComponentIn hzb hdata.2
  exact (threshold t).mp ⟨start.2 hmClosure, along hchain (subset_closure hn)⟩

/-- Each separating edge determines its unique merger and its reachable children. -/
theorem existsUnique_merger_of_edge {d : ℕ} {U : MorsePotential d}
    (z : SeparatingSaddle U) (v w : Set (Spectral.Point d))
    (hz : SeparatingEdge U z.val v w) :
    ∃! P : Merger U, z ∈ P.edges ∧ P.val.1 = U.U z.val ∧
      ∀ x, x ∈ P.children ↔
        Relation.ReflTransGen (separatingAdjacent U (U.U z.val)) v x := by
  classical
  let reachable := {x | Relation.ReflTransGen (separatingAdjacent U (U.U z.val)) v x}
  let P : Merger U := ⟨(U.U z.val, reachable),
    v, ⟨w, z.val, rfl, Or.inl hz⟩, rfl⟩
  have hchildren (x : Set (Spectral.Point d)) :
      x ∈ P.children ↔ Relation.ReflTransGen (separatingAdjacent U (U.U z.val)) v x := by
    simp only [Merger.children, Set.Finite.mem_toFinset, P, reachable, Set.mem_ofPred_eq]
  refine ⟨P, ⟨?_, rfl, hchildren⟩, ?_⟩
  · change z ∈ Set.Finite.toFinset _
    rw [Set.Finite.mem_toFinset]
    exact ⟨rfl, v, w, hz, Or.inl Relation.ReflTransGen.refl⟩
  · rintro Q ⟨_, hheight, hQchildren⟩
    apply Subtype.ext
    refine Prod.ext hheight ?_
    apply Set.ext
    intro x
    change x ∈ Q.val.2 ↔
      Relation.ReflTransGen (separatingAdjacent U (U.U z.val)) v x
    have hx := hQchildren x
    simpa only [Merger.children, Set.Finite.mem_toFinset] using hx

/-- The children of a merger are exactly the clusters reachable from any child. -/
theorem mem_merger_children_iff_reachable (P : Merger U) (v : Child P)
    (w : Set (Spectral.Point d)) :
    w ∈ P.children ↔ Relation.ReflTransGen (separatingAdjacent U P.val.1) v.val w := by
  obtain ⟨root, _, hroot⟩ := P.property
  change P.val.2 = {w | Relation.ReflTransGen (separatingAdjacent U P.val.1) root w}
    at hroot
  have children (x : Set (Spectral.Point d)) :
      x ∈ P.children ↔ Relation.ReflTransGen (separatingAdjacent U P.val.1) root x := by
    simp only [Merger.children, Set.Finite.mem_toFinset, hroot, Set.mem_ofPred_eq]
  let : Std.Symm (separatingAdjacent U P.val.1) :=
    ⟨fun _ _ ⟨z, hz, he⟩ => ⟨z, hz, he.symm⟩⟩
  have hv := (children v.val).mp v.property
  exact ⟨fun hw => (symm hv).trans ((children w).mp hw),
    fun hw => (children w).mpr (hv.trans hw)⟩

/-- Every merger has distinct edge endpoints and walks retaining the actual saddle indices. -/
theorem mergerEdge_endpoints_and_walks {d : ℕ} {U : MorsePotential d} (P : Merger U) :
    P.edges.Nonempty ∧ 2 ≤ P.children.card ∧
      (∀ z : MergerEdge P, ∃! e : Child P × Child P,
        e.1 ≠ e.2 ∧ SeparatingEdge U z.val.val e.1.val e.2.val) ∧
      ∀ v w : Child P, Relation.ReflTransGen (mergerEdgeJoins P) v w := by
  classical
  obtain ⟨root, ⟨next, hnext⟩, hcomponent⟩ := P.property
  change P.val.2 = {w | Relation.ReflTransGen (separatingAdjacent U P.val.1) root w}
    at hcomponent
  have hroot : root ∈ P.children := by
    simp only [Merger.children, Set.Finite.mem_toFinset, hcomponent, Set.mem_ofPred_eq]
    exact .refl
  have step {v w : Set (Spectral.Point d)} (hv : v ∈ P.children)
      (h : separatingAdjacent U P.val.1 v w) : w ∈ P.children :=
    (mem_merger_children_iff_reachable P ⟨v, hv⟩ w).mpr (.single h)
  have edge {v w : Set (Spectral.Point d)} (hv : v ∈ P.children)
      (h : separatingAdjacent U P.val.1 v w) :
      ∃ z : MergerEdge P, SeparatingEdge U z.val.val v w ∨
        SeparatingEdge U z.val.val w v := by
    obtain ⟨z, hz, he⟩ := h
    have hs : IsSeparatingSaddle U z := by
      rcases he with he | he
      · exact ⟨v, w, he⟩
      · exact ⟨w, v, he⟩
    have hzP : (⟨z, hs⟩ : SeparatingSaddle U) ∈ P.edges := by
      change (⟨z, hs⟩ : SeparatingSaddle U) ∈ Set.Finite.toFinset _
      rw [Set.Finite.mem_toFinset]
      have hvP : v ∈ P.val.2 := by
        simpa only [Merger.children, Set.Finite.mem_toFinset] using hv
      refine ⟨hz, ?_⟩
      rcases he with he | he
      · exact ⟨v, w, he, Or.inl hvP⟩
      · exact ⟨w, v, he, Or.inr hvP⟩
    exact ⟨⟨⟨z, hs⟩, hzP⟩, he⟩
  have hnonempty : P.edges.Nonempty := by
    obtain ⟨z, _⟩ := edge hroot hnext
    exact ⟨z.val, z.property⟩
  have endpoints (z : MergerEdge P) : ∃! e : Child P × Child P,
      e.1 ≠ e.2 ∧ SeparatingEdge U z.val.val e.1.val e.2.val := by
    have hz := z.property
    change z.val ∈ Set.Finite.toFinset _ at hz
    rw [Set.Finite.mem_toFinset] at hz
    obtain ⟨hz, v, w, he, hvw⟩ := hz
    have hadj : separatingAdjacent U P.val.1 v w := ⟨z.val.val, hz, Or.inl he⟩
    have hvw' : v ∈ P.children ∧ w ∈ P.children := by
      have hm : v ∈ P.children ∨ w ∈ P.children := by
        simpa only [Merger.children, Set.Finite.mem_toFinset] using hvw
      rcases hm with hv | hw
      · exact ⟨hv, step hv hadj⟩
      · exact ⟨step hw ⟨z.val.val, hz, Or.inr he⟩, hw⟩
    let tail : Child P := ⟨v, hvw'.1⟩
    let head : Child P := ⟨w, hvw'.2⟩
    have hne : tail ≠ head := by
      intro h
      exact he.choose_spec.2.1 (congrArg Subtype.val h)
    refine ⟨(tail, head), ⟨hne, he⟩, ?_⟩
    intro e he'
    obtain ⟨_, _, _, vneg, vpos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hedge, _⟩ :=
      saddleSideIncidence U (separatingSaddlePoint z.val)
    have hcanonical := (hedge v w).mp he
    have hother := (hedge e.1.val e.2.val).mp he'.2
    exact Prod.ext (Subtype.ext (hother.1.trans hcanonical.1.symm))
      (Subtype.ext (hother.2.1.trans hcanonical.2.1.symm))
  refine ⟨hnonempty, ?_, endpoints, ?_⟩
  · obtain ⟨z, hz⟩ := hnonempty
    obtain ⟨e, he, _⟩ := endpoints ⟨z, hz⟩
    exact Finset.one_lt_card.mpr ⟨e.1.val, e.1.property, e.2.val, e.2.property,
      fun h => he.1 (Subtype.ext h)⟩
  · intro v w
    have hpath := (mem_merger_children_iff_reachable P v w.val).mp w.property
    suffices lift : ∀ hmem : w.val ∈ P.children,
        Relation.ReflTransGen (mergerEdgeJoins P) v ⟨w.val, hmem⟩ from lift w.property
    generalize hb : w.val = b at hpath ⊢
    clear hb w
    induction hpath with
    | refl => exact fun _ => .refl
    | @tail b c hpath hbc ih =>
      intro hc
      have hb : b ∈ P.children := (mem_merger_children_iff_reachable P v b).mpr hpath
      obtain ⟨z, hz⟩ := edge hb hbc
      exact (ih hb).tail ⟨z, hz⟩

/-- A saddle on a merger edge has the height of that merger. -/
theorem height_eq_of_mem_merger_edges {P : Merger U} {z : SeparatingSaddle U}
    (hz : z ∈ P.edges) : U.U z.val = P.val.1 := by
  change z ∈ Set.Finite.toFinset _ at hz
  rw [Set.Finite.mem_toFinset] at hz
  exact hz.1

/-- A separating saddle belongs to at most one merger. -/
theorem merger_eq_of_shared_edge (P Q : Merger U) (z : SeparatingSaddle U)
    (hzP : z ∈ P.edges) (hzQ : z ∈ Q.edges) : P = Q := by
  obtain ⟨e, he, _⟩ := (mergerEdge_endpoints_and_walks P).2.2.1 ⟨z, hzP⟩
  obtain ⟨f, hf, _⟩ := (mergerEdge_endpoints_and_walks Q).2.2.1 ⟨z, hzQ⟩
  obtain ⟨_, _, _, vneg, vpos, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hedge, _⟩ :=
    saddleSideIncidence U (separatingSaddlePoint z)
  have htail : e.1.val = f.1.val :=
    ((hedge e.1.val e.2.val).mp he.2).1.trans
      ((hedge f.1.val f.2.val).mp hf.2).1.symm
  have hP := height_eq_of_mem_merger_edges hzP
  have hQ := height_eq_of_mem_merger_edges hzQ
  apply (existsUnique_merger_of_edge z e.1.val e.2.val he.2).unique
  · refine ⟨hzP, hP.symm, fun x => ?_⟩
    rw [hP]
    exact mem_merger_children_iff_reachable P e.1 x
  · refine ⟨hzQ, hQ.symm, fun x => ?_⟩
    rw [hQ, htail]
    exact mem_merger_children_iff_reachable Q f.1 x

/-- Separating heights are realized by distinct minima, and the height, saddle, and merger
carriers are finite. -/
theorem finite_separatingLevels_edges_mergers {d : ℕ} (U : MorsePotential d) :
    (separatingLevels U).Finite ∧ Finite (SeparatingSaddle U) ∧ Finite (Merger U) ∧
      ∀ H : ℝ, (H : WithTop ℝ) ∈ separatingLevels U →
        ∃ (m n : Minimum U) (hmn : m ≠ n), communicationHeight m n hmn = H := by
  classical
  have realize (H : ℝ) (hH : (H : WithTop ℝ) ∈ separatingLevels U) :
      ∃ (m n : Minimum U) (hmn : m ≠ n), communicationHeight m n hmn = H := by
    obtain htop | ⟨z, hz, hheight⟩ := hH
    · exact (WithTop.coe_ne_top htop).elim
    have hheight : H = U.U z := WithTop.coe_injective hheight
    subst H
    obtain ⟨v, w, he⟩ := hz
    have ⟨_, _, hne, ⟨x, hx, hv⟩, ⟨y, hy, hw⟩, _⟩ := he
    obtain ⟨m, hm, _⟩ := ((strict_sublevel_components U (U.U z)).1 x hx).2.2.2
    obtain ⟨n, hn, _⟩ := ((strict_sublevel_components U (U.U z)).1 y hy).2.2.2
    obtain ⟨hmn, hmnHeight⟩ := communicationHeight_eq_of_separatingChain (U.U z) v w hne
      (.single ⟨z, rfl, Or.inl he⟩) m n (hv.symm ▸ hm) (hw.symm ▸ hn)
    exact ⟨m, n, hmn, hmnHeight⟩
  let pairs := {p : Minimum U × Minimum U // p.1 ≠ p.2}
  let height : pairs → ℝ := fun p => communicationHeight p.val.1 p.val.2 p.property
  have hheights : (Set.range height).Finite := Set.finite_range height
  have saddleHeight (z : SeparatingSaddle U) : U.U z.val ∈ Set.range height := by
    obtain ⟨m, n, hmn, hheight⟩ := realize (U.U z.val) (Or.inr ⟨z.val, z.property, rfl⟩)
    exact ⟨⟨(m, n), hmn⟩, hheight⟩
  have hlevels : (separatingLevels U).Finite := by
    apply ((hheights.image fun H : ℝ => (H : WithTop ℝ)).insert ⊤).subset
    rintro t (rfl | ⟨z, hz, rfl⟩)
    · exact Set.mem_insert ⊤ _
    · exact Set.mem_insert_of_mem _ ⟨U.U z, saddleHeight ⟨z, hz⟩, rfl⟩
  obtain ⟨B, hB⟩ := hheights.bddAbove
  have hsaddles : {z | IsSeparatingSaddle U z}.Finite := by
    apply (Geometry.finite_critical_sublevel U B).subset
    intro z hz
    exact ⟨(separatingSaddlePoint ⟨z, hz⟩).property.1, hB (saddleHeight ⟨z, hz⟩)⟩
  let : Finite (SeparatingSaddle U) := hsaddles.to_subtype
  let edge : Merger U → SeparatingSaddle U := fun P =>
    (mergerEdge_endpoints_and_walks P).1.choose
  have hedge (P : Merger U) : edge P ∈ P.edges :=
    (mergerEdge_endpoints_and_walks P).1.choose_spec
  have hinj : Function.Injective edge := fun P Q h =>
    merger_eq_of_shared_edge P Q (edge P) (hedge P) (h ▸ hedge Q)
  exact ⟨hlevels, inferInstance, Finite.of_injective edge hinj, realize⟩

/-- The height of every merger is a separating level. -/
theorem merger_height_mem_separatingLevels (Q : Merger U) :
    (Q.val.1 : WithTop ℝ) ∈ separatingLevels U := by
  obtain ⟨v, ⟨w, z, hz, he⟩, _⟩ := Q.property
  have hs : IsSeparatingSaddle U z :=
    he.elim (fun h => ⟨v, w, h⟩) (fun h => ⟨w, v, h⟩)
  exact Or.inr ⟨z, hs, WithTop.coe_eq_coe.mpr hz.symm⟩

/-- Every finite height has a next separating level. -/
theorem exists_nextSeparatingLevel (U : MorsePotential d) (H : ℝ) :
    ∃ t, IsNextSeparatingLevel U H t := by
  classical
  let hf := (finite_separatingLevels_edges_mergers U).1
  obtain ⟨t, ht, hlt, hmin⟩ := Finset.exists_next_right
    (s := hf.toFinset) (x := (H : WithTop ℝ))
    ⟨⊤, hf.mem_toFinset.mpr (Or.inl rfl), WithTop.coe_lt_top _⟩
  exact ⟨t, hf.mem_toFinset.mp ht, hlt, fun s hs => hmin s (hf.mem_toFinset.mpr hs)⟩

/-- Every child of a merger is a strict sublevel component at its height. -/
theorem merger_child_isStrictClusterAt (P : Merger U) (v : Child P) :
    IsStrictClusterAt U P.val.1 v.val := by
  obtain ⟨hnonempty, _, endpoints, walks⟩ := mergerEdge_endpoints_and_walks P
  obtain ⟨z, hz⟩ := hnonempty
  obtain ⟨e, he, _⟩ := endpoints ⟨z, hz⟩
  rcases (walks e.1 v).cases_tail with heq | ⟨_, _, edge, hEdge⟩
  · have hadj : separatingAdjacent U P.val.1 e.1.val e.2.val :=
      ⟨z.val, height_eq_of_mem_merger_edges hz, Or.inl he.2⟩
    exact heq.symm ▸ (separatingAdjacent_strict_endpoints hadj).1
  · exact (separatingAdjacent_strict_endpoints
      ⟨edge.val.val, height_eq_of_mem_merger_edges edge.val_mem_edges, hEdge⟩).2.1

/-- Recenter a merger child at any point in that child. -/
theorem child_eq_connectedComponentIn {P : Merger U} (v : Child P)
    {x : Spectral.Point d} (hx : x ∈ v.val) :
    v.val = connectedComponentIn {y | U.U y < P.val.1} x := by
  simpa only [WithTop.coe_lt_coe] using
    strictClusterAt_eq_connectedComponentIn (merger_child_isStrictClusterAt P v) hx

/-- Two mergers at the same height that share a child are equal. -/
theorem merger_eq_of_common_child {P Q : Merger U}
    (hH : P.val.1 = Q.val.1) {v : Child P} {w : Child Q} (hvw : v.val = w.val) : P = Q := by
  apply Subtype.ext
  refine Prod.ext hH (Set.ext fun a => ?_)
  have hp := mem_merger_children_iff_reachable P v a
  have hq := mem_merger_children_iff_reachable Q w a
  rw [← hH, ← hvw] at hq
  simpa only [Merger.children, Set.Finite.mem_toFinset] using hp.trans hq.symm

/-- Two mergers at the same height that share a leaf are equal. -/
theorem merger_eq_of_height_eq_of_common_leaf {P Q : Merger U}
    (hPQ : P.val.1 = Q.val.1) {m : Minimum U} (hmP : m ∈ mergerLeaves P)
    (hmQ : m ∈ mergerLeaves Q) : P = Q := by
  obtain ⟨v, hv, hmv⟩ := hmP
  obtain ⟨w, hw, hmw⟩ := hmQ
  have hP := child_eq_connectedComponentIn (P := P) ⟨v, hv⟩ hmv
  have hQ := child_eq_connectedComponentIn (P := Q) ⟨w, hw⟩ hmw
  rw [← hPQ] at hQ
  exact merger_eq_of_common_child hPQ (v := ⟨v, hv⟩) (w := ⟨w, hw⟩) (hP.trans hQ.symm)

private theorem strictClusterAt_exists_minimum {H : ℝ} {C : Set (Spectral.Point d)}
    (hC : IsStrictClusterAt U H C) : ∃ m : Minimum U, m.val ∈ C := by
  obtain ⟨x, hx, hCx⟩ := hC
  simp only [WithTop.coe_lt_coe] at hCx
  obtain ⟨m, hm, _⟩ :=
    ((strict_sublevel_components U H).1 x (WithTop.coe_lt_coe.mp hx)).2.2.2
  exact ⟨m, hCx.symm ▸ hm⟩

/-- The strict cluster at the next separating level has exactly the merger's leaves. -/
theorem mergerLeaves_eq_at_nextLevel {d : ℕ} {U : MorsePotential d}
    (P : Merger U) (t : WithTop ℝ) (ht : IsNextSeparatingLevel U P.val.1 t)
    (W : Set (Spectral.Point d)) (hW : IsStrictClusterAt U t W)
    (v : Child P) (hv : v.val ⊆ W) :
    (∀ m ∈ clusterLeaves U v.val, ∀ n ∈ clusterLeaves U W, ∀ hmn : m ≠ n,
      U.U m.val < communicationHeight m n hmn ∧ U.U n.val < communicationHeight m n hmn ∧
      communicationHeight m n hmn ≤ P.val.1 ∧ (communicationHeight m n hmn : WithTop ℝ) < t) ∧
    clusterLeaves U W = mergerLeaves P := by
  let S (s : WithTop ℝ) : Set (Spectral.Point d) := {x | (U.U x : WithTop ℝ) < s}
  have threshold (m n : Minimum U) (hmn : m ≠ n) (s : WithTop ℝ) :
      (m.val ∈ S s ∧ n.val ∈ connectedComponentIn (S s) m.val) ↔
        (communicationHeight m n hmn : WithTop ℝ) < s := by
    cases s with
    | top =>
      have htop : S ⊤ = univ := Set.eq_univ_of_forall fun _ => WithTop.coe_lt_top _
      simp only [htop, mem_univ, connectedComponentIn_univ,
        PreconnectedSpace.connectedComponent_eq_univ,
        WithTop.coe_lt_top, and_self]
    | coe s =>
      simp only [S, WithTop.coe_lt_coe]
      exact (communication_height_strict_threshold m n hmn).2.2.2.2 s
  have hvStrict := merger_child_isStrictClusterAt P v
  have compare (m : Minimum U) (hm : m ∈ clusterLeaves U v.val)
      (n : Minimum U) (hn : n ∈ clusterLeaves U W) (hmn : m ≠ n) :
      U.U m.val < communicationHeight m n hmn ∧ U.U n.val < communicationHeight m n hmn ∧
      communicationHeight m n hmn ≤ P.val.1 ∧ (communicationHeight m n hmn : WithTop ℝ) < t := by
    have hmW : m.val ∈ W := hv hm
    have hWm := strictClusterAt_eq_connectedComponentIn hW hmW
    have hlt := (threshold m n hmn t).mp
      ⟨connectedComponentIn_subset _ _ (hWm ▸ hmW), hWm ▸ hn⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hlevel⟩ :=
      communicationHeight_joins_at_closedLevel m n hmn
    have hle : communicationHeight m n hmn ≤ P.val.1 :=
      le_of_not_gt fun h => hlt.not_ge (ht.2.2 _ hlevel (WithTop.coe_lt_coe.mpr h))
    obtain ⟨_, _, hmHeight, hnHeight, _⟩ := communication_height_strict_threshold m n hmn
    exact ⟨hmHeight, hnHeight, hle, hlt⟩
  refine ⟨compare, ?_⟩
  obtain ⟨m, hmv⟩ := strictClusterAt_exists_minimum hvStrict
  have hvm := strictClusterAt_eq_connectedComponentIn hvStrict hmv
  have hWm := strictClusterAt_eq_connectedComponentIn hW (hv hmv)
  apply Set.Subset.antisymm
  · intro n hn
    by_cases hmn : m = n
    · exact ⟨v.val, v.property, hmn ▸ hmv⟩
    have hle := (compare m hmv n hn hmn).2.2.1
    rcases hle.lt_or_eq with hlt | heq
    · have hnv := ((threshold m n hmn P.val.1).mpr (WithTop.coe_lt_coe.mpr hlt)).2
      exact ⟨v.val, v.property, hvm.symm ▸ hnv⟩
    · obtain ⟨a, b, ha, _, hma, hnb, _, _, _, _, hchain, _⟩ :=
        communicationHeight_joins_at_closedLevel m n hmn
      rw [heq] at ha hchain
      have hav := (strictClusterAt_eq_connectedComponentIn ha hma).trans hvm.symm
      exact ⟨b, (mem_merger_children_iff_reachable P v b).mpr (hav ▸ hchain), hnb⟩
  · rintro n ⟨w, hw, hnw⟩
    by_cases hvw : v.val = w
    · exact hv (hvw.symm ▸ hnw)
    have hchain := (mem_merger_children_iff_reachable P v w).mp hw
    obtain ⟨hmn, heq⟩ :=
      communicationHeight_eq_of_separatingChain P.val.1 v.val w hvw hchain m n hmv hnw
    have hlt : (communicationHeight m n hmn : WithTop ℝ) < t := heq.symm ▸ ht.2.1
    exact hWm.symm ▸ ((threshold m n hmn t).mpr hlt).2

/-- The upper cluster of a merger has exactly its children as lower components. -/
theorem existsUnique_upperCluster_of_merger {d : ℕ} {U : MorsePotential d}
    (P : Merger U) (t : WithTop ℝ) (ht : IsNextSeparatingLevel U P.val.1 t) :
    ∃! W : Set (Spectral.Point d), IsStrictClusterAt U t W ∧
      ∀ v, v ∈ P.children ↔ IsStrictClusterAt U P.val.1 v ∧ v ⊆ W := by
  classical
  let S (s : WithTop ℝ) : Set (Spectral.Point d) := {x | (U.U x : WithTop ℝ) < s}
  have mono : S P.val.1 ⊆ S t := fun _ hx => hx.trans ht.2.1
  obtain ⟨v, hv⟩ := Finset.card_pos.mp
    (lt_of_lt_of_le (by decide : 0 < 2) (mergerEdge_endpoints_and_walks P).2.1)
  have hvStrict : IsStrictClusterAt U P.val.1 v :=
    merger_child_isStrictClusterAt P ⟨v, hv⟩
  obtain ⟨x, hx, hvx⟩ := hvStrict
  let W := connectedComponentIn (S t) x
  have hW : IsStrictClusterAt U t W := ⟨x, mono hx, rfl⟩
  have hvW : v ⊆ W := by
    rw [hvx]
    exact connectedComponentIn_mono x mono
  have hleaves := (mergerLeaves_eq_at_nextLevel P t ht W hW ⟨v, hv⟩ hvW).2
  refine ⟨W, ⟨hW, ?_⟩, ?_⟩
  · intro C
    constructor
    · intro hC
      have hstrict : IsStrictClusterAt U P.val.1 C :=
        merger_child_isStrictClusterAt P ⟨C, hC⟩
      obtain ⟨m, hm⟩ := strictClusterAt_exists_minimum hstrict
      have hmW : m.val ∈ W := by
        change m ∈ clusterLeaves U W
        rw [hleaves]
        exact ⟨C, hC, hm⟩
      refine ⟨hstrict, ?_⟩
      rw [strictClusterAt_eq_connectedComponentIn hstrict hm,
        strictClusterAt_eq_connectedComponentIn hW hmW]
      exact connectedComponentIn_mono m.val mono
    · rintro ⟨hC, hCW⟩
      obtain ⟨m, hm⟩ := strictClusterAt_exists_minimum hC
      have hmW : m ∈ clusterLeaves U W := hCW hm
      rw [hleaves] at hmW
      obtain ⟨w, hw, hmw⟩ := hmW
      have hwStrict := merger_child_isStrictClusterAt P ⟨w, hw⟩
      have hCw : C = w := (strictClusterAt_eq_connectedComponentIn hC hm).trans
        (strictClusterAt_eq_connectedComponentIn hwStrict hmw).symm
      exact hCw.symm ▸ hw
  · rintro Z ⟨hZ, hchildren⟩
    have hxv : x ∈ v := hvx.symm ▸ mem_connectedComponentIn hx
    exact strictClusterAt_eq_connectedComponentIn hZ (((hchildren v).mp hv).2 hxv)

end EyringKramer.Multiwell.Hierarchy

end
