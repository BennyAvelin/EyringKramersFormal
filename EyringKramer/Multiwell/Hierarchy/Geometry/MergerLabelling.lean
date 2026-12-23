/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Geometry.DescendingTransition
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.Depth
import EyringKramer.Multiwell.Hierarchy.Geometry.LabellingFold
import EyringKramer.Multiwell.Hierarchy.Geometry.ChildBottom

/-! # The descending traversal of a supplied merger labelling -/

set_option autoImplicit false

public noncomputable section

namespace EyringKramer.Multiwell.Hierarchy

open Classical in
/-- The descending fold realizes the supplied labels in every compatible order and at every
cutoff, with one bottom representative per child and one insertion per finite label. -/
theorem mergerLabelling_descending_invariant {d : ℕ} {U : MorsePotential d}
    (M : MergerLabelling U) (ps : List (Merger U)) (hps : IsDescendingMergerOrder ps) :
    let slots : Set ((P : Merger U) × Child P) :=
      {pv | (M.val.inherited pv.1).val ∉ pv.2.val}
    (∀ m h, (m, h) ∈ assignedLabelPairs M.val.initial M.val.representative ps ↔
      M.val.label m = h) ∧
    (∀ H : ℝ, assignedMinima M.val.initial M.val.representative
      (ps.filter (fun P => H < P.val.1)) =
        Finset.univ.filter (fun m => (H : WithTop ℝ) < M.val.label m)) ∧
    assignedMinima M.val.initial M.val.representative ps = Finset.univ ∧
    (∀ P m, ((P.val.1 : WithTop ℝ) < M.val.label m ∧ m ∈ mergerLeaves P) ↔
      m = M.val.inherited P) ∧
    (∀ P (v : Child P), (M.val.representative P v).val ∈ v.val ∧
      U.U (M.val.representative P v).val = childBottom P v ∧
      (∀ m ∈ clusterLeaves U v.val,
        (P.val.1 : WithTop ℝ) ≤ M.val.label m ↔ m = M.val.representative P v) ∧
      ((M.val.inherited P).val ∈ v.val →
        M.val.representative P v = M.val.inherited P ∧
          ∀ w : Child P, childBottom P v ≤ childBottom P w)) ∧
    Set.BijOn (fun pv : (P : Merger U) × Child P => M.val.representative pv.1 pv.2)
      slots {m | M.val.label m ≠ ⊤} ∧
    (∀ pv ∈ slots, M.val.label (M.val.representative pv.1 pv.2) = ↑pv.1.val.1) ∧
    ∀ m : Minimum U, M.val.label m = ⊤ ↔ m = M.val.initial := by
  classical
  obtain ⟨hmin, qs, _, _, hcomplete, hsteps, _⟩ := M.property
  let initial := M.val.initial
  let bottom (P : Merger U) (v : Child P) :=
    Classical.choose (exists_childBottom_minimum P v)
  have bottom_spec (P : Merger U) (v : Child P) :=
    Classical.choose_spec (exists_childBottom_minimum P v)
  -- The certificate already supplies a minimizing choice for every noninherited child.
  let pick (P : Merger U) (v : Child P) :=
    if (M.val.inherited P).val ∈ v.val then bottom P v else M.val.representative P v
  have pick_other (P : Merger U) (v : Child P) (hv : (M.val.inherited P).val ∉ v.val) :
      pick P v = M.val.representative P v := ite_eq_right hv
  have hpick (P : Merger U) (v : Child P) :
      (pick P v).val ∈ v.val ∧ U.U (pick P v).val = childBottom P v := by
    by_cases hv : (M.val.inherited P).val ∈ v.val
    · simp only [pick, ite_eq_left hv]
      exact ⟨mem_childMinima.mp (bottom_spec P v).1, (bottom_spec P v).2.1⟩
    · rw [pick_other P v hv]
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (hcomplete P)
      obtain ⟨hmem, hlow⟩ := ite_eq_right hv ▸ (hsteps i).2.2 v
      exact ⟨hmem, (le_antisymm (hlow _ (mem_childMinima.mp (bottom_spec _ v).1))
        ((bottom_spec _ v).2.2 _ (mem_childMinima.mpr hmem))).trans (bottom_spec _ v).2.1⟩
  let pairs := assignedLabelPairs initial pick
  obtain ⟨hnil, _, hstep, hbatch⟩ :=
    assignedLabelPairs_prefix_invariant initial hmin pick hpick ps hps
  obtain ⟨htotal, htop, hbij, hinsert⟩ :=
    assignedLabelPairs_functional_and_exhaustive initial hmin pick hpick ps hps
  let index (P : Merger U) := Classical.choose (List.mem_iff_get.mp (hps.2.2 P))
  have get_index (P : Merger U) : ps.get (index P) = P :=
    Classical.choose_spec (List.mem_iff_get.mp (hps.2.2 P))
  have index_get (i : Fin ps.length) : index (ps.get i) = i :=
    hps.1.injective_get (get_index (ps.get i))
  have available (i : Fin ps.length) :
      ∃ p ∈ pairs (ps.take i.val), p.1 ∈ mergerLeaves (ps.get i) ∧
        ((ps.get i).val.1 : WithTop ℝ) < p.2 ∧
        ∀ q ∈ pairs (ps.take i.val), q.1 ∈ mergerLeaves (ps.get i) → q = p := by
    obtain ⟨p, hp, hl, hh, hu, _⟩ := (hstep i).2.1
    exact ⟨p, hp, hl, hh, hu⟩
  let inherited (i : Fin ps.length) := Classical.choose (available i)
  have inherited_spec (i : Fin ps.length) := Classical.choose_spec (available i)
  -- Read the inherited minima and labels from the fold in the specified order.
  let data : LabellingChoices U :=
    { initial := initial
      inherited := fun P => (inherited (index P)).1
      representative := fun P v =>
        if (inherited (index P)).1.val ∈ v.val then (inherited (index P)).1 else pick P v
      label := fun m => Classical.choose (htotal m) }
  have inherited_at (i : Fin ps.length) : data.inherited (ps.get i) = (inherited i).1 :=
    congrArg (fun j => (inherited j).1) (index_get i)
  have rep_in (P : Merger U) (v : Child P) (hv : (data.inherited P).val ∈ v.val) :
      data.representative P v = data.inherited P := ite_eq_left hv
  have rep_out (P : Merger U) (v : Child P) (hv : (data.inherited P).val ∉ v.val) :
      data.representative P v = pick P v := ite_eq_right hv
  have graph (m : Minimum U) (h : WithTop ℝ) : (m, h) ∈ pairs ps ↔ data.label m = h :=
    ⟨fun hm => ((Classical.choose_spec (htotal m)).2 h hm).symm,
      fun he => he ▸ (Classical.choose_spec (htotal m)).1⟩
  have unassigned (i : Fin ps.length) (v : Child (ps.get i)) :
      v ∈ unassignedChildren (ps.get i) ((pairs (ps.take i.val)).image Prod.fst) ↔
        (data.inherited (ps.get i)).val ∉ v.val := by
    rw [inherited_at]
    obtain ⟨p, hp, hl, _, _, w, hw, hchildren, _⟩ := (hstep i).2.1
    have heq : p = inherited i := (inherited_spec i).2.2.2 p hp hl
    rw [heq] at hw
    constructor
    · intro hv
      exact (Finset.mem_filter.mp hv).2 _
        (Finset.mem_image.mpr ⟨inherited i, (inherited_spec i).1, rfl⟩)
    · intro hv
      apply (hchildren v).mpr
      intro hvw
      subst v
      exact hv hw
  let seed : Finset (Minimum U × WithTop ℝ) := {(initial, ⊤)}
  let additions (P : Merger U) :=
    (P.children.attach.filter (fun v => (data.inherited P).val ∉ v.val)).image
      (fun v => (data.representative P v, (P.val.1 : WithTop ℝ)))
  let record (ls : List (Merger U)) := ls.foldl (fun old P => old ∪ additions P) seed
  -- Both updates agree with the canonical pair fold at every state it visits.
  have step_eq (i : Fin ps.length) (f : (P : Merger U) → Child P → Minimum U)
      (hf : ∀ v, (data.inherited (ps.get i)).val ∉ v.val →
        f (ps.get i) v = pick (ps.get i) v) :
      assignLabelStep f (pairs (ps.take i.val)) (ps.get i) =
        pairs (ps.take (i.val + 1)) := by
    rw [show pairs (ps.take (i.val + 1)) = assignLabelStep pick
      (pairs (ps.take i.val)) (ps.get i) from (hstep i).2.2.2]
    unfold assignLabelStep
    congr 1
    apply Finset.image_congr
    intro v hv
    exact congrArg (fun m => (m, ((ps.get i).val.1 : WithTop ℝ)))
      (hf v ((unassigned i v).mp hv))
  have trace (step : Finset (Minimum U × WithTop ℝ) → Merger U →
      Finset (Minimum U × WithTop ℝ))
      (hs : ∀ i : Fin ps.length,
        step (pairs (ps.take i.val)) (ps.get i) = pairs (ps.take (i.val + 1))) :
      ∀ k, k ≤ ps.length → (ps.take k).foldl step seed = pairs (ps.take k) := by
    intro k hk
    induction k with
    | zero => simpa only [List.take_zero, List.foldl_nil] using hnil.symm
    | succ k ih =>
      rw [List.take_succ_eq_append_getElem hk, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (Nat.le_of_succ_le hk)]
      simpa only [List.take_succ_eq_append_getElem hk, List.get_eq_getElem] using hs ⟨k, hk⟩
  have record_eq (k : ℕ) (hk : k ≤ ps.length) : record (ps.take k) = pairs (ps.take k) := by
    apply trace _ _ k hk
    intro i
    have hc : ((ps.get i).children.attach.filter
        (fun v => (data.inherited (ps.get i)).val ∉ v.val)) =
        unassignedChildren (ps.get i) ((pairs (ps.take i.val)).image Prod.fst) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_attach, true_and] at ⊢
      exact (unassigned i v).symm
    simpa only [additions, hc, assignLabelStep] using
      step_eq i data.representative (rep_out (ps.get i))
  have record_full : record ps = pairs ps := by
    simpa only [List.take_length] using record_eq ps.length le_rfl
  let N : MergerLabelling U := ⟨data, by
    refine ⟨hmin, ps, hps.1, hps.2.1, hps.2.2, ?_, ?_⟩
    · intro i
      obtain ⟨v, hv, hmem⟩ := (inherited_spec i).2.1
      refine ⟨⟨v, hv, inherited_at i ▸ hmem⟩, ⟨(inherited i).2, ?_⟩, ?_⟩
      · change (data.inherited (ps.get i), (inherited i).2) ∈ record (ps.take i.val)
        rw [inherited_at, record_eq _ i.isLt.le]
        exact (inherited_spec i).1
      · intro w
        split_ifs with hw
        · exact rep_in _ w hw
        · rw [rep_out _ w hw]
          have hbottom := (hpick _ w).2.trans (bottom_spec _ w).2.1.symm
          exact ⟨(hpick _ w).1, fun m hm =>
            hbottom.le.trans ((bottom_spec _ w).2.2 m (mem_childMinima.mpr hm))⟩
    · intro m h
      change (m, h) ∈ record ps ↔ data.label m = h
      rw [record_full]
      exact graph m h⟩
  have hNM : N = M :=
    (existsUnique_mergerLabelling_of_choices initial hmin pick hpick).unique
      ⟨rfl, rep_out⟩ ⟨rfl, fun P v hv => (pick_other P v hv).symm⟩
  have hdata : data = M.val := congrArg Subtype.val hNM
  have pair_prefix (k : ℕ) (hk : k ≤ ps.length) :
      assignedLabelPairs data.initial data.representative (ps.take k) = pairs (ps.take k) :=
    trace _ (fun i => step_eq i data.representative (rep_out (ps.get i))) k hk
  -- Follow the recorded pairs through a cutoff. Once the representatives have been
  -- shown to attain their bottoms, the same argument projects to the minimum fold.
  have cut_trace (test : Merger U → Bool)
      (hs : ps.Pairwise (fun P Q => test Q → test P)) (k : ℕ) (hk : k ≤ ps.length) :
      let xs := (ps.take k).filter test
      record xs = pairs xs ∧
        ((∀ P v, (data.representative P v).val ∈ v.val ∧
          U.U (data.representative P v).val = childBottom P v) →
          (pairs xs).image Prod.fst = assignedMinima data.initial data.representative xs) := by
    induction k with
    | zero =>
      simp only [List.take_zero, List.filter_nil]
      exact ⟨rfl, fun _ => Finset.image_singleton Prod.fst (initial, (⊤ : WithTop ℝ))⟩
    | succ k ih =>
      dsimp only
      rw [List.take_succ_eq_append_getElem hk, List.filter_append]
      by_cases h : test ps[k]
      · have earlier := hs.sublist (List.take_sublist (k + 1) ps)
        rw [List.take_succ_eq_append_getElem hk] at earlier
        have keep : (ps.take k).filter test = ps.take k := List.filter_eq_self.mpr
          (fun P hp => (List.pairwise_append.mp earlier).2.2 P hp _ List.mem_cons_self h)
        simp only [keep, List.filter_cons, h, ite_true, List.filter_nil]
        rw [← List.take_succ_eq_append_getElem hk]
        refine ⟨record_eq _ hk, fun hrep => ?_⟩
        rw [← pair_prefix _ hk]
        exact (assignedLabelPairs_prefix_invariant data.initial hmin data.representative
          hrep ps hps).2.1 _
      · simpa only [List.filter_cons, Bool.eq_false_iff.mpr h, Bool.false_eq_true, ite_false,
          List.filter_nil, List.append_nil] using ih (Nat.le_of_succ_le hk)
  -- Filtering the recorded pairs by their heights filters the mergers by the same test.
  have cut_graph (r : WithTop ℝ → Prop) (ht : r ⊤)
      (hr : ∀ a b : ℝ, a ≤ b → r a → r b) (m : Minimum U) (h : WithTop ℝ) :
      (m, h) ∈ pairs (ps.filter (fun P => r P.val.1)) ↔ data.label m = h ∧ r h := by
    let test (P : Merger U) : Bool := decide (r P.val.1)
    have hcut := cut_trace test (hps.2.1.imp fun h hQ =>
      decide_eq_true (hr _ _ h (of_decide_eq_true hQ))) ps.length le_rfl
    rw [List.take_length] at hcut
    have eq_cut : record (ps.filter test) = (record ps).filter (fun p => r p.2) := by
      unfold record
      rw [List.foldl_filter]
      have hhom := List.foldl_hom
        (fun s : Finset (Minimum U × WithTop ℝ) => s.filter (fun p => r p.2))
        (l := ps) (init := seed) (g₁ := fun s P => s ∪ additions P)
        (g₂ := fun s P => if test P then s ∪ additions P else s)
        (fun s P => by
          have ha : (additions P).filter (fun p => r p.2) =
              (additions P).filter (fun _ => r P.val.1) := by
            apply Finset.filter_congr
            rintro p hp
            obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hp
            rfl
          rw [Finset.filter_union, ha, Finset.filter_const]
          by_cases hP : r P.val.1
          · simp only [test, hP, decide_true, ite_true]
          · simp only [test, hP, decide_false, Bool.false_eq_true, ite_false, Finset.union_empty])
      simpa only [seed, Finset.filter_singleton, ht, ite_true] using hhom
    change (m, h) ∈ pairs (ps.filter test) ↔ _
    rw [← hcut.1, eq_cut, record_full, Finset.mem_filter, graph]
  have strict_graph (H : ℝ) (m : Minimum U) (h : WithTop ℝ) :
      (m, h) ∈ pairs (ps.filter (fun P => H < P.val.1)) ↔
        data.label m = h ∧ (H : WithTop ℝ) < h := by
    simpa only [WithTop.coe_lt_coe] using
      cut_graph (fun k => (H : WithTop ℝ) < k) (WithTop.coe_lt_top _)
        (fun _ _ hab hk => hk.trans_le (WithTop.coe_le_coe.mpr hab)) m h
  have weak_graph (H : ℝ) (m : Minimum U) (h : WithTop ℝ) :
      (m, h) ∈ pairs (ps.filter (fun P => H ≤ P.val.1)) ↔
        data.label m = h ∧ (H : WithTop ℝ) ≤ h := by
    simpa only [WithTop.coe_le_coe] using
      cut_graph (fun k => (H : WithTop ℝ) ≤ k) le_top
        (fun _ _ hab hk => hk.trans (WithTop.coe_le_coe.mpr hab)) m h
  have slots_eq :
      {pv : (P : Merger U) × Child P | (data.inherited pv.1).val ∉ pv.2.val} =
        {pv | ∃ i : Fin ps.length, ps.get i = pv.1 ∧
          pv.2 ∈ unassignedChildren pv.1 ((pairs (ps.take i.val)).image Prod.fst)} := by
    ext ⟨P, v⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (hps.2.2 P)
    refine ⟨fun hv => ⟨i, rfl, (unassigned i v).mpr hv⟩, ?_⟩
    rintro ⟨j, hj, hv⟩
    exact (unassigned i v).mp (hps.1.injective_get hj ▸ hv)
  let slots : Set ((P : Merger U) × Child P) :=
    {pv | (data.inherited pv.1).val ∉ pv.2.val}
  have slot_label (pv : (P : Merger U) × Child P) (hv : pv ∈ slots) :
      data.label (data.representative pv.1 pv.2) = (pv.1.val.1 : WithTop ℝ) := by
    rw [rep_out _ _ hv]
    exact (graph _ _).mp (hinsert pv (slots_eq ▸ hv))
  have hfinite :
      {m | ∃ H : ℝ, (m, (H : WithTop ℝ)) ∈ pairs ps} = {m | data.label m ≠ ⊤} := by
    ext m
    change (∃ H : ℝ, (m, (H : WithTop ℝ)) ∈ pairs ps) ↔ data.label m ≠ ⊤
    simp only [graph]
    refine ⟨fun ⟨H, hh⟩ => hh.symm ▸ (WithTop.coe_ne_top (a := H)), ?_⟩
    intro hm
    obtain ⟨H, hH⟩ := WithTop.ne_top_iff_exists.mp hm
    exact ⟨H, hH.symm⟩
  have rep_bij : Set.BijOn (fun pv : (P : Merger U) × Child P =>
      data.representative pv.1 pv.2) slots {m | data.label m ≠ ⊤} := by
    rw [← hfinite, show slots = _ from slots_eq]
    apply hbij.congr
    intro pv hv
    have hm : pv ∈ slots := (congrArg (pv ∈ ·) slots_eq).mpr hv
    exact (rep_out _ _ hm).symm
  have inherited_height (P : Merger U) :
      (P.val.1 : WithTop ℝ) < data.label (data.inherited P) := by
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (hps.2.2 P)
    have hp : inherited i ∈ pairs ps := by
      rw [← record_full, ← List.take_append_drop i.val ps]
      simp only [record, List.foldl_append]
      apply List.foldlRecOn (motive := fun s => inherited i ∈ s)
      · change inherited i ∈ record (ps.take i.val)
        rw [record_eq _ i.isLt.le]
        exact (inherited_spec i).1
      · exact fun old hold Q _ => Finset.mem_union_left (additions Q) hold
    rw [inherited_at, (graph (inherited i).1 (inherited i).2).mp hp]
    exact (inherited_spec i).2.2.1
  -- The representatives before and after the batch control the upper cluster and its children.
  have merger_reps (P : Merger U) :
      (∀ m, ((P.val.1 : WithTop ℝ) < data.label m ∧ m ∈ mergerLeaves P) ↔
        m = data.inherited P) ∧
      (∀ m ∈ mergerLeaves P, U.U (data.inherited P).val ≤ U.U m.val) ∧
      ∀ v : Child P, ∃ p, IsAssignedRepresentative
        (pairs (ps.filter (fun Q => P.val.1 ≤ Q.val.1))) v.val p := by
    have hH := merger_height_mem_separatingLevels P
    obtain ⟨t, hnext⟩ := exists_nextSeparatingLevel U P.val.1
    obtain ⟨W, ⟨hW, hchildren⟩, _⟩ := existsUnique_upperCluster_of_merger P t hnext
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp (hps.2.2 P)
    have hin : data.inherited P ∈ mergerLeaves P := by
      rw [← hi, inherited_at]
      exact (inherited_spec i).2.1
    have hchild := hin
    obtain ⟨a, ha, _⟩ := hchild
    have hleaves :=
      (mergerLeaves_eq_at_nextLevel P t hnext W hW ⟨a, ha⟩ ((hchildren a).mp ha).2).2
    obtain ⟨p, hp, _⟩ := (hbatch _ hH t hnext).1 W hW
    have identify (m : Minimum U) (hm : m ∈ mergerLeaves P)
        (hh : (P.val.1 : WithTop ℝ) < data.label m) : m = p.1 :=
      congrArg Prod.fst (hp.2.2.2 (m, data.label m)
        ((strict_graph P.val.1 m (data.label m)).mpr ⟨rfl, hh⟩)
        (show m ∈ clusterLeaves U W from hleaves.symm ▸ hm))
    have heq := identify _ hin (inherited_height P)
    refine ⟨fun m => ⟨fun ⟨hh, hm⟩ => (identify m hm hh).trans heq.symm,
      fun hm => hm.symm ▸ ⟨inherited_height P, hin⟩⟩, ?_, ?_⟩
    · intro m hm
      rw [heq]
      exact hp.2.2.1 m (show m ∈ clusterLeaves U W from hleaves.symm ▸ hm)
    · intro v
      obtain ⟨q, hq, _⟩ := (hbatch _ hH t hnext).2 v.val ((hchildren v.val).mp v.property).1
      exact ⟨q, hq⟩
  have child_reps (P : Merger U) (v : Child P) :
      (data.representative P v).val ∈ v.val ∧
      U.U (data.representative P v).val = childBottom P v ∧
      (∀ m ∈ clusterLeaves U v.val,
        (P.val.1 : WithTop ℝ) ≤ data.label m ↔ m = data.representative P v) ∧
      ((data.inherited P).val ∈ v.val →
        data.representative P v = data.inherited P ∧ ∀ w : Child P,
          childBottom P v ≤ childBottom P w) := by
    have hr : (data.representative P v).val ∈ v.val ∧
        (P.val.1 : WithTop ℝ) ≤ data.label (data.representative P v) := by
      by_cases hv : (data.inherited P).val ∈ v.val
      · rw [rep_in P v hv]
        exact ⟨hv, (inherited_height P).le⟩
      · exact ⟨rep_out P v hv ▸ (hpick P v).1, (slot_label ⟨P, v⟩ hv).ge⟩
    obtain ⟨p, hp⟩ := (merger_reps P).2.2 v
    have identify (m : Minimum U) (hm : m.val ∈ v.val)
        (hh : (P.val.1 : WithTop ℝ) ≤ data.label m) : m = p.1 :=
      congrArg Prod.fst (hp.2.2.2 (m, data.label m)
        ((weak_graph P.val.1 m (data.label m)).mpr ⟨rfl, hh⟩) hm)
    have heq := identify _ hr.1 hr.2
    have hbottom : U.U (data.representative P v).val = childBottom P v :=
      (le_antisymm (heq ▸ hp.2.2.1 _ (mem_childMinima.mp (bottom_spec P v).1))
        ((bottom_spec P v).2.2 _ (mem_childMinima.mpr hr.1))).trans (bottom_spec P v).2.1
    refine ⟨hr.1, hbottom, fun m hm =>
      ⟨fun hh => (identify m hm hh).trans heq.symm, fun h => h.symm ▸ hr.2⟩, ?_⟩
    intro hv
    refine ⟨rep_in P v hv, fun w => ?_⟩
    rw [← hbottom, rep_in P v hv, ← (bottom_spec P w).2.1]
    exact (merger_reps P).2.1 _ ⟨w.val, w.property, mem_childMinima.mp (bottom_spec P w).1⟩
  have pair_full : assignedLabelPairs data.initial data.representative ps = pairs ps := by
    simpa only [List.take_length] using pair_prefix ps.length le_rfl
  have hrep (P : Merger U) (v : Child P) :
      (data.representative P v).val ∈ v.val ∧
        U.U (data.representative P v).val = childBottom P v :=
    ⟨(child_reps P v).1, (child_reps P v).2.1⟩
  have strict_cut (H : ℝ) : assignedMinima data.initial data.representative
      (ps.filter (fun P => H < P.val.1)) =
        Finset.univ.filter (fun m => (H : WithTop ℝ) < data.label m) := by
    let test (P : Merger U) : Bool := decide (H < P.val.1)
    have hcut := cut_trace test (hps.2.1.imp fun hab ha =>
      decide_eq_true ((of_decide_eq_true ha).trans_le hab)) ps.length le_rfl
    rw [List.take_length] at hcut
    rw [← hcut.2 hrep]
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨n, h⟩, hn, rfl⟩
      obtain ⟨he, hlt⟩ := (strict_graph H n h).mp hn
      exact he.symm ▸ hlt
    · intro h
      exact ⟨(m, data.label m), (strict_graph H _ _).mpr ⟨rfl, h⟩, rfl⟩
  have full : assignedMinima data.initial data.representative ps = Finset.univ := by
    have proj := (assignedLabelPairs_prefix_invariant data.initial hmin data.representative
      hrep ps hps).2.1 ps.length
    rw [List.take_length, pair_full] at proj
    exact proj.symm.trans (Finset.eq_univ_of_forall fun m =>
      Finset.mem_image.mpr ⟨(m, data.label m), (graph _ _).mpr rfl, rfl⟩)
  rw [← hdata]
  exact ⟨fun m h => pair_full ▸ graph m h, strict_cut, full, fun P => (merger_reps P).1,
    child_reps, rep_bij, slot_label, fun m => (graph m ⊤).symm.trans (htop m)⟩

/-- Every strict cluster at a designated level has one weak-height representative,
which persists across designated levels while the leaf set stays equal. -/
theorem mergerLabelling_weak_height_persistence {d : ℕ} {U : MorsePotential d}
    (M : MergerLabelling U) (ps : List (Merger U)) (hps : IsDescendingMergerOrder ps) :
    (∀ H ∈ separatingLevels U, ∀ v, IsStrictClusterAt U H v →
      ∃! m : Minimum U, m ∈ clusterLeaves U v ∧ H ≤ M.val.label m) ∧
    ∀ H ∈ separatingLevels U, ∀ K ∈ separatingLevels U, H ≤ K → ∀ v w,
      IsStrictClusterAt U H v → IsStrictClusterAt U K w →
      clusterLeaves U v = clusterLeaves U w →
      {m ∈ clusterLeaves U v | H ≤ M.val.label m} =
        {m ∈ clusterLeaves U w | K ≤ M.val.label m} := by
  classical
  obtain ⟨hgraph, _, _, _, hchild, _, _, htop⟩ :=
    mergerLabelling_descending_invariant M ps hps
  have hbatch := (assignedLabelPairs_prefix_invariant M.val.initial M.property.1
    M.val.representative (fun P v => ⟨(hchild P v).1, (hchild P v).2.1⟩) ps hps).2.2.2
  let pairs := assignedLabelPairs M.val.initial M.val.representative
  -- The suffix below H preserves membership of every pair at height at least H.
  have cutoff (H : ℝ) (q : Minimum U × WithTop ℝ) (hq : (H : WithTop ℝ) ≤ q.2) :
      q ∈ pairs (ps.filter (fun P => H ≤ P.val.1)) ↔ q ∈ pairs ps := by
    let keep (P : Merger U) : Bool := decide (H ≤ P.val.1)
    have below (P : Merger U) (hP : P ∈ ps.dropWhile keep) : P.val.1 < H := by
      have hfirst := List.head_dropWhile_not keep (List.ne_nil_of_mem hP)
      exact ((hps.2.1.sublist (List.dropWhile_sublist keep)).rel_head_of_rel_head_head
        hP le_rfl).trans_lt (lt_of_not_ge (of_decide_eq_false hfirst))
    have hsplit : ps.filter keep ++ ps.dropWhile keep = ps := by
      have hkeep : (ps.takeWhile keep).filter keep = ps.takeWhile keep :=
        List.filter_eq_self.mpr fun P hP => List.all_eq_true.mp List.all_takeWhile P hP
      have hdrop : (ps.dropWhile keep).filter keep = [] :=
        List.filter_eq_nil_iff.mpr fun P hP h => (below P hP).not_ge (of_decide_eq_true h)
      have hfilter := congrArg (List.filter keep)
        (List.takeWhile_append_dropWhile (p := keep) (l := ps))
      rw [List.filter_append, hkeep, hdrop, List.append_nil] at hfilter
      rw [← hfilter, List.takeWhile_append_dropWhile]
    have hfold : pairs ps = (ps.dropWhile keep).foldl
        (assignLabelStep M.val.representative) (pairs (ps.filter keep)) := by
      conv_lhs => rw [← hsplit]
      exact List.foldl_append
    change q ∈ pairs (ps.filter keep) ↔ q ∈ pairs ps
    rw [hfold, iff_comm]
    apply List.foldlRecOn (motive := fun old => q ∈ old ↔ q ∈ pairs (ps.filter keep))
    · exact Iff.rfl
    · intro old ih P hP
      rw [assignLabelStep, Finset.mem_union, or_iff_left]
      · exact ih
      · intro hnew
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hnew
        exact (WithTop.coe_lt_coe.mpr (below P hP)).not_ge hq
  have uniqueRep : ∀ H ∈ separatingLevels U, ∀ v, IsStrictClusterAt U H v →
      ∃! m : Minimum U, m ∈ clusterLeaves U v ∧ H ≤ M.val.label m := by
    intro H hH v hv
    cases H using WithTop.recTopCoe with
    | top =>
      obtain ⟨x, _, rfl⟩ := hv
      have hsub : {y : Spectral.Point d | (U.U y : WithTop ℝ) < ⊤} = Set.univ :=
        Set.eq_univ_of_forall fun _ => WithTop.coe_lt_top _
      rw [hsub, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
      exact ⟨M.val.initial, ⟨Set.mem_univ _, ((htop _).mpr rfl).ge⟩,
        fun m hm => (htop m).mp (top_le_iff.mp hm.2)⟩
    | coe H =>
      obtain ⟨t, hnext⟩ := exists_nextSeparatingLevel U H
      obtain ⟨p, hp, hheight⟩ := (hbatch H hH t hnext).2 v hv
      have hlabel := (hgraph p.1 p.2).mp ((cutoff H p hheight).mp hp.1)
      refine ⟨p.1, ⟨hp.2.1, hlabel.symm ▸ hheight⟩, ?_⟩
      intro m hm
      have hmem := (cutoff H (m, M.val.label m) hm.2).mpr ((hgraph m _).mpr rfl)
      exact congrArg Prod.fst (hp.2.2.2 (m, M.val.label m) hmem hm.1)
  refine ⟨uniqueRep, ?_⟩
  intro H hH K hK hHK v w hv hw hleaves
  -- The higher representative also satisfies the lower cutoff on the same leaves.
  obtain ⟨n, hn⟩ := (uniqueRep K hK w hw).exists
  have hn' : n ∈ clusterLeaves U v ∧ H ≤ M.val.label n :=
    ⟨hleaves.symm ▸ hn.1, hHK.trans hn.2⟩
  ext a
  constructor
  · intro ha
    exact ((uniqueRep H hH v hv).unique hn' ha) ▸ hn
  · intro ha
    exact ⟨hleaves.symm ▸ ha.1, hHK.trans ha.2⟩

/-- The merger height minus the child bottom bounds the depths in the child.
Only the representative reaches this bound, and it exceeds it on the inherited child. -/
theorem depth_in_mergerChild {d : ℕ} {U : MorsePotential d}
    (M : MergerLabelling U) (P : Merger U) (v : Child P) :
    let s : WithTop ℝ := ↑(P.val.1 - childBottom P v)
    (∀ m : Minimum U, m.val ∈ v.val → m ≠ M.val.representative P v → depth M m < s) ∧
      s ≤ depth M (M.val.representative P v) ∧
      (s < depth M (M.val.representative P v) ↔ (M.val.inherited P).val ∈ v.val) := by
  obtain ⟨_, ps, hnodup, hdescending, hcomplete, _⟩ := M.property
  obtain ⟨_, _, _, hinherited, hchild, _⟩ :=
    mergerLabelling_descending_invariant M ps ⟨hnodup, hdescending, hcomplete⟩
  obtain ⟨hmem, hbottom, hweak, hrep⟩ := hchild P v
  simp only [depth, sub_eq_add_neg, WithTop.coe_add, hbottom]
  refine ⟨?_, ?_, ?_⟩
  · intro m hm hne
    have hlabel := lt_of_not_ge (fun h => hne ((hweak m hm).mp h))
    obtain ⟨n, _, hn, hmin⟩ := exists_childBottom_minimum P v
    have hle : childBottom P v ≤ U.U m.val := hn ▸ hmin m (mem_childMinima.mpr hm)
    exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top hlabel
      (WithTop.coe_le_coe.mpr (neg_le_neg hle))
  · exact (WithTop.add_le_add_iff_right WithTop.coe_ne_top).mpr ((hweak _ hmem).mpr rfl)
  · rw [WithTop.add_lt_add_iff_right WithTop.coe_ne_top]
    constructor
    · intro hlt
      have heq := (hinherited P _).mp ⟨hlt, ⟨v.val, v.property, hmem⟩⟩
      exact heq ▸ hmem
    · intro hv
      rw [(hrep hv).1]
      exact ((hinherited P _).mpr rfl).1

end EyringKramer.Multiwell.Hierarchy

end
