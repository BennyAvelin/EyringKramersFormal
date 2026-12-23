/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.DeeperMinima
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.TieCorrectedMinima
public import EyringKramer.Multiwell.Hierarchy.Foundations.ExactRoots
public import EyringKramer.Multiwell.Hierarchy.Network.MergerForms
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MergerTree
import EyringKramer.Multiwell.Hierarchy.Geometry.ChildBottom
import EyringKramer.Multiwell.Hierarchy.Geometry.MergerLabelling
import EyringKramer.Multiwell.Hierarchy.Network.LabellingMultiplicities
import EyringKramer.Multiwell.Hierarchy.Network.RelayReduction

/-! # Exact pencils under pinning -/

public section

namespace EyringKramer.Multiwell.Hierarchy

-- The pin bound holds for every depth. Its statement also assumes the depth is realized.
set_option linter.unusedVariables false in
/-- For an unpinned bottom `b` with merger height minus `b` at most `s`, take any subset
of the strictly deeper pins. A noninherited child with bottom at least `b` contains no pin.
The inherited child's bottom is at most `b`, and at equality its only possible pin is the
inherited minimum. -/
theorem eligible_child_pins {d : ℕ} (U : MorsePotential d) (M : MergerLabelling U)
    (s : ℝ) (hsReal : ∃ m : Minimum U, depth M m = (s : WithTop ℝ))
    (D : Pins U) (hD : D ⊆ deeperMinima M s) (P : Merger U) (b : Bottom ∅ P)
    (hs : P.val.1 - b.val ≤ s) (v : Child P) :
    let m₀ := M.val.inherited P
    (m₀.val ∉ v.val → b.val ≤ childBottom P v → ∀ m ∈ D, m.val ∉ v.val) ∧
      (m₀.val ∈ v.val → childBottom P v ≤ b.val ∧
        (childBottom P v = b.val → ∀ m ∈ D, m.val ∈ v.val → m = m₀)) := by
  classical
  intro m₀
  obtain ⟨_, ps, hnodup, hdescending, hcomplete, _⟩ := M.property
  obtain ⟨_, _, _, _, hchild, _⟩ :=
    mergerLabelling_descending_invariant M ps ⟨hnodup, hdescending, hcomplete⟩
  have hrep := (hchild P v).2.2.2
  obtain ⟨hother, _, hstrict⟩ := depth_in_mergerChild M P v
  have hpin (m : Minimum U) (hm : m ∈ D) : (s : WithTop ℝ) < depth M m :=
    (Finset.mem_filter.mp (hD hm)).2
  constructor
  · intro hv hb m hm hmv
    have hbound : (P.val.1 - childBottom P v : ℝ) ≤ s :=
      (sub_le_sub_left hb P.val.1).trans hs
    have hdepth : depth M m ≤ (↑(P.val.1 - childBottom P v) : WithTop ℝ) := by
      by_cases heq : m = M.val.representative P v
      · rw [heq]
        exact le_of_not_gt (fun h => hv (hstrict.mp h))
      · exact (hother m hmv heq).le
    exact (not_lt_of_ge (hdepth.trans (WithTop.coe_le_coe.mpr hbound))) (hpin m hm)
  · intro hv
    obtain ⟨heq, hlowest⟩ := hrep hv
    have hb : childBottom P v ≤ b.val := by
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp b.property
      exact hw ▸ hlowest w
    refine ⟨hb, ?_⟩
    intro hbv m hm hmv
    by_contra hne
    have hneRep : m ≠ M.val.representative P v := by
      rwa [heq]
    have hsmall := hother m hmv hneRep
    have hbound : P.val.1 - childBottom P v ≤ s := hbv ▸ hs
    exact (not_lt_of_ge ((hsmall.trans_le (WithTop.coe_le_coe.mpr hbound)).le))
      (hpin m hm)

open Classical in
/-- For an unpinned bottom `b` with merger height minus `b` at most the realized depth `s`,
a subset of the strictly deeper pins can remove only the inherited child from the active
set at `b`, and only when its inherited minimum is pinned. The bottom remains available
exactly when an active child remains, in which case the relay set is unchanged. -/
theorem bottom_pinning {d : ℕ} (U : MorsePotential d) (M : MergerLabelling U)
    (s : ℝ) (hsReal : ∃ m : Minimum U, depth M m = (s : WithTop ℝ))
    (D : Pins U) (hD : D ⊆ deeperMinima M s) (P : Merger U) (b : Bottom ∅ P)
    (hs : P.val.1 - b.val ≤ s) :
    let m₀ := M.val.inherited P
    let deleted := (activeChildren ∅ P b).filter (fun v => m₀ ∈ D ∧ m₀.val ∈ v.val)
    let keep := activeChildren ∅ P b \ deleted
    (∀ v : Child P, b.val ≤ childBottom P v →
      ((∃ m ∈ D, m.val ∈ v.val) ↔
        childBottom P v = b.val ∧ m₀ ∈ D ∧ m₀.val ∈ v.val)) ∧
      deleted.card ≤ 1 ∧ (b.val ∈ availableBottoms D P ↔ keep.Nonempty) ∧
        ∀ bD : Bottom D P, bD.val = b.val →
          activeChildren D P bD = keep ∧ relayChildren D P bD = relayChildren ∅ P b := by
  intro m₀ deleted keep
  have hpins (v : Child P) (hv : b.val ≤ childBottom P v) :
      (∃ m ∈ D, m.val ∈ v.val) ↔
        childBottom P v = b.val ∧ m₀ ∈ D ∧ m₀.val ∈ v.val := by
    obtain ⟨hother, hinherited⟩ := eligible_child_pins U M s hsReal D hD P b hs v
    constructor
    · rintro ⟨m, hm, hmv⟩
      have hi : m₀.val ∈ v.val := by
        by_contra hni
        exact hother hni hv m hm hmv
      obtain ⟨hb, hrep⟩ := hinherited hi
      have heq := le_antisymm hb hv
      have hm₀ : m = m₀ := hrep heq m hm hmv
      exact ⟨heq, hm₀ ▸ hm, hi⟩
    · rintro ⟨_, hm, hmv⟩
      exact ⟨m₀, hm, hmv⟩
  have hactive (v : Child P) : v ∈ activeChildren ∅ P b ↔ childBottom P v = b.val := by
    simp only [activeChildren, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, false_implies, implies_true, and_true]
  have hkeep (v : Child P) :
      v ∈ keep ↔ childBottom P v = b.val ∧ ∀ m ∈ D, m.val ∉ v.val := by
    constructor
    · intro hv
      obtain ⟨ha, hd⟩ := Finset.mem_sdiff.mp hv
      have hb := (hactive v).mp ha
      refine ⟨hb, ?_⟩
      intro m hm hmv
      obtain ⟨_, hi, hiv⟩ := (hpins v hb.ge).mp ⟨m, hm, hmv⟩
      exact hd (Finset.mem_filter.mpr ⟨ha, hi, hiv⟩)
    · rintro ⟨hb, hfree⟩
      refine Finset.mem_sdiff.mpr ⟨(hactive v).mpr hb, ?_⟩
      intro hd
      obtain ⟨_, hi, hiv⟩ := Finset.mem_filter.mp hd
      exact hfree m₀ hi hiv
  refine ⟨hpins, ?_, ?_, ?_⟩
  · apply Finset.card_le_one.mpr
    intro v hv w hw
    have hiv := (Finset.mem_filter.mp hv).2.2
    have hiw := (Finset.mem_filter.mp hw).2.2
    obtain ⟨_, _, he⟩ := (mergerTree U).2.2.2.2.1 P v
    obtain ⟨_, _, he'⟩ := (mergerTree U).2.2.2.2.1 P w
    apply Subtype.ext
    exact (he.trans (connectedComponentIn_eq (he ▸ hiv))).trans
      (he'.trans (connectedComponentIn_eq (he' ▸ hiw))).symm
  · simp only [availableBottoms, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨v, hfree, hb⟩
      exact ⟨v, (hkeep v).mpr ⟨hb, hfree⟩⟩
    · rintro ⟨v, hv⟩
      obtain ⟨hb, hfree⟩ := (hkeep v).mp hv
      exact ⟨v, hfree, hb⟩
  · intro bD hbD
    constructor
    · ext v
      simpa only [activeChildren, Finset.mem_filter, Finset.mem_univ, true_and, hbD]
        using (hkeep v).symm
    · ext v
      simp only [relayChildren, Finset.mem_filter, Finset.mem_univ, true_and, hbD,
        Finset.notMem_empty, false_implies, implies_true, and_true]
      refine ⟨And.left, fun hv => ⟨hv, ?_⟩⟩
      intro m hm hmv
      exact (ne_of_gt hv) ((hpins v hv.le).mp ⟨m, hm, hmv⟩).1

open Classical in
/-- With the ball family, noise, conductances and merger fixed, the exact reduced roots
agree for two pin sets with invertible relay blocks when their available bottoms have
equal values and equal active and relay index sets. -/
theorem exact_reduced_roots_eq_of_index_sets {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (ε : Spectral.Noise) (κ : SeparatingSaddle U → ℝ)
    (P : Merger U) (D E : Pins U) (b : Bottom D P) (c : Bottom E P)
    (hD : ∀ (Q : Merger U) (t : Bottom D Q),
      IsUnit ((normalizedMergerStiffness Q ε κ).submatrix
        (Subtype.val : RelayChild D Q t → Child Q) Subtype.val).det)
    (hE : ∀ (Q : Merger U) (t : Bottom E Q),
      IsUnit ((normalizedMergerStiffness Q ε κ).submatrix
        (Subtype.val : RelayChild E Q t → Child Q) Subtype.val).det)
    (hb : b.val = c.val) (ha : activeChildren D P b = activeChildren E P c)
    (hr : relayChildren D P b = relayChildren E P c) :
    exactReducedRoots A D ε κ P b hD = exactReducedRoots A E ε κ P c hE := by
  let C := normalizedMergerStiffness P ε κ
  -- With the stiffness and ball masses fixed, these arguments determine the pencil.
  let pencil (t : ℝ) (active relay : Finset (Child P)) : Polynomial ℝ :=
    let a : ↥active → Child P := Subtype.val
    let r : ↥relay → Child P := Subtype.val
    Spectral.pencilPolynomial
      (C.submatrix a a - C.submatrix a r * (C.submatrix r r)⁻¹ * C.submatrix r a)
      (fun v => childMass A P v.val ε / thermalScale d t ε)
  change (pencil b.val (activeChildren D P b) (relayChildren D P b)).roots =
    (pencil c.val (activeChildren E P c) (relayChildren E P c)).roots
  rw [hb, ha, hr]

-- The proof uses relay invertibility. The hypothesis `hκ` of attainment and positivity is unused.
set_option linter.unusedVariables false in
/-- For an unpinned available bottom `b`, pinning all minima of potential strictly below `b`
puts a pin in exactly the children with bottom below `b`. The same bottom remains
available with the same active and relay sets and the same exact roots at every allowed noise. -/
theorem strict_lower_pins_exact_roots {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (P : Merger U) (b : Bottom ∅ P) :
    let D := (Finset.univ : Pins U).filter fun m => U.U m.val < b.val
    let roots := fun ε D P b => exactReducedRoots A D ε (κ ε) P b (hR ε D)
    (∀ v : Child P, (∃ m ∈ D, m.val ∈ v.val) ↔ childBottom P v < b.val) ∧
      ∃ bD : Bottom D P, bD.val = b.val ∧ activeChildren D P bD = activeChildren ∅ P b ∧
        relayChildren D P bD = relayChildren ∅ P b ∧
          ∀ ε : Spectral.Noise, roots ε D P bD = roots ε ∅ P b := by
  intro D roots
  have hpins (v : Child P) : (∃ m ∈ D, m.val ∈ v.val) ↔ childBottom P v < b.val := by
    obtain ⟨m, hm, hbottom, hmin⟩ := exists_childBottom_minimum P v
    have hmem (n : Minimum U) : n ∈ D ↔ U.U n.val < b.val := by
      simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨n, hn, hnv⟩
      rw [← hbottom]
      exact (hmin n (mem_childMinima.mpr hnv)).trans_lt ((hmem n).mp hn)
    · intro hv
      exact ⟨m, (hmem m).mpr (hbottom.trans_lt hv), mem_childMinima.mp hm⟩
  have hfree (v : Child P) (hv : b.val ≤ childBottom P v) :
      ∀ m ∈ D, m.val ∉ v.val :=
    fun m hm hmv => (not_lt_of_ge hv) ((hpins v).mp ⟨m, hm, hmv⟩)
  obtain ⟨v, hv⟩ := (available_children_partition ∅ P b).1
  have hvb : childBottom P v = b.val := by
    simp only [activeChildren, Finset.mem_filter] at hv
    exact hv.2.1
  have hbD : b.val ∈ availableBottoms D P := by
    simp only [availableBottoms, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨v, hfree v hvb.ge, hvb⟩
  let bD : Bottom D P := ⟨b.val, hbD⟩
  have ha : activeChildren D P bD = activeChildren ∅ P b := by
    ext w
    simp only [activeChildren, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, false_implies, implies_true, and_true]
    exact ⟨And.left, fun hw => ⟨hw, hfree w hw.ge⟩⟩
  have hr : relayChildren D P bD = relayChildren ∅ P b := by
    ext w
    simp only [relayChildren, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, false_implies, implies_true, and_true]
    exact ⟨And.left, fun hw => ⟨hw, hfree w hw.le⟩⟩
  exact ⟨hpins, bD, rfl, ha, hr, fun ε =>
    exact_reduced_roots_eq_of_index_sets A ε (κ ε) P D ∅ bD b
      (hR ε D) (hR ε ∅) rfl ha hr⟩

-- The chosen group determines the pin rule. The statement also assumes the depth is realized.
set_option linter.unusedVariables false in
/-- At the inherited bottom, positive roots detect a merger tie and free the inherited
minimum under the tie-corrected pins. -/
theorem tie_pin_choice {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (M : MergerLabelling U) (s : ℝ) (hsReal : ∃ m : Minimum U, depth M m = (s : WithTop ℝ))
    (P : Merger U) (b : Bottom ∅ P) (hb : b.val = U.U (M.val.inherited P).val)
    (hs : P.val.1 - b.val = s) :
    let m₀ := M.val.inherited P
    m₀ ∈ deeperMinima M s ∧ ∀ ε : Spectral.Noise,
      let hasPositive := (positiveReducedRoots A ∅ ε (κ ε) P b (hR ε ∅)).card ≠ 0
      (hasPositive ↔ MergerTie M s P) ∧ (hasPositive → m₀ ∉ tieCorrectedMinima M s) := by
  classical
  intro m₀
  obtain ⟨_, ps, hnodup, hdescending, hcomplete, _⟩ := M.property
  obtain ⟨_, _, _, hinherited, hchild, _⟩ :=
    mergerLabelling_descending_invariant M ps ⟨hnodup, hdescending, hcomplete⟩
  obtain ⟨C, hC, hm₀⟩ := ((hinherited P m₀).mpr rfl).2
  let v₀ : Child P := ⟨C, hC⟩
  have hrep₀ : M.val.representative P v₀ = m₀ := ((hchild P v₀).2.2.2 hm₀).1
  change b.val = U.U m₀.val at hb
  have hbottom₀ : childBottom P v₀ = b.val := by
    rw [hb, ← hrep₀]
    exact (hchild P v₀).2.1.symm
  have hdepth₀ := (depth_in_mergerChild M P v₀).2.2.mpr hm₀
  rw [hbottom₀, hs, hrep₀] at hdepth₀
  refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdepth₀⟩, ?_⟩
  have hactive (v : Child P) : v ∈ activeChildren ∅ P b ↔ childBottom P v = b.val := by
    simp only [activeChildren, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, false_implies, implies_true, and_true]
  let a₀ : ActiveChild ∅ P b := ⟨v₀, (hactive v₀).mpr hbottom₀⟩
  have hground : groundChildren ∅ P b = ∅ := by
    apply (available_children_partition ∅ P b).2.2.2.2.2.1.mpr
    refine ⟨by simp, fun v => ?_⟩
    rw [← hbottom₀]
    exact ((hchild P v₀).2.2.2 hm₀).2 v
  -- The lowest group has a tie exactly when it has a second active child.
  have htie : 1 < Fintype.card (ActiveChild ∅ P b) ↔ MergerTie M s P := by
    constructor
    · intro hcard
      obtain ⟨a, ha⟩ := Fintype.exists_ne_of_one_lt_card hcard a₀
      let v := a.val
      have hnotin : m₀.val ∉ v.val := by
        intro hm
        obtain ⟨x, _, hx⟩ := (mergerTree U).2.2.2.2.1 P v
        obtain ⟨y, _, hy⟩ := (mergerTree U).2.2.2.2.1 P v₀
        apply ha
        exact Subtype.ext (Subtype.ext
          ((hx.trans (connectedComponentIn_eq (hx ▸ hm))).trans
            (hy.trans (connectedComponentIn_eq (hy ▸ hm₀))).symm))
      have hne : M.val.representative P v ≠ m₀ := by
        intro he
        exact hnotin (he ▸ (hchild P v).1)
      have hvb := (hactive v).mp a.property
      obtain ⟨_, hle, hlt⟩ := depth_in_mergerChild M P v
      have heq := le_antisymm (le_of_not_gt (fun h => hnotin (hlt.mp h))) hle
      rw [hvb, hs] at heq
      exact ⟨v, hne, heq, (hchild P v).2.1.trans (hvb.trans hb)⟩
    · rintro ⟨v, hne, _, henergy⟩
      have hvb : childBottom P v = b.val := (hchild P v).2.1.symm.trans (henergy.trans hb.symm)
      let a : ActiveChild ∅ P b := ⟨v, (hactive v).mpr hvb⟩
      apply Fintype.one_lt_card_iff.mpr
      refine ⟨a, a₀, fun he => hne ?_⟩
      have hv : v = v₀ := congrArg Subtype.val he
      exact hv ▸ hrep₀
  intro ε hasPositive
  have hcard := (unabsorbed_depth_multiplicities A B κ hκ hR ps.toFinset
    (fun Q => List.mem_toFinset.mpr (hcomplete Q)) M ε).1 P b
  rw [ite_eq_left hground] at hcard
  have hpositive : hasPositive ↔ MergerTie M s P := by
    change (positiveReducedRoots A ∅ ε (κ ε) P b (hR ε ∅)).card ≠ 0 ↔ MergerTie M s P
    rw [hcard, ← htie]
    omega
  refine ⟨hpositive, fun hp hm => ?_⟩
  exact (Finset.mem_filter.mp hm).2 ⟨P, hpositive.mp hp, rfl⟩

open Classical in
/-- At a merger tie, deeper pins give the same exact bottom roots as the inherited pin. -/
theorem tied_single_pin_exact_roots {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (M : MergerLabelling U) (s : ℝ) (P : Merger U) (htie : MergerTie M s P) :
    let D := deeperMinima M s
    let Dpin := ({M.val.inherited P} : Pins U)
    let roots := fun ε D P b => exactReducedRoots A D ε (κ ε) P b (hR ε D)
    ∃ (b : Bottom D P) (bpin : Bottom Dpin P),
      b.val = U.U (M.val.inherited P).val ∧ bpin.val = b.val ∧
        activeChildren D P b = activeChildren Dpin P bpin ∧
        relayChildren D P b = relayChildren Dpin P bpin ∧ P.val.1 - b.val = s ∧
        ∀ ε : Spectral.Noise, roots ε D P b = roots ε Dpin P bpin := by
  intro D Dpin roots
  obtain ⟨v, hne, hdepth, htied⟩ := htie
  obtain ⟨_, ps, hnodup, hdesc, hcomplete, _⟩ := M.property
  obtain ⟨_, _, _, _, hchild, _⟩ :=
    mergerLabelling_descending_invariant M ps ⟨hnodup, hdesc, hcomplete⟩
  let b₀ : Bottom ∅ P :=
    ⟨childBottom P v, Finset.mem_image.mpr ⟨v, by simp, rfl⟩⟩
  have hb₀ : b₀.val = U.U (M.val.inherited P).val :=
    (hchild P v).2.1.symm.trans htied
  have hnoninherited : (M.val.inherited P).val ∉ v.val :=
    fun hv => hne (((hchild P v).2.2.2 hv).1)
  have hs : P.val.1 - b₀.val = s := by
    obtain ⟨_, hle, hlt⟩ := depth_in_mergerChild M P v
    have he := le_antisymm hle (le_of_not_gt (fun h => hnoninherited (hlt.mp h)))
    exact WithTop.coe_injective (he.trans hdepth)
  have hsReal : ∃ m : Minimum U, depth M m = (s : WithTop ℝ) :=
    ⟨M.val.representative P v, hdepth⟩
  have hpin : M.val.inherited P ∈ D :=
    (tie_pin_choice U A B κ hκ hR M s hsReal P b₀ hb₀ hs).1
  have hsub : Dpin ⊆ deeperMinima M s := by
    intro m hm
    have he : m = M.val.inherited P := Finset.mem_singleton.mp hm
    exact he ▸ hpin
  obtain ⟨_, _, havail, hindices⟩ :=
    bottom_pinning U M s hsReal D (fun _ hm => hm) P b₀ hs.le
  obtain ⟨_, _, havailPin, hindicesPin⟩ :=
    bottom_pinning U M s hsReal Dpin hsub P b₀ hs.le
  have hdeleted :
      (activeChildren ∅ P b₀).filter (fun w => M.val.inherited P ∈ D ∧
        (M.val.inherited P).val ∈ w.val) =
      (activeChildren ∅ P b₀).filter (fun w => M.val.inherited P ∈ Dpin ∧
        (M.val.inherited P).val ∈ w.val) := by
    simp only [hpin, Dpin, Finset.mem_singleton_self]
  have hkeep : (activeChildren ∅ P b₀ \
      (activeChildren ∅ P b₀).filter (fun w => M.val.inherited P ∈ D ∧
        (M.val.inherited P).val ∈ w.val)).Nonempty := by
    refine ⟨v, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · simp only [activeChildren, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, false_implies, implies_true, and_true]
      rfl
    · intro hv
      exact hnoninherited (Finset.mem_filter.mp hv).2.2
  let b : Bottom D P := ⟨b₀.val, havail.mpr hkeep⟩
  let bpin : Bottom Dpin P := ⟨b₀.val, havailPin.mpr (by rwa [← hdeleted])⟩
  obtain ⟨ha, hr⟩ := hindices b rfl
  obtain ⟨haPin, hrPin⟩ := hindicesPin bpin rfl
  rw [← hdeleted] at haPin
  have hactive := ha.trans haPin.symm
  have hrelay := hr.trans hrPin.symm
  exact ⟨b, bpin, hb₀, rfl, hactive, hrelay, hs, fun ε =>
    exact_reduced_roots_eq_of_index_sets A ε (κ ε) P D Dpin b bpin
      (hR ε D) (hR ε Dpin) rfl hactive hrelay⟩

/-- Deeper pins only remove available bottoms and preserve the positive root count at
each eligible depth. -/
theorem pinning_depth_block_cardinality {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) (M : MergerLabelling U)
    (s : ℝ) (hsReal : ∃ m : Minimum U, depth M m = (s : WithTop ℝ))
    (D : Pins U) (hD : D ⊆ deeperMinima M s) :
    let L := fun (ε : Spectral.Noise) (D : Pins U) (s : ℝ) =>
      positiveDepthBlock A D ε (κ ε) ps (hR ε D) s
    (∀ P : Merger U, availableBottoms D P ⊆ availableBottoms ∅ P) ∧
      ∀ (t : ℝ), t ≤ s → ∀ ε : Spectral.Noise, (L ε D t).length = (L ε ∅ t).length := by
  classical
  intro L
  have hsub (P : Merger U) : availableBottoms D P ⊆ availableBottoms ∅ P := by
    apply Finset.image_subset_image
    exact Finset.monotone_filter_right _ fun _ _ _ _ hm => (Finset.notMem_empty _ hm).elim
  refine ⟨hsub, ?_⟩
  intro t ht ε
  dsimp only [normalizedMergerStiffness] at hR
  let count (E : Pins U) (P : Merger U) (b : Bottom E P) :=
    (positiveReducedRoots A E ε (κ ε) P b (hR ε E)).card
  have hgroup (P : Merger U) (b : Bottom ∅ P) (hb : P.val.1 - b.val ≤ s) :
      (if h : b.val ∈ availableBottoms D P then count D P ⟨b.val, h⟩ else 0) = count ∅ P b := by
    let deleted := (activeChildren ∅ P b).filter
      (fun v => M.val.inherited P ∈ D ∧ (M.val.inherited P).val ∈ v.val)
    let keep := activeChildren ∅ P b \ deleted
    obtain ⟨_, hcard, havail, hindices⟩ := bottom_pinning U M s hsReal D hD P b hb
    change deleted.card ≤ 1 at hcard
    change (b.val ∈ availableBottoms D P ↔ keep.Nonempty) at havail
    by_cases hdel : deleted.Nonempty
    · have hd : deleted.card = 1 := le_antisymm hcard (Finset.card_pos.mpr hdel)
      obtain ⟨v, hv⟩ := hdel
      obtain ⟨ha, hm, hmv⟩ := Finset.mem_filter.mp hv
      have hvb := (Finset.mem_filter.mp ha).2.1
      obtain ⟨_, qs, hnodup, hdesc, hcomplete, _⟩ := M.property
      obtain ⟨_, _, _, _, hchild, _⟩ :=
        mergerLabelling_descending_invariant M qs ⟨hnodup, hdesc, hcomplete⟩
      have hg := (available_children_partition ∅ P b).2.2.2.2.2.1.mpr
        ⟨by simp, fun w => hvb ▸ ((hchild P v).2.2.2 hmv).2 w⟩
      have hkeep : keep.card = count ∅ P b := by
        have hc := (unabsorbed_depth_multiplicities A B κ hκ hR ps complete M ε).1 P b
        change count ∅ P b = _ at hc
        rw [ite_eq_left hg, Fintype.card_coe] at hc
        dsimp only [keep]
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hd, hc]
      split
      · rename_i h
        let bD : Bottom D P := ⟨b.val, h⟩
        have hground : groundChildren D P bD ≠ ∅ := by
          have hmem : v ∈ groundChildren D P bD := by
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨_, hm, hmv⟩⟩
          exact Finset.ne_empty_of_mem hmem
        obtain ⟨_, _, hc, hn, hz, _⟩ := exact_reduced_root_count A B κ hκ hR ε D P bD
        let roots := exactReducedRoots A D ε (κ ε) P bD (hR ε D)
        change roots.count 0 = _ at hz
        rw [ite_eq_right hground] at hz
        have he : roots.filter (0 < ·) = roots := by
          apply Multiset.filter_eq_self.mpr
          intro x hx
          have hzero : (0 : ℝ) ∉ roots := Multiset.count_eq_zero.mp hz
          exact lt_of_le_of_ne (hn x hx) (fun he => hzero (he ▸ hx))
        change (roots.filter (0 < ·)).card = _
        rw [he, hc, Fintype.card_coe, (hindices bD rfl).1, hkeep]
      · rename_i h
        rw [← hkeep, Finset.not_nonempty_iff_eq_empty.mp (mt havail.mpr h), Finset.card_empty]
    · have hkeep : keep = activeChildren ∅ P b := by
        dsimp only [keep]
        rw [Finset.not_nonempty_iff_eq_empty.mp hdel, Finset.sdiff_empty]
      have h := havail.mpr (hkeep.symm ▸ (available_children_partition ∅ P b).1)
      rw [dite_eq_left h]
      obtain ⟨ha, hr⟩ := hindices ⟨b.val, h⟩ rfl
      have he := exact_reduced_roots_eq_of_index_sets A ε (κ ε) P D ∅ ⟨b.val, h⟩ b
        (hR ε D) (hR ε ∅) rfl (ha.trans hkeep) hr
      simp only [count, positiveReducedRoots_eq_filter, he]
  let contribution (E : Pins U) (P : Merger U) (b : Bottom E P) :=
    if P.val.1 - b.val = t then count E P b else 0
  have hlength (E : Pins U) : (L ε E t).length = ∑ P ∈ ps, ∑ b, contribution E P b := by
    dsimp only [L]
    simp only [positiveDepthBlock_eq_sort, Multiset.length_sort, Multiset.card_map,
      card_filter_taggedPositiveRoots_depth, contribution, count]
  rw [hlength, hlength]
  apply Finset.sum_congr rfl
  intro P _
  let lift (b : Bottom D P) : Bottom ∅ P := ⟨b.val, hsub P b.property⟩
  have hcontribution (b : Bottom ∅ P) :
      (if h : b.val ∈ availableBottoms D P then contribution D P ⟨b.val, h⟩ else 0) =
        contribution ∅ P b := by
    by_cases hb : P.val.1 - b.val = t
    · simpa only [contribution, hb, ite_true] using hgroup P b (hb.trans_le ht)
    · by_cases hm : b.val ∈ availableBottoms D P <;> simp [contribution, hb, hm]
  refine Finset.sum_bij_ne_zero (f := contribution D P) (g := contribution ∅ P)
    (fun b _ _ => lift b) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a _ _ b _ _ he
    exact Subtype.ext (congrArg (fun c : Bottom ∅ P => c.val) he)
  · intro b _ hn
    have hc := hcontribution b
    have hm : b.val ∈ availableBottoms D P := by
      by_contra he
      rw [dite_eq_right he] at hc
      exact hn hc.symm
    rw [dite_eq_left hm] at hc
    exact ⟨⟨b.val, hm⟩, Finset.mem_univ _, hc.symm ▸ hn, Subtype.ext rfl⟩
  · intro b _ _
    have hc := hcontribution (lift b)
    rw [dite_eq_left b.property] at hc
    exact hc

end EyringKramer.Multiwell.Hierarchy
