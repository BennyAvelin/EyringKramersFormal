/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EyringKramer.Multiwell.Hierarchy.Network.ExactData
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.PooledSpectrum
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.Depth
import EyringKramer.Multiwell.Hierarchy.Geometry.MergerLabelling
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MergerTree
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Multiplicities of the unabsorbed depth groups -/

public section

namespace EyringKramer.Multiwell.Hierarchy

variable {d : ℕ} {U : MorsePotential d}

open Classical in
private theorem positive_group_card (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ε : Spectral.Noise) (P : Merger U) (b : Bottom ∅ P) :
    (positiveReducedRoots A ∅ ε (κ ε) P b (hR ε ∅)).card =
      Fintype.card (ActiveChild ∅ P b) -
        (if groundChildren ∅ P b = ∅ then 1 else 0) := by
  obtain ⟨_, _, hc, hn, hz, _⟩ := exact_reduced_root_count A B κ hκ hR ε ∅ P b
  have hf : (exactReducedRoots A ∅ ε (κ ε) P b (hR ε ∅)).filter (fun x => x ≠ 0) =
      positiveReducedRoots A ∅ ε (κ ε) P b (hR ε ∅) := by
    apply Multiset.filter_congr
    intro x hx
    exact ⟨fun h => lt_of_le_of_ne (hn x hx) h.symm, fun h => h.ne'⟩
  have hs := congrArg Multiset.card (Multiset.filter_add_not (fun x : ℝ => x = 0)
    (exactReducedRoots A ∅ ε (κ ε) P b (hR ε ∅)))
  rw [Multiset.card_add, Multiset.filter_eq', Multiset.card_replicate, hf, hc, hz] at hs
  omega

open Classical in
private theorem noninherited_active_card (L : MergerLabelling U) (P : Merger U)
    (b : Bottom ∅ P) :
    ((activeChildren ∅ P b).filter (fun v => (L.val.inherited P).val ∉ v.val)).card =
      Fintype.card (ActiveChild ∅ P b) -
        (if groundChildren ∅ P b = ∅ then 1 else 0) := by
  obtain ⟨_, qs, hn, hd, hc, _⟩ := L.property
  obtain ⟨_, _, _, hi, hv, _⟩ :=
    mergerLabelling_descending_invariant L qs ⟨hn, hd, hc⟩
  obtain ⟨C, hC, hmem⟩ := ((hi P (L.val.inherited P)).mpr rfl).2
  let v₀ : Child P := ⟨C, hC⟩
  have unique (v : Child P) : (L.val.inherited P).val ∈ v.val ↔ v = v₀ := by
    refine ⟨fun hm => Subtype.ext ?_, fun he => he.symm ▸ hmem⟩
    obtain ⟨x, _, hx⟩ := (mergerTree U).2.2.2.2.1 P v
    obtain ⟨y, _, hy⟩ := (mergerTree U).2.2.2.2.1 P v₀
    exact (hx.trans (connectedComponentIn_eq (hx ▸ hm))).trans
      (hy.trans (connectedComponentIn_eq (hy ▸ hmem))).symm
  have hmin (v : Child P) : childBottom P v₀ ≤ childBottom P v :=
    ((hv P v₀).2.2.2 hmem).2 v
  have hg : groundChildren ∅ P b = ∅ ↔ v₀ ∈ activeChildren ∅ P b := by
    rw [(available_children_partition ∅ P b).2.2.2.2.2.1]
    simp only [activeChildren, Finset.mem_filter, Finset.mem_univ, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, and_true, true_and]
    constructor
    · rintro ⟨_, hb⟩
      obtain ⟨v, hv⟩ := (available_children_partition ∅ P b).1
      exact (le_antisymm ((hmin v).trans_eq (Finset.mem_filter.mp hv).2.1)
        (hb v₀))
    · intro he
      exact ⟨by simp, fun v => he ▸ hmin v⟩
  have he : (activeChildren ∅ P b).filter (fun v => (L.val.inherited P).val ∉ v.val) =
      (activeChildren ∅ P b).erase v₀ := by
    ext v
    simp only [Finset.mem_filter, unique, Finset.mem_erase, and_comm]
  rw [he, Fintype.card_coe]
  by_cases h : v₀ ∈ activeChildren ∅ P b
  · rw [Finset.card_erase_of_mem h, ite_eq_left (hg.mpr h)]
  · rw [Finset.erase_eq_of_notMem h, ite_eq_right (mt hg.mp h), Nat.sub_zero]

open Classical in
private theorem tagged_depth_card (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) (L : MergerLabelling U)
    (ε : Spectral.Noise) (s : ℝ) :
    ((taggedPositiveRoots A ∅ ε (κ ε) ps (hR ε ∅)).filter (fun p => p.1 = s)).card =
      (Finset.univ.filter fun m : Minimum U => depth L m = (s : WithTop ℝ)).card := by
  dsimp only [normalizedMergerStiffness] at hR
  let children (P : Merger U) := (Finset.univ : Finset (Child P)).filter fun v =>
    (L.val.inherited P).val ∉ v.val ∧ P.val.1 - childBottom P v = s
  let slots := ps.sigma children
  have hd (P : Merger U) (v : Child P) (hv : (L.val.inherited P).val ∉ v.val) :
      depth L (L.val.representative P v) = (↑(P.val.1 - childBottom P v) : WithTop ℝ) :=
    le_antisymm (le_of_not_gt fun h => hv ((depth_in_mergerChild L P v).2.2.mp h))
      (depth_in_mergerChild L P v).2.1
  obtain ⟨_, qs, hn, ho, hc, _⟩ := L.property
  obtain ⟨_, _, _, _, _, hbij, _⟩ :=
    mergerLabelling_descending_invariant L qs ⟨hn, ho, hc⟩
  have hslots : slots.card =
      (Finset.univ.filter fun m : Minimum U => depth L m = (s : WithTop ℝ)).card := by
    refine Finset.card_bij (fun pv _ => L.val.representative pv.1 pv.2) ?_ ?_ ?_
    · intro pv hpv
      obtain ⟨_, hv⟩ := Finset.mem_sigma.mp hpv
      obtain ⟨_, hv, hs⟩ := Finset.mem_filter.mp hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hd pv.1 pv.2 hv).trans
        (congrArg (fun t : ℝ => (t : WithTop ℝ)) hs)⟩
    · intro pv hpv qw hqw he
      exact hbij.injOn (Finset.mem_filter.mp (Finset.mem_sigma.mp hpv).2).2.1
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hqw).2).2.1 he
    · intro m hm
      have hm := (Finset.mem_filter.mp hm).2
      have hfinite : L.val.label m ≠ ⊤ := by
        intro ht
        have ht' : depth L m = ⊤ := by simp only [depth, ht, WithTop.top_add]
        exact WithTop.top_ne_coe (ht'.symm.trans hm)
      obtain ⟨pv, hpv, he⟩ := hbij.surjOn hfinite
      refine ⟨pv, Finset.mem_sigma.mpr ⟨complete pv.1, ?_⟩, he⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpv, ?_⟩
      exact WithTop.coe_injective ((hd pv.1 pv.2 hpv).symm.trans ((congrArg (depth L) he).trans hm))
  have hgroup (P : Merger U) :
      (∑ b : Bottom ∅ P, if P.val.1 - b.val = s then
        (positiveReducedRoots A ∅ ε (κ ε) P b (hR ε ∅)).card else 0) =
        (children P).card := by
    let level (v : Child P) : Bottom ∅ P :=
      ⟨childBottom P v, Finset.mem_image.mpr ⟨v, by simp, rfl⟩⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := level) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro b _
    rw [positive_group_card A B κ hκ hR ε P b, ← noninherited_active_card L P b]
    by_cases hs : P.val.1 - b.val = s
    · rw [ite_eq_left hs]
      congr 1
      ext v
      simp only [children, activeChildren, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, IsEmpty.forall_iff, implies_true, and_true, level,
        Subtype.ext_iff]
      exact ⟨fun h => ⟨⟨h.2, h.1 ▸ hs⟩, h.1⟩, fun h => ⟨h.2, h.1.1⟩⟩
    · rw [ite_eq_right hs, eq_comm, Finset.card_eq_zero]
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨hv, he⟩ := Finset.mem_filter.mp hv
      have he : childBottom P v = b.val := congrArg Subtype.val he
      exact hs (he ▸ (Finset.mem_filter.mp hv).2.2)
  calc
    _ = ∑ P ∈ ps, ∑ b : Bottom ∅ P, if P.val.1 - b.val = s then
        (positiveReducedRoots A ∅ ε (κ ε) P b (hR ε ∅)).card else 0 := by
      exact card_filter_taggedPositiveRoots_depth A ∅ ε (κ ε) ps (hR ε ∅) s
    _ = slots.card := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun P _ => hgroup P
    _ = _ := hslots

open Classical in
/-- The unabsorbed positive root groups count exactly the finite depths of the descending
labelling, and the pooled physical list contains its single global zero. -/
theorem unabsorbed_depth_multiplicities {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) (L : MergerLabelling U)
    (ε : Spectral.Noise) :
    (∀ (P : Merger U) (b : Bottom ∅ P),
      (positiveReducedRoots A ∅ ε (κ ε) P b (hR ε ∅)).card =
        Fintype.card (ActiveChild ∅ P b) -
          (if groundChildren ∅ P b = ∅ then 1 else 0)) ∧
      (∀ s : ℝ,
        ((taggedPositiveRoots A ∅ ε (κ ε) ps (hR ε ∅)).filter (fun p => p.1 = s)).card =
          (Finset.univ.filter fun m : Minimum U => depth L m = (s : WithTop ℝ)).card) ∧
      (pooledSpectrum B ∅ ε ps complete (κ ε) (hκ ε) (hR ε ∅)).count 0 = 1 := by
  refine ⟨positive_group_card A B κ hκ hR ε,
    tagged_depth_card A B κ hκ hR ps complete L ε, ?_⟩
  let scaled := ps.val.bind fun P => (availableBottoms ∅ P).attach.val.bind fun b =>
    (positiveReducedRoots A ∅ ε (κ ε) P b (hR ε ∅)).map
      (fun ν => Real.exp (-(P.val.1 - b.val) / ε) * ν)
  have heq : pooledSpectrum B ∅ ε ps complete (κ ε) (hκ ε) (hR ε ∅) =
      [0] ++ scaled.sort := rfl
  have hn : 0 ∉ scaled := by
    intro hz
    obtain ⟨P, _, hz⟩ := Multiset.mem_bind.mp hz
    obtain ⟨b, _, hz⟩ := Multiset.mem_bind.mp hz
    obtain ⟨ν, hν, he⟩ := Multiset.mem_map.mp hz
    have hp : 0 < ν := (Multiset.mem_filter.mp hν).2
    exact (mul_pos (Real.exp_pos _) hp).ne' he
  rw [heq, List.count_append, ← Multiset.coe_count 0 (scaled.sort (· ≤ ·)), Multiset.sort_eq,
    Multiset.count_eq_zero_of_notMem hn]
  simp only [List.count_cons_self, List.count_nil, Nat.zero_add, Nat.add_zero]

end EyringKramer.Multiwell.Hierarchy

end
