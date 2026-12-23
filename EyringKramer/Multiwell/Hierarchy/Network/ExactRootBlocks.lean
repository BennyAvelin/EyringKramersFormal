/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.PooledSpectrum
public import EyringKramer.Multiwell.Hierarchy.Foundations.ExactRoots
public import EyringKramer.Multiwell.Hierarchy.Network.MergerForms
import Mathlib.Data.Fin.Tuple.Sort

/-! # Exact depth blocks in the physical spectrum -/

public section

namespace EyringKramer.Multiwell.Hierarchy

open Classical in
/-- Scale each positive root at depth `s` by `exp(-s / ε)` and sort the results. Prepend
one zero exactly when there are no pins. -/
theorem pooled_spectrum_eq_sorted_tagged {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (D : Pins U) (ε : Spectral.Noise)
    (κ : SeparatingSaddle U → ℝ)
    (hκ : ∀ z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ z)) ∧ 0 < κ z)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps)
    (hR : ∀ (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε κ).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det) :
    pooledSpectrum B D ε ps complete κ hκ hR =
      List.replicate (zeroSlot D) 0 ++
        ((taggedPositiveRoots A D ε κ ps hR).map
          (fun x => Real.exp (-x.1 / ε) * x.2)).sort := by
  rw [taggedPositiveRoots_eq_bind A D ε κ ps hR]
  simp only [Multiset.map_bind, Multiset.map_map, Function.comp_def]
  unfold pooledSpectrum zeroSlot
  split_ifs <;> rfl

open Classical in
/-- Strict separation shifts both ranks of a root by the number of deeper roots,
so the entire block occupies consecutive slots, even in the presence of ties. -/
theorem positive_depth_block_pooled_offset {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (D : Pins U) (ε : Spectral.Noise)
    (κ : SeparatingSaddle U → ℝ)
    (hκ : ∀ z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ z)) ∧ 0 < κ z)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps)
    (hR : ∀ (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε κ).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det) :
    let tags := taggedPositiveRoots A D ε κ ps hR
    let pool := pooledSpectrum B D ε ps complete κ hκ hR
    (∀ x ∈ tags, ∀ y ∈ tags, y.1 < x.1 →
      Real.exp (-x.1 / ε) * x.2 < Real.exp (-y.1 / ε) * y.2) →
    ∀ (s : ℝ) (j : Fin (positiveDepthBlock A D ε κ ps hR s).length),
      ∃ k : Fin pool.length,
        k.val = zeroSlot D + (tags.filter (fun x => s < x.1)).card + j.val ∧
        pool.get k = Real.exp (-s / ε) * (positiveDepthBlock A D ε κ ps hR s).get j := by
  intro tags pool hsep s j
  let scale (v : ℝ) := Real.exp (-s / ε) * v
  let phys (x : ℝ × ℝ) := Real.exp (-x.1 / ε) * x.2
  let roots := (tags.filter (fun x => x.1 = s)).map Prod.snd
  let vals := tags.map phys
  let n := (tags.filter (fun x => s < x.1)).card
  let i : Fin roots.sort.length := j
  let v := roots.sort.get i
  have hv : v ∈ roots := (Multiset.mem_sort _).mp (List.get_mem _ i)
  obtain ⟨x, hx, hxv⟩ := Multiset.mem_map.mp hv
  obtain ⟨hx, hxs⟩ := Multiset.mem_filter.mp hx
  have hvx : phys x = scale v := by rw [← hxv]; simp only [phys, scale, hxs]
  -- Use the same counting argument for the strict and weak ranks.
  have rank (r : ℝ → ℝ → Prop) [DecidableRel r]
      (lower : ∀ a b, a < b → r a b) (upper : ∀ a b, r a b → a ≤ b)
      (mul : ∀ a b, r (scale a) (scale b) ↔ r a b) :
      vals.countP (fun a => r a (scale v)) = n + roots.countP (fun a => r a v) := by
    rw [Multiset.countP_map, Multiset.countP_map, ← Multiset.countP_eq_card_filter,
      Multiset.countP_eq_countP_filter_add _ _ (fun y => s < y.1)]
    congr 1
    · apply Multiset.countP_eq_card.mpr
      intro y hy
      obtain ⟨hy, hsy⟩ := Multiset.mem_filter.mp hy
      apply lower
      rw [← hvx]
      exact hsep y hy x hx (hxs.symm ▸ hsy)
    · rw [Multiset.countP_filter, ← Multiset.countP_eq_card_filter, Multiset.countP_filter]
      apply Multiset.countP_congr rfl
      intro y hy
      apply propext
      rcases lt_trichotomy y.1 s with h | h | h
      · have hlt : scale v < phys y := hvx ▸ hsep x hx y hy (hxs.symm ▸ h)
        exact ⟨fun a => (hlt.not_ge (upper _ _ a.1)).elim, fun a => (h.ne a.2).elim⟩
      · have he : phys y = scale y.2 := by simp only [phys, scale, h]
        rw [he, mul]
        exact ⟨fun a => ⟨a.1, h⟩, fun a => ⟨a.1, h ▸ lt_irrefl _⟩⟩
      · exact ⟨fun a => (a.2 h).elim, fun a => (h.ne' a.2).elim⟩
  have rank_le := rank (· ≤ ·) (fun _ _ h => h.le) (fun _ _ h => h)
    (fun _ _ => mul_le_mul_iff_of_pos_left (Real.exp_pos _))
  have rank_lt := rank (· < ·) (fun _ _ h => h) (fun _ _ h => h.le)
    (fun _ _ => mul_lt_mul_iff_of_pos_left (Real.exp_pos _))
  have counts (m : Multiset ℝ) (p : ℝ → Prop) [DecidablePred p] :
      m.countP p = (Finset.univ.filter (fun j => p (m.sort.get j))).card := by
    have hc := List.countP_ofFn m.sort.get (fun a => decide (p a))
    rw [List.ofFn_get, ← Multiset.coe_countP p, Multiset.sort_eq] at hc
    simpa only [decide_eq_true_eq] using hc
  have hi : i.val < roots.countP (· ≤ v) := by
    rw [counts]
    exact (Tuple.lt_card_le_iff_apply_le_of_monotone
      (Multiset.pairwise_sort roots _).sortedLE.monotone_get).mpr le_rfl
  have hi' : ¬ i.val < roots.countP (· < v) := by
    rw [counts]
    exact mt (Tuple.lt_card_lt_iff_apply_lt_of_monotone
      (Multiset.pairwise_sort roots _).sortedLE.monotone_get).mp (lt_irrefl v)
  have hlo : n + i.val < vals.countP (· ≤ scale v) := by
    rw [rank_le]
    exact Nat.add_lt_add_left hi n
  let l : Fin vals.sort.length := ⟨n + i.val, by
    conv_rhs => rw [Multiset.length_sort]
    exact hlo.trans_le (Multiset.countP_le_card _ _)⟩
  have he : vals.sort.get l = scale v := by
    apply le_antisymm
    · rw [counts] at hlo
      exact (Tuple.lt_card_le_iff_apply_le_of_monotone
        (Multiset.pairwise_sort vals _).sortedLE.monotone_get).mp hlo
    · apply le_of_not_gt
      intro h
      have hh := (Tuple.lt_card_lt_iff_apply_lt_of_monotone
        (Multiset.pairwise_sort vals _).sortedLE.monotone_get).mpr h
      change n + i.val < _ at hh
      rw [← counts vals (· < scale v), rank_lt] at hh
      exact hi' (Nat.lt_of_add_lt_add_left hh)
  have hp : pool = List.replicate (zeroSlot D) 0 ++ vals.sort :=
    pooled_spectrum_eq_sorted_tagged B D ε κ hκ ps complete hR
  let k : Fin pool.length := ⟨zeroSlot D + l.val, by
    rw [hp, List.length_append, List.length_replicate]
    exact Nat.add_lt_add_left l.isLt _⟩
  refine ⟨k, (Nat.add_assoc _ _ _).symm, ?_⟩
  change pool.get k = scale v
  rw [← he, List.get_eq_getElem, List.getElem_of_eq hp,
    List.getElem_append_right (by rw [List.length_replicate]; exact Nat.le_add_right _ _)]
  simp only [k, List.length_replicate, Nat.add_sub_cancel_left, List.get_eq_getElem]

end EyringKramer.Multiwell.Hierarchy
