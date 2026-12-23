/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Multiset.Sort
public import Mathlib.Basic.Real.Basic
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerTie
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.PooledSpectrum
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.DeeperMinima
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.TieCorrectedMinima
public import EyringKramer.Multiwell.Hierarchy.Foundations.ExactRoots
public import EyringKramer.Multiwell.Hierarchy.Network.MergerForms
import EyringKramer.Multiwell.Hierarchy.Network.ExactRootBlocks
import EyringKramer.Multiwell.Hierarchy.Absorption.Pinning
import EyringKramer.Multiwell.Hierarchy.Absorption.TraceLoss
import EyringKramer.Multiwell.Hierarchy.Assembly.OrderedComparison
import EyringKramer.Multiwell.Hierarchy.Geometry.MergerLabelling
import EyringKramer.Multiwell.Hierarchy.Network.Decomposition
import EyringKramer.Multiwell.Hierarchy.Network.LabellingMultiplicities
import EyringKramer.Multiwell.Hierarchy.Network.RelayReduction
import EyringKramer.Multiwell.Hierarchy.Perturbation.DepthBlocks
import EyringKramer.Multiwell.Hierarchy.Perturbation.OrientedEndpoints
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.NodupEquivFin
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-!
# Ordered slots for absorption

Sorted submultisets embed into sorted lists while retaining repeated occurrences.
-/

public section

namespace EyringKramer.Multiwell.Hierarchy

/-- Match each occurrence in a sorted submultiset to an ordered slot in the larger list. -/
theorem sorted_roots_order_embedding (xs ys : Multiset ℝ) (h : xs ≤ ys) :
    ∃ ι : Fin xs.sort.length ↪o Fin ys.sort.length,
      ∀ k : Fin xs.sort.length, xs.sort.get k = ys.sort.get (ι k) := by
  apply List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp
  apply List.sublist_of_subperm_of_sortedLE
  · apply Multiset.coe_le.mp
    simpa only [Multiset.sort_eq] using h
  · exact (Multiset.pairwise_sort xs (· ≤ ·)).sortedLE
  · exact (Multiset.pairwise_sort ys (· ≤ ·)).sortedLE

/-- Each scaled local root occurs in the pooled list, with its multiplicity. -/
private theorem scaled_roots_sublist_pooled {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A) (D : Pins U) (ε : Spectral.Noise)
    (κ : SeparatingSaddle U → ℝ)
    (hκ : ∀ z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ z)) ∧ 0 < κ z)
    (hR : ∀ (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε κ).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) (P : Merger U) (b : Bottom D P) :
    ((positiveReducedRoots A D ε κ P b hR).sort.map
        (fun ν => Real.exp (-(P.val.1 - b.val) / ε) * ν)).Sublist
      (pooledSpectrum B D ε ps complete κ hκ hR) := by
  classical
  let localRoots (Q : Merger U) (a : Bottom D Q) :=
    (positiveReducedRoots A D ε κ Q a hR).map
      (fun ν => Real.exp (-(Q.val.1 - a.val) / ε) * ν)
  let mergerRoots (Q : Merger U) :=
    (availableBottoms D Q).attach.val.bind (localRoots Q)
  let pool := ps.val.bind mergerRoots
  have hlocal : localRoots P b ≤ mergerRoots P :=
    Multiset.le_bind _ (Finset.mem_attach _ b)
  have hmerger : mergerRoots P ≤ pool := Multiset.le_bind _ (complete P)
  have hsort :
      (positiveReducedRoots A D ε κ P b hR).sort.map
          (fun ν => Real.exp (-(P.val.1 - b.val) / ε) * ν) = (localRoots P b).sort :=
    Multiset.map_sort _ _ _ _ (fun _ _ _ _ => (mul_le_mul_iff_right₀ (Real.exp_pos _)).symm)
  have hsub : (localRoots P b).sort.Sublist pool.sort :=
    List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
      (sorted_roots_order_embedding _ _ (hlocal.trans hmerger))
  change List.Sublist _ ((if D = ∅ then [0] else []) ++ pool.sort)
  rw [hsort]
  exact hsub.trans (List.sublist_append_right _ _)

/-- Pinning all minima strictly below a bottom preserves its roots and matches the same
scaled occurrences in both continuum spectra. -/
theorem strict_lower_pins_ordered_match {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) :
    let roots := fun ε D P b => exactReducedRoots A D ε (κ ε) P b (hR ε D)
    ∃ (ε₀ Ccmp c : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < Ccmp ∧ 0 < c ∧
      ∀ (P : Merger U) (b : Bottom ∅ P),
        let D := (Finset.univ : Pins U).filter fun m => U.U m.val < b.val
        let n := (minima U).card
        ∃ bD : Bottom D P, bD.val = b.val ∧
          activeChildren D P bD = activeChildren ∅ P b ∧
          relayChildren D P bD = relayChildren ∅ P b ∧
          (∀ ε : Spectral.Noise, roots ε D P bD = roots ε ∅ P b) ∧
          ∀ (ε : Spectral.Noise), (ε : ℝ) ≤ ε₀ →
            let L := (positiveReducedRoots A ∅ ε (κ ε) P b (hR ε ∅)).sort
            ∃ (i : Fin L.length ↪o Fin n) (j : Fin L.length ↪o Fin (n - D.card)),
              ∀ k : Fin L.length,
                let y := Real.exp (-(P.val.1 - b.val) / ε) * L.get k
                |minmaxValue A ∅ ε ⟨(i k).val + 1, Nat.succ_pos _⟩ - y| ≤
                    Ccmp * Real.exp (-c / ε) * y ∧
                  |minmaxValue A D ε ⟨(j k).val + 1, Nat.succ_pos _⟩ - y| ≤
                    Ccmp * Real.exp (-c / ε) * y := by
  intro roots
  obtain ⟨_, ε₀, Ccmp, c, _, hε₀, hε₁, hCcmp, hc, hcmp⟩ :=
    ordered_pool_comparison U A B κ hκ hR ps complete
  refine ⟨ε₀, Ccmp, c, hε₀, hε₁, hCcmp, hc, ?_⟩
  intro P b D n
  obtain ⟨bD, hb, ha, hr, hroots⟩ := (strict_lower_pins_exact_roots U A B κ hκ hR P b).2
  refine ⟨bD, hb, ha, hr, hroots, ?_⟩
  intro ε hε L
  let scale := fun ν : ℝ => Real.exp (-(P.val.1 - b.val) / ε) * ν
  let Λ := fun E : Pins U => pooledSpectrum B E ε ps complete (κ ε) (hκ ε) (hR ε E)
  have hpos : positiveReducedRoots A D ε (κ ε) P bD (hR ε D) =
      positiveReducedRoots A ∅ ε (κ ε) P b (hR ε ∅) :=
    congrArg (Multiset.filter (0 < ·)) (hroots ε)
  have hpinned : (L.map scale).Sublist (Λ D) := by
    simpa only [hpos, hb] using
      scaled_roots_sublist_pooled B D ε (κ ε) (hκ ε) (hR ε D) ps complete P bD
  have matchPool (E : Pins U) {m : ℕ} (hm : n - E.card = m)
      (hs : (L.map scale).Sublist (Λ E)) :
      ∃ i : Fin L.length ↪o Fin m, ∀ k : Fin L.length,
        |minmaxValue A E ε ⟨(i k).val + 1, Nat.succ_pos _⟩ - scale (L.get k)| ≤
          Ccmp * Real.exp (-c / ε) * scale (L.get k) := by
    obtain ⟨ι, hι⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hs
    obtain ⟨_, hlen, hbound⟩ := hcmp E ε hε
    let castMap := (Fin.castOrderIso (List.length_map (as := L) scale).symm).toOrderEmbedding
    let i := (castMap.comp ι).comp (Fin.castOrderIso (hlen.trans hm)).toOrderEmbedding
    refine ⟨i, fun k => ?_⟩
    have hget : (L.map scale).get (castMap k) = scale (L.get k) := by
      rw [List.get_eq_getElem, List.getElem_map]
      rfl
    rw [← hget, hι]
    exact (hbound (ι (castMap k))).1
  obtain ⟨i, hi⟩ := matchPool ∅ (m := n) (by simp only [Finset.card_empty, Nat.sub_zero])
    (scaled_roots_sublist_pooled B ∅ ε (κ ε) (hκ ε) (hR ε ∅) ps complete P b)
  obtain ⟨j, hj⟩ := matchPool D rfl hpinned
  exact ⟨i, j, fun k => ⟨hi k, hj k⟩⟩

open Classical in
/-- Count depths at most the cutoff from their individual multiplicities. -/
private theorem prefix_low_card {α : Type*} [Fintype α]
    (xs : Multiset (ℝ × ℝ)) (μ : α → WithTop ℝ) (s : ℝ)
    (hc : ∀ t : ℝ, t ≤ s → (xs.filter (fun x => x.1 = t)).card =
      (Finset.univ.filter (fun a => μ a = (t : WithTop ℝ))).card) :
    (xs.filter (fun x => x.1 ≤ s)).card =
      (Finset.univ.filter (fun a => μ a ≤ (s : WithTop ℝ))).card := by
  let left := xs.map (fun x => (x.1 : WithTop ℝ))
  let right := (Finset.univ : Finset α).val.map μ
  have he : left.filter (· ≤ (s : WithTop ℝ)) = right.filter (· ≤ (s : WithTop ℝ)) := by
    apply Multiset.ext.mpr
    intro t
    by_cases ht : t ≤ (s : WithTop ℝ)
    · lift t to ℝ using (ne_of_lt (ht.trans_lt (WithTop.coe_lt_top s)))
      rw [Multiset.count_filter_of_pos (p := (· ≤ (s : WithTop ℝ))) ht,
        Multiset.count_filter_of_pos (p := (· ≤ (s : WithTop ℝ))) ht]
      simpa only [left, right, Multiset.count_map, WithTop.coe_eq_coe,
        ← Finset.filter_val, Finset.card_val, eq_comm] using hc t (WithTop.coe_le_coe.mp ht)
    · simp only [Multiset.count_filter_of_neg (p := (· ≤ (s : WithTop ℝ))) ht]
  simpa only [left, right, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val,
    Function.comp_apply, WithTop.coe_le_coe, Finset.card_val] using
    congrArg Multiset.card he

open Classical in
/-- Deeper pins remove exactly their number of slots before a tested depth block. -/
theorem pinning_depth_prefix_count {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) (M : MergerLabelling U) :
    let tagged := fun ε D => taggedPositiveRoots A D ε (κ ε) ps (hR ε D)
    let block := fun (ε : Spectral.Noise) (D : Pins U) (s : ℝ) =>
      positiveDepthBlock A D ε (κ ε) ps (hR ε D) s
    let Λ := fun ε D => pooledSpectrum B D ε ps complete (κ ε) (hκ ε) (hR ε D)
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ ∀ (s : ℝ),
      (∃ m : Minimum U, depth M m = (s : WithTop ℝ)) →
      ∀ (D : Pins U), D ⊆ deeperMinima M s →
      ∀ (ε : Spectral.Noise), (ε : ℝ) ≤ ε₀ →
        let q := (Finset.univ.filter fun m : Minimum U => depth M m = (s : WithTop ℝ)).card
        let npre := (deeperMinima M s).card - D.card
        ∃ h : (block ε D s).length = q,
          zeroSlot D + ((tagged ε D).filter (fun x => s < x.1)).card = npre ∧
          ∀ j : Fin q, ∃ k : Fin (Λ ε D).length,
            k.val = npre + j.val ∧ (Λ ε D).get k =
              Real.exp (-s / ε) * (block ε D s).get ⟨j.val, h.symm ▸ j.isLt⟩ := by
  classical
  intro tagged block Λ
  obtain ⟨_, εcmp, _, _, _, hεcmp, hεcmp₁, _, _, hcmp⟩ :=
    ordered_pool_comparison U A B κ hκ hR ps complete
  obtain ⟨εsep, hεsep, _, hsep⟩ :=
    pooled_depth_separation U A B κ hκ hR ps complete
  refine ⟨min εcmp εsep, lt_min hεcmp hεsep,
    (min_le_left _ _).trans hεcmp₁, ?_⟩
  intro s hs D hD ε hε q npre
  have hpin := (pinning_depth_block_cardinality U A B κ hκ hR ps complete M s hs D hD).2
  have hmult := (unabsorbed_depth_multiplicities A B κ hκ hR ps complete M ε).2.1
  have hblock (E : Pins U) (t : ℝ) :
      (block ε E t).length = ((tagged ε E).filter (fun x => x.1 = t)).card := by
    change (positiveDepthBlock A E ε (κ ε) ps (hR ε E) t).length = _
    rw [positiveDepthBlock_eq_sort A E ε (κ ε) ps (hR ε E) t,
      Multiset.length_sort, Multiset.card_map]
  have hcounts (t : ℝ) (ht : t ≤ s) :
      ((tagged ε D).filter (fun x => x.1 = t)).card =
        (Finset.univ.filter (fun m : Minimum U => depth M m = (t : WithTop ℝ))).card :=
    (hblock D t).symm.trans ((hpin t ht ε).trans ((hblock ∅ t).trans (hmult t)))
  have hlen : (block ε D s).length = q :=
    (hblock D s).trans (hcounts s le_rfl)
  have hlow := prefix_low_card (tagged ε D) (depth M) s hcounts
  have htotal : zeroSlot D + (tagged ε D).card = (minima U).card - D.card := by
    have hrepr : Λ ε D = List.replicate (zeroSlot D) 0 ++
        ((tagged ε D).map (fun x => Real.exp (-x.1 / ε) * x.2)).sort :=
      pooled_spectrum_eq_sorted_tagged B D ε (κ ε) (hκ ε) ps complete (hR ε D)
    have ht := (hcmp D ε (hε.trans (min_le_left _ _))).2.1
    change (Λ ε D).length = _ at ht
    rwa [hrepr, List.length_append, List.length_replicate, Multiset.length_sort,
      Multiset.card_map] at ht
  have hparts := congrArg Multiset.card
    (Multiset.filter_add_not (fun x : ℝ × ℝ => s < x.1) (tagged ε D))
  simp only [Multiset.card_add, not_lt] at hparts
  rw [hlow] at hparts
  have hminparts := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Minimum U))) (fun m => (s : WithTop ℝ) < depth M m)
  simp only [not_lt, Finset.card_univ, Fintype.card_coe] at hminparts
  have hDcard : D.card ≤ (deeperMinima M s).card := Finset.card_le_card hD
  have hpref : zeroSlot D + ((tagged ε D).filter (fun x => s < x.1)).card = npre := by
    change (Finset.univ.filter (fun m => (s : WithTop ℝ) < depth M m)).card + _ = _
      at hminparts
    dsimp only [deeperMinima] at hDcard
    dsimp only [npre, deeperMinima]
    rw [← hparts, ← hminparts, ← Nat.add_assoc] at htotal
    rw [Nat.sub_add_comm hDcard] at htotal
    exact Nat.add_right_cancel htotal
  refine ⟨hlen, hpref, fun j => ?_⟩
  obtain ⟨k, hk, hv⟩ := positive_depth_block_pooled_offset B D ε (κ ε) (hκ ε)
    ps complete (hR ε D) (hsep D ε (hε.trans (min_le_right _ _))) s
      ⟨j.val, hlen.symm ▸ j.isLt⟩
  exact ⟨k, hk.trans (congrArg (· + j.val) hpref), hv⟩

open Classical in
/-- Absorbing all deeper minima places the tested depth block at the first continuum slots. -/
theorem absorbed_depth_block_comparison {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) (M : MergerLabelling U) :
    let block := fun (ε : Spectral.Noise) (D : Pins U) (s : ℝ) =>
      positiveDepthBlock A D ε (κ ε) ps (hR ε D) s
    ∃ (ε₀ Ccmp c : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < Ccmp ∧ 0 < c ∧
      ∀ s : ℝ, (∃ m : Minimum U, depth M m = (s : WithTop ℝ)) →
      ∀ (ε : Spectral.Noise), (ε : ℝ) ≤ ε₀ →
        let q := (Finset.univ.filter fun m : Minimum U => depth M m = (s : WithTop ℝ)).card
        let D := deeperMinima M s
        ∃ h : (block ε D s).length = q, ∀ j : Fin q,
          let y := Real.exp (-s / ε) * (block ε D s).get ⟨j.val, h.symm ▸ j.isLt⟩
          |minmaxValue A D ε ⟨j.val + 1, Nat.succ_pos _⟩ - y| ≤
            Ccmp * Real.exp (-c / ε) * y := by
  intro block
  obtain ⟨_, εcmp, Ccmp, c, _, hεcmp, hεcmp₁, hCcmp, hc, hcmp⟩ :=
    ordered_pool_comparison U A B κ hκ hR ps complete
  obtain ⟨εpre, hεpre, _, hpre⟩ :=
    pinning_depth_prefix_count U A B κ hκ hR ps complete M
  refine ⟨min εcmp εpre, Ccmp, c, lt_min hεcmp hεpre,
    (min_le_left _ _).trans hεcmp₁, hCcmp, hc, ?_⟩
  intro s hs ε hε q D
  obtain ⟨hlen, _, hslots⟩ :=
    hpre s hs D (Finset.Subset.refl _) ε (hε.trans (min_le_right _ _))
  refine ⟨hlen, fun j => ?_⟩
  obtain ⟨k, hk, hv⟩ := hslots j
  have hk' : k.val = j.val := by
    simpa only [D, Nat.sub_self, Nat.zero_add] using hk
  have hbound := ((hcmp D ε (hε.trans (min_le_left _ _))).2.2 k).1
  simpa only [hk', hv] using hbound

open Classical in
/-- Sorting the contributions from all bottoms at a fixed depth gives the depth block. -/
private theorem depth_block_eq_sorted_contributions {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (E : Pins U) (ε : Spectral.Noise) (κ : SeparatingSaddle U → ℝ)
    (ps : Finset (Merger U))
    (hR : ∀ (P : Merger U) (b : Bottom E P),
      IsUnit ((normalizedMergerStiffness P ε κ).submatrix
        (Subtype.val : RelayChild E P b → Child P) Subtype.val).det)
    (s : ℝ) :
    positiveDepthBlock A E ε κ ps hR s =
      (∑ P ∈ ps, ∑ b : Bottom E P,
        if P.val.1 - b.val = s then positiveReducedRoots A E ε κ P b hR else 0).sort := by
  dsimp only [normalizedMergerStiffness] at hR
  let roots (P : Merger U) (b : Bottom E P) := positiveReducedRoots A E ε κ P b hR
  rw [positiveDepthBlock_eq_sort, taggedPositiveRoots_eq_bind,
    ← bind_depthGroups_eq_filter_map E ps s roots]
  congr 1
  change (∑ g ∈ (depthGroups E ps s).attach, roots g.val.1.val g.val.2) = _
  rw [Finset.sum_attach _ (fun g : Σ P : ↥ps, Bottom E P.val => roots g.1.val g.2),
    depthGroups, Finset.sum_filter, Finset.sum_sigma]
  exact Finset.sum_attach ps
    (fun P => ∑ b : Bottom E P, if P.val.1 - b.val = s then roots P b else 0)

open Classical in
/-- At a merger tie, every single-pin root matches its ordered depth and continuum slots. -/
theorem tied_single_pin_ordered_match {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) (M : MergerLabelling U) :
    let block := fun (ε : Spectral.Noise) (D : Pins U) (s : ℝ) =>
      positiveDepthBlock A D ε (κ ε) ps (hR ε D) s
    let roots := fun ε D P b => exactReducedRoots A D ε (κ ε) P b (hR ε D)
    ∃ (ε₀ Ccmp c : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < Ccmp ∧ 0 < c ∧
      ∀ s : ℝ, (∃ m : Minimum U, depth M m = (s : WithTop ℝ)) →
      let D := deeperMinima M s
      let q := (Finset.univ.filter fun m : Minimum U => depth M m = (s : WithTop ℝ)).card
      ∀ (P : Merger U), MergerTie M s P →
      let Dpin := ({M.val.inherited P} : Pins U)
      ∃ (b : Bottom D P) (bpin : Bottom Dpin P),
        b.val = U.U (M.val.inherited P).val ∧ bpin.val = b.val ∧
          activeChildren D P b = activeChildren Dpin P bpin ∧
          relayChildren D P b = relayChildren Dpin P bpin ∧ P.val.1 - b.val = s ∧
          (∀ ε : Spectral.Noise, roots ε D P b = roots ε Dpin P bpin) ∧
          ∀ (ε : Spectral.Noise), (ε : ℝ) ≤ ε₀ →
            let L := (positiveReducedRoots A Dpin ε (κ ε) P bpin (hR ε Dpin)).sort
            ∃ (h : (block ε D s).length = q) (i : Fin L.length ↪o Fin q),
              ∀ k : Fin L.length,
                let x := L.get k
                let y := Real.exp (-s / ε) * x
                x = (block ε D s).get ⟨(i k).val, h.symm ▸ (i k).isLt⟩ ∧
                  |minmaxValue A D ε ⟨(i k).val + 1, Nat.succ_pos _⟩ - y| ≤
                    Ccmp * Real.exp (-c / ε) * y := by
  intro block roots
  obtain ⟨ε₀, Ccmp, c, hε₀, hε₁, hCcmp, hc, hcmp⟩ :=
    absorbed_depth_block_comparison U A B κ hκ hR ps complete M
  refine ⟨ε₀, Ccmp, c, hε₀, hε₁, hCcmp, hc, ?_⟩
  intro s hs D q P htie Dpin
  obtain ⟨b, bpin, hb, hbpin, ha, hr, hdepth, hroots⟩ :=
    tied_single_pin_exact_roots U A B κ hκ hR M s P htie
  refine ⟨b, bpin, hb, hbpin, ha, hr, hdepth, hroots, ?_⟩
  intro ε hε L
  obtain ⟨hlen, hbound⟩ := hcmp s hs ε hε
  let contribution (Q : Merger U) (a : Bottom D Q) :=
    if Q.val.1 - a.val = s then positiveReducedRoots A D ε (κ ε) Q a (hR ε D) else 0
  let pool := ∑ Q ∈ ps, ∑ a : Bottom D Q, contribution Q a
  have hpos : positiveReducedRoots A Dpin ε (κ ε) P bpin (hR ε Dpin) =
      positiveReducedRoots A D ε (κ ε) P b (hR ε D) :=
    (congrArg (Multiset.filter (0 < ·)) (hroots ε)).symm
  have hlocal : positiveReducedRoots A D ε (κ ε) P b (hR ε D) ≤
      ∑ a : Bottom D P, contribution P a := by
    have h := Finset.single_le_sum (f := contribution P)
      (fun _ _ => zero_le) (Finset.mem_univ b)
    simpa only [contribution, ite_eq_left hdepth] using h
  have hpool : (∑ a : Bottom D P, contribution P a) ≤ pool :=
    Finset.single_le_sum (f := fun Q => ∑ a : Bottom D Q, contribution Q a)
      (fun _ _ => zero_le) (complete P)
  have hblock : block ε D s = pool.sort :=
    depth_block_eq_sorted_contributions A D ε (κ ε) ps (hR ε D) s
  obtain ⟨ι, hι⟩ := sorted_roots_order_embedding _ pool (hpos.le.trans (hlocal.trans hpool))
  have hlenPool : pool.sort.length = q := hblock.symm ▸ hlen
  let i := ι.comp (Fin.castOrderIso hlenPool).toOrderEmbedding
  refine ⟨hlen, i, fun k => ?_⟩
  have hget : L.get k = (block ε D s).get ⟨(i k).val, hlen.symm ▸ (i k).isLt⟩ := by
    simpa only [List.get_eq_getElem, hblock, L, i, OrderEmbedding.coe_comp,
      Function.comp_apply, OrderIso.coe_toOrderEmbedding, Fin.coe_orderIso_apply] using hι k
  refine ⟨hget, ?_⟩
  rw [hget]
  exact hbound (i k)

open Classical in
/-- Deeper pins preserve a depth block when every tied inherited minimum stays free. -/
private theorem depth_block_eq_of_tied_inherited_free {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) (M : MergerLabelling U)
    (s : ℝ) (hs : ∃ m : Minimum U, depth M m = (s : WithTop ℝ))
    (D : Pins U) (hD : D ⊆ deeperMinima M s)
    (hfree : ∀ P, MergerTie M s P → M.val.inherited P ∉ D) (ε : Spectral.Noise) :
    positiveDepthBlock A ∅ ε (κ ε) ps (hR ε ∅) s =
      positiveDepthBlock A D ε (κ ε) ps (hR ε D) s := by
  dsimp only [normalizedMergerStiffness] at hR
  let roots (E : Pins U) (P : Merger U) (b : Bottom E P) :=
    positiveReducedRoots A E ε (κ ε) P b (hR ε E)
  let contribution (E : Pins U) (P : Merger U) (b : Bottom E P) :=
    if P.val.1 - b.val = s then roots E P b else 0
  let block (E : Pins U) := ∑ P ∈ ps, ∑ b, contribution E P b
  have hblock (E : Pins U) :
      positiveDepthBlock A E ε (κ ε) ps (hR ε E) s = (block E).sort := by
    exact depth_block_eq_sorted_contributions A E ε (κ ε) ps (hR ε E) s
  obtain ⟨_, qs, hnodup, hdesc, hcomplete, _⟩ := M.property
  obtain ⟨_, _, _, _, hchild, _⟩ :=
    mergerLabelling_descending_invariant M qs ⟨hnodup, hdesc, hcomplete⟩
  have hmatch (P : Merger U) (b : Bottom ∅ P) (hb : contribution ∅ P b ≠ 0) :
      ∃ bD : Bottom D P, bD.val = b.val ∧ contribution ∅ P b = contribution D P bD := by
    have hdepth : P.val.1 - b.val = s := by
      by_contra hn
      exact hb (ite_eq_right hn)
    obtain ⟨_, _, havail, hindices⟩ :=
      bottom_pinning U M s hs D hD P b hdepth.le
    have hdeleted : (activeChildren ∅ P b).filter
        (fun v => M.val.inherited P ∈ D ∧ (M.val.inherited P).val ∈ v.val) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨ha, hpin, hmv⟩ := Finset.mem_filter.mp hv
      have hvb := (Finset.mem_filter.mp ha).2.1
      have hrep := ((hchild P v).2.2.2 hmv).1
      have hbottom : b.val = U.U (M.val.inherited P).val :=
        hvb.symm.trans ((hchild P v).2.1.symm.trans (congrArg (fun m => U.U m.val) hrep))
      have hpos : (roots ∅ P b).card ≠ 0 := by
        intro hz
        apply hb
        simpa only [contribution, hdepth, ite_true] using Multiset.card_eq_zero.mp hz
      have hchoice := (tie_pin_choice U A B κ hκ hR M s hs P b hbottom hdepth).2 ε
      exact hfree P (hchoice.1.mp hpos) hpin
    simp only [hdeleted, Finset.sdiff_empty] at havail hindices
    let bD : Bottom D P := ⟨b.val, havail.mpr (available_children_partition ∅ P b).1⟩
    obtain ⟨ha, hr⟩ := hindices bD rfl
    refine ⟨bD, rfl, ?_⟩
    simp only [contribution, show bD.val = b.val from rfl, hdepth, ite_true]
    change positiveReducedRoots A ∅ ε (κ ε) P b (hR ε ∅) =
      positiveReducedRoots A D ε (κ ε) P bD (hR ε D)
    simpa only [positiveReducedRoots_eq_filter] using
      congrArg (fun xs : Multiset ℝ => xs.filter (0 < ·))
        (exact_reduced_roots_eq_of_index_sets A ε (κ ε) P ∅ D b bD
          (hR ε ∅) (hR ε D) rfl ha.symm hr.symm)
  -- Match the nonempty contributions injectively by bottom value, preserving multiplicity.
  have hle : block ∅ ≤ block D := by
    apply Finset.sum_le_sum
    intro P _
    rw [← Finset.sum_filter_ne_zero (f := contribution ∅ P) Finset.univ,
      ← Finset.sum_coe_sort]
    let supported := Finset.univ.filter fun b => contribution ∅ P b ≠ 0
    have hsurvive (b : ↥supported) := hmatch P b.val (Finset.mem_filter.mp b.property).2
    choose lift hlift hcontribution using hsurvive
    refine Finset.sum_le_sum_of_injOn lift ?_ (Finset.subset_univ _) ?_ (fun _ _ _ => zero_le)
    · intro a _ b _ hab
      exact Subtype.ext (Subtype.ext ((hlift a).symm.trans
        ((congrArg Subtype.val hab).trans (hlift b))))
    · exact fun b _ => (hcontribution b).le
  have hcard := (pinning_depth_block_cardinality U A B κ hκ hR ps complete M s hs D
    hD).2 s le_rfl ε
  dsimp only at hcard
  rw [hblock D, hblock ∅, Multiset.length_sort, Multiset.length_sort] at hcard
  rw [hblock ∅, hblock D, Multiset.eq_of_le_of_card_le hle hcard.le]

open Classical in
/-- Compare continuum slots when deeper pins leave every tied inherited minimum free. -/
private theorem absorption_match_of_tied_inherited_free {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) (M : MergerLabelling U) :
    ∃ (ε₀ Ccmp c : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < Ccmp ∧ 0 < c ∧
      ∀ s : ℝ, (∃ m : Minimum U, depth M m = (s : WithTop ℝ)) →
      ∀ (D : Pins U), D ⊆ deeperMinima M s →
        (∀ P, MergerTie M s P → M.val.inherited P ∉ D) →
        let q := (Finset.univ.filter fun m : Minimum U => depth M m = (s : WithTop ℝ)).card
        let l := (deeperMinima M s).card
        let r := (deeperMinima M s \ D).card
        ∀ (j : Fin q) (ε : Spectral.Noise), (ε : ℝ) ≤ ε₀ →
          let value := minmaxValue A ∅ ε ⟨l + j.val + 1, Nat.succ_pos _⟩
          |minmaxValue A D ε ⟨r + j.val + 1, Nat.succ_pos _⟩ - value| ≤
            Ccmp * Real.exp (-c / ε) * value := by
  obtain ⟨_, εcmp, C, c, _, hεcmp, hεcmp₁, hC, hc, hcmp⟩ :=
    ordered_pool_comparison U A B κ hκ hR ps complete
  obtain ⟨εpre, hεpre, _, hpre⟩ := pinning_depth_prefix_count U A B κ hκ hR ps complete M
  let εsmall := c / (2 * C)
  have hεsmall : 0 < εsmall := div_pos hc (by positivity)
  refine ⟨min (min εcmp εpre) εsmall, 4 * C, c, lt_min (lt_min hεcmp hεpre) hεsmall,
    ((min_le_left _ _).trans (min_le_left _ _)).trans hεcmp₁, by positivity, hc, ?_⟩
  intro s hs D hD hfree q l r j ε hε value
  have hε₁ : (ε : ℝ) ≤ εcmp := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₂ : (ε : ℝ) ≤ εpre := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨hfull, _, hslotsFull⟩ := hpre s hs ∅ (Finset.empty_subset _) ε hε₂
  obtain ⟨hpinned, _, hslotsPinned⟩ := hpre s hs D hD ε hε₂
  obtain ⟨i, hi, hvi⟩ := hslotsFull j
  obtain ⟨k, hk, hvk⟩ := hslotsPinned j
  have hi' : i.val = l + j.val := by simpa only [l, Finset.card_empty, Nat.sub_zero] using hi
  have hk' : k.val = r + j.val := by
    simpa only [r, Finset.card_sdiff_of_subset hD] using hk
  have hblock := depth_block_eq_of_tied_inherited_free U A B κ hκ hR ps complete M s hs
    D hD hfree ε
  let jFull : Fin (positiveDepthBlock A ∅ ε (κ ε) ps (hR ε ∅) s).length :=
    ⟨j.val, hfull.symm ▸ j.isLt⟩
  let y := Real.exp (-s / ε) * (positiveDepthBlock A ∅ ε (κ ε) ps (hR ε ∅) s).get jFull
  have hvk' : (pooledSpectrum B D ε ps complete (κ ε) (hκ ε) (hR ε D)).get k = y :=
    hvk.trans (congrArg (Real.exp (-s / ε) * ·) (List.get_of_eq hblock jFull).symm)
  let err := C * Real.exp (-c / ε)
  have hfullErr : |value - y| ≤ err * y := by
    simpa only [hi', hvi] using ((hcmp ∅ ε hε₁).2.2 i).1
  have hpinnedErr : |minmaxValue A D ε ⟨r + j.val + 1, Nat.succ_pos _⟩ - y| ≤ err * y := by
    simpa only [hk', hvk'] using ((hcmp D ε hε₁).2.2 k).1
  -- Shrink the window to make the unpinned continuum value at least half the common root.
  have herr : 0 < err := mul_pos hC (Real.exp_pos _)
  have hsmall : err ≤ 1 / 2 := by
    have hdecay : Real.exp (-c / ε) ≤ (ε : ℝ) / c := by
      simpa only [neg_div, Nat.factorial_one, Nat.cast_one, pow_one, one_div_div] using
        TauCeti.exp_neg_le_factorial_div_pow (div_pos hc ε.property.1) 1
    have hε₃ : (ε : ℝ) ≤ c / (2 * C) := hε.trans (min_le_right _ _)
    have hm := (le_div_iff₀ (mul_pos (by norm_num) hC)).mp hε₃
    calc
      err ≤ C * ((ε : ℝ) / c) := mul_le_mul_of_nonneg_left hdecay hC.le
      _ ≤ 1 / 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hc]
        linarith only [hm]
  have hy : 0 ≤ y := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hfullErr) herr
  have hyValue : y ≤ 2 * value := by
    linarith only [(abs_le.mp hfullErr).1, mul_le_mul_of_nonneg_right hsmall hy]
  calc
    _ ≤ |minmaxValue A D ε ⟨r + j.val + 1, Nat.succ_pos _⟩ - y| + |y - value| :=
      abs_sub_le _ _ _
    _ ≤ err * y + err * y := add_le_add hpinnedErr (by simpa only [abs_sub_comm] using hfullErr)
    _ ≤ (4 * C) * Real.exp (-c / ε) * value := by
      calc
        _ ≤ err * (2 * value) + err * (2 * value) :=
          add_le_add (mul_le_mul_of_nonneg_left hyValue herr.le)
            (mul_le_mul_of_nonneg_left hyValue herr.le)
        _ = _ := by dsimp only [err]; ring

open Classical in
/-- At an untied depth, the absorbed and full continuum slots agree exponentially relatively. -/
theorem absorption_match_of_no_tie {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) (M : MergerLabelling U) :
    ∃ (ε₀ Ccmp c : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < Ccmp ∧ 0 < c ∧
      ∀ s : ℝ, (∃ m : Minimum U, depth M m = (s : WithTop ℝ)) →
        (¬ ∃ P, MergerTie M s P) →
        let q := (Finset.univ.filter fun m : Minimum U => depth M m = (s : WithTop ℝ)).card
        let l := (deeperMinima M s).card
        let D := deeperMinima M s
        ∀ (j : Fin q) (ε : Spectral.Noise), (ε : ℝ) ≤ ε₀ →
          let value := minmaxValue A ∅ ε ⟨l + j.val + 1, Nat.succ_pos _⟩
          |minmaxValue A D ε ⟨j.val + 1, Nat.succ_pos _⟩ - value| ≤
            Ccmp * Real.exp (-c / ε) * value := by
  obtain ⟨ε₀, Ccmp, c, hε₀, hε₀₁, hCcmp, hc, hmatch⟩ :=
    absorption_match_of_tied_inherited_free U A B κ hκ hR ps complete M
  refine ⟨ε₀, Ccmp, c, hε₀, hε₀₁, hCcmp, hc, ?_⟩
  intro s hs htie q l D j ε hε value
  simpa only [D, Finset.sdiff_self, Finset.card_empty, Nat.zero_add] using
    hmatch s hs D (Finset.Subset.refl _) (fun P hP => (htie ⟨P, hP⟩).elim) j ε hε

open Classical in
/-- Correcting tied inherited pins preserves the full depth block at the corrected offset. -/
theorem tie_corrected_absorption_match {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) (M : MergerLabelling U) :
    ∃ (ε₀ Ccmp c : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < Ccmp ∧ 0 < c ∧
      ∀ s : ℝ, (∃ m : Minimum U, depth M m = (s : WithTop ℝ)) →
        let q := (Finset.univ.filter fun m : Minimum U => depth M m = (s : WithTop ℝ)).card
        let l := (deeperMinima M s).card
        let D := tieCorrectedMinima M s
        let r := (deeperMinima M s \ D).card
        ∀ (j : Fin q) (ε : Spectral.Noise), (ε : ℝ) ≤ ε₀ →
          let value := minmaxValue A ∅ ε ⟨l + j.val + 1, Nat.succ_pos _⟩
          |minmaxValue A D ε ⟨r + j.val + 1, Nat.succ_pos _⟩ - value| ≤
            Ccmp * Real.exp (-c / ε) * value := by
  obtain ⟨ε₀, Ccmp, c, hε₀, hε₀₁, hCcmp, hc, hmatch⟩ :=
    absorption_match_of_tied_inherited_free U A B κ hκ hR ps complete M
  refine ⟨ε₀, Ccmp, c, hε₀, hε₀₁, hCcmp, hc, ?_⟩
  intro s hs q l D r j ε hε value
  have hD : D ⊆ deeperMinima M s := Finset.filter_subset _ _
  have hfree (P : Merger U) (hP : MergerTie M s P) : M.val.inherited P ∉ D := by
    intro hm
    exact (Finset.mem_filter.mp hm).2 ⟨P, hP, rfl⟩
  exact hmatch s hs D hD hfree j ε hε

open Classical Filter in
/-- The total normalized root loss over a depth containing a tie has a positive limit. -/
private theorem depth_block_trace_loss {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) (M : MergerLabelling U)
    (s : ℝ) (hs : ∃ m : Minimum U, depth M m = (s : WithTop ℝ))
    (P₀ : Merger U) (htie : MergerTie M s P₀) :
    ∃ η : ℝ, 0 < η ∧ Tendsto (fun ε : Spectral.Noise =>
      (positiveDepthBlock A ∅ ε (κ ε) ps (hR ε ∅) s).sum -
        (positiveDepthBlock A (deeperMinima M s) ε (κ ε) ps
          (hR ε (deeperMinima M s)) s).sum)
      (comap Subtype.val (nhdsWithin (0 : ℝ) (Set.Ioi 0))) (nhds η) := by
  let D := deeperMinima M s
  let F := comap (Subtype.val : Spectral.Noise → ℝ) (nhdsWithin 0 (Set.Ioi 0))
  let roots (ε : Spectral.Noise) (E : Pins U) (P : Merger U) (b : Bottom E P) :=
    positiveReducedRoots A E ε (κ ε) P b (hR ε E)
  let groupSum (ε : Spectral.Noise) (E : Pins U) (P : Merger U) :=
    ∑ b : Bottom E P, if P.val.1 - b.val = s then (roots ε E P b).sum else 0
  have hsum (ε : Spectral.Noise) (E : Pins U) :
      (positiveDepthBlock A E ε (κ ε) ps (hR ε E) s).sum = ∑ P ∈ ps, groupSum ε E P := by
    rw [depth_block_eq_sorted_contributions, ← Multiset.sum_coe, Multiset.sort_eq]
    change Multiset.sumAddMonoidHom _ = _
    simp only [map_sum, groupSum]
    apply Finset.sum_congr rfl
    intro P _
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> rfl
  have hsingle (ε : Spectral.Noise) (E : Pins U) (P : Merger U)
      (b : Bottom E P) (hb : P.val.1 - b.val = s) :
      groupSum ε E P = (roots ε E P b).sum := by
    dsimp only [groupSum]
    rw [Finset.sum_eq_single b, ite_eq_left hb]
    · intro a _ hne
      exact ite_eq_right (fun ha => hne (Subtype.ext (sub_right_inj.mp (ha.trans hb.symm))))
    · exact fun hn => (hn (Finset.mem_univ _)).elim
  have hzero (ε : Spectral.Noise) (E : Pins U) (P : Merger U)
      (hb : ∀ b : Bottom E P, P.val.1 - b.val ≠ s) : groupSum ε E P = 0 :=
    Finset.sum_eq_zero fun b _ => ite_eq_right (hb b)
  have hsub :=
    (pinning_depth_block_cardinality U A B κ hκ hR ps complete M s hs D le_rfl).1
  obtain ⟨_, qs, hnodup, hdesc, hcomplete, _⟩ := M.property
  obtain ⟨_, _, _, _, hchild, _⟩ :=
    mergerLabelling_descending_invariant M qs ⟨hnodup, hdesc, hcomplete⟩
  have hcancel (P : Merger U) (hn : ¬ MergerTie M s P) (ε : Spectral.Noise) :
      groupSum ε ∅ P = groupSum ε D P := by
    by_cases h : ∃ b : Bottom ∅ P, P.val.1 - b.val = s
    · obtain ⟨b, hb⟩ := h
      let deleted := (activeChildren ∅ P b).filter
        (fun v => M.val.inherited P ∈ D ∧ (M.val.inherited P).val ∈ v.val)
      obtain ⟨_, _, havail, hindices⟩ := bottom_pinning U M s hs D le_rfl P b hb.le
      change (b.val ∈ availableBottoms D P ↔ (activeChildren ∅ P b \ deleted).Nonempty)
        at havail
      rw [hsingle ε ∅ P b hb]
      by_cases hdel : deleted.Nonempty
      · -- A deleted coordinate at an untied lowest bottom is the entire active group.
        have hdelcard := Finset.card_pos.mpr hdel
        obtain ⟨v, hv⟩ := hdel
        obtain ⟨ha, _, hmv⟩ := Finset.mem_filter.mp hv
        have hvb := (Finset.mem_filter.mp ha).2.1
        have hrep := ((hchild P v).2.2.2 hmv).1
        have hbottom : b.val = U.U (M.val.inherited P).val :=
          hvb.symm.trans ((hchild P v).2.1.symm.trans (congrArg (fun m => U.U m.val) hrep))
        have hcard : (roots ε ∅ P b).card = 0 := by
          by_contra hc
          exact hn (((tie_pin_choice U A B κ hκ hR M s hs P b hbottom hb).2 ε).1.mp hc)
        have hg := (available_children_partition ∅ P b).2.2.2.2.2.1.mpr
          ⟨by simp, fun w => hvb ▸ ((hchild P v).2.2.2 hmv).2 w⟩
        have hc := (unabsorbed_depth_multiplicities A B κ hκ hR ps complete M ε).1 P b
        change (roots ε ∅ P b).card = _ at hc
        rw [hcard, ite_eq_left hg, Fintype.card_coe] at hc
        have he : deleted = activeChildren ∅ P b :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
            ((Nat.le_of_sub_eq_zero hc.symm).trans hdelcard)
        have hmissing : b.val ∉ availableBottoms D P := by
          rw [havail, he, Finset.sdiff_self]
          exact Finset.not_nonempty_empty
        rw [Multiset.card_eq_zero.mp hcard, Multiset.sum_zero]
        exact (hzero ε D P fun a ha' =>
          hmissing ((sub_right_inj.mp (ha'.trans hb.symm)) ▸ a.property)).symm
      · have he := Finset.not_nonempty_iff_eq_empty.mp hdel
        have hmem := havail.mpr (by
          rw [he, Finset.sdiff_empty]
          exact (available_children_partition ∅ P b).1)
        let bD : Bottom D P := ⟨b.val, hmem⟩
        obtain ⟨ha, hr⟩ := hindices bD rfl
        change activeChildren D P bD = activeChildren ∅ P b \ deleted at ha
        rw [he, Finset.sdiff_empty] at ha
        have heq := exact_reduced_roots_eq_of_index_sets A ε (κ ε) P D ∅ bD b
          (hR ε D) (hR ε ∅) rfl ha hr
        rw [hsingle ε D P bD hb]
        exact congrArg (fun xs : Multiset ℝ => (xs.filter (0 < ·)).sum) heq.symm
    · exact (hzero ε ∅ P (fun b hb => h ⟨b, hb⟩)).trans
        (hzero ε D P (fun b hb => h ⟨⟨b.val, hsub P b.property⟩, hb⟩)).symm
  have hlimit (P : Merger U) : ∃ η : ℝ, 0 ≤ η ∧ (MergerTie M s P → 0 < η) ∧
      Tendsto (fun ε => groupSum ε ∅ P - groupSum ε D P) F (nhds η) := by
    by_cases h : MergerTie M s P
    · obtain ⟨b, bD, _, _, hbD, hb, _, htrace, η, hη, hlim⟩ :=
        tied_group_trace_loss U A B κ hκ hR M s P h
      refine ⟨η, hη.le, fun _ => hη, hlim.congr fun ε => ?_⟩
      rw [hsingle ε ∅ P b hb, hsingle ε D P bD (by rw [hbD, hb])]
      exact (htrace ε).symm
    · refine ⟨0, le_rfl, fun hn => (h hn).elim, tendsto_const_nhds.congr fun ε => ?_⟩
      rw [hcancel P h ε, sub_self]
  choose η hη hpositive htendsto using hlimit
  refine ⟨∑ P ∈ ps, η P, (hpositive P₀ htie).trans_le
    (Finset.single_le_sum (fun P _ => hη P) (complete P₀)), ?_⟩
  refine (tendsto_finsetSum ps (fun P _ => htendsto P)).congr (fun ε => ?_)
  rw [hsum, hsum, Finset.sum_sub_distrib]

open Classical Filter in
/-- A tie at a realized depth rules out slotwise exponential agreement after deeper pinning. -/
theorem no_absorption_match_at_tie {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) (M : MergerLabelling U) :
    ∀ s : ℝ, (∃ m : Minimum U, depth M m = (s : WithTop ℝ)) →
      (∃ P, MergerTie M s P) →
      ¬ (∃ (ε₀ Ccmp c : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < Ccmp ∧ 0 < c ∧
        let q := (Finset.univ.filter fun m : Minimum U => depth M m = (s : WithTop ℝ)).card
        let l := (deeperMinima M s).card
        let D := deeperMinima M s
        ∀ (j : Fin q) (ε : Spectral.Noise), (ε : ℝ) ≤ ε₀ →
          let value := minmaxValue A ∅ ε ⟨l + j.val + 1, Nat.succ_pos _⟩
          |minmaxValue A D ε ⟨j.val + 1, Nat.succ_pos _⟩ - value| ≤
            Ccmp * Real.exp (-c / ε) * value) := by
  intro s hs ⟨P₀, htie⟩ ⟨ε₀, C₀, c₀, hε₀, _, hC₀, hc₀, hmatch⟩
  let D := deeperMinima M s
  let q := (Finset.univ.filter fun m : Minimum U => depth M m = (s : WithTop ℝ)).card
  let block (ε : Spectral.Noise) (E : Pins U) :=
    positiveDepthBlock A E ε (κ ε) ps (hR ε E) s
  obtain ⟨η, hη, htrace⟩ :=
    depth_block_trace_loss U A B κ hκ hR ps complete M s hs P₀ htie
  obtain ⟨_, εcmp, C, c, _, hεcmp, _, hC, hc, hcmp⟩ :=
    ordered_pool_comparison U A B κ hκ hR ps complete
  obtain ⟨εpre, hεpre, _, hpre⟩ := pinning_depth_prefix_count U A B κ hκ hR ps complete M
  obtain ⟨ρ⟩ := exists_tree_representatives (U := U)
  let ends := fun P : Merger U => MergerEndpoints.canonical P
  obtain ⟨_, _, δ, _, u, _, _, hδ, _, _, hu, hpool⟩ :=
    leaf_spectrum_relative_to_pool A B κ hκ hR ps complete ρ ends
  let F := comap (Subtype.val : Spectral.Noise → ℝ) (nhdsWithin 0 (Set.Ioi 0))
  have hcoe : Tendsto (Subtype.val : Spectral.Noise → ℝ) F
      (nhdsWithin 0 (Set.Ioi 0)) := tendsto_comap
  have : NeBot F := comap_coe_neBot_of_le_principal (s := Spectral.Noise)
    (le_principal_iff.mpr (Ioc_mem_nhdsGT zero_lt_one))
  have hdecay {r : ℝ} (hr : 0 < r) :
      Tendsto (fun ε : Spectral.Noise => Real.exp (-r / ε)) F (nhds 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, neg_mul] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_inv_nhdsGT_zero.const_mul_atTop hr)).comp hcoe
  let error (ε : Spectral.Noise) :=
    2 * C * Real.exp (-c / ε) * u + C₀ * Real.exp (-c₀ / ε) * ((1 + C) * u)
  have herror : Tendsto (fun ε => (q : ℝ) * error ε) F (nhds 0) := by
    simpa only [error, mul_zero, zero_mul, add_zero] using
      ((((hdecay hc).const_mul (2 * C)).mul_const u).add
        (((hdecay hc₀).const_mul C₀).mul_const ((1 + C) * u))).const_mul (q : ℝ)
  have hwindow (r : ℝ) (hr : 0 < r) : ∀ᶠ ε : Spectral.Noise in F, (ε : ℝ) ≤ r :=
    hcoe.eventually (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hr))
  apply (not_le_of_gt hη)
  refine le_of_tendsto_of_tendsto htrace herror ?_
  filter_upwards [hwindow ε₀ hε₀, hwindow εcmp hεcmp, hwindow εpre hεpre, hwindow δ hδ]
    with ε hε₀' hεcmp' hεpre' hδ'
  obtain ⟨hfull, _, hslotsFull⟩ := hpre s hs ∅ (Finset.empty_subset _) ε hεpre'
  obtain ⟨hpinned, _, hslotsPinned⟩ := hpre s hs D le_rfl ε hεpre'
  let x (j : Fin q) := (block ε ∅).get ⟨j.val, hfull.symm ▸ j.isLt⟩
  let y (j : Fin q) := (block ε D).get ⟨j.val, hpinned.symm ▸ j.isLt⟩
  have hsum (E : Pins U) (h : (block ε E).length = q) :
      (∑ j : Fin q, (block ε E).get ⟨j.val, h.symm ▸ j.isLt⟩) = (block ε E).sum := by
    rw [← Fin.sum_univ_getElem]
    exact (finCongr h.symm).sum_comp (block ε E).get
  change (block ε ∅).sum - (block ε D).sum ≤ _
  rw [← hsum ∅ hfull, ← hsum D hpinned, ← Finset.sum_sub_distrib]
  calc
    ∑ j : Fin q, (x j - y j) ≤ ∑ _j : Fin q, error ε := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨i, hi, hvi⟩ := hslotsFull j
      obtain ⟨k, hk, hvk⟩ := hslotsPinned j
      have hi' : i.val = D.card + j.val := by
        simpa only [D, Finset.card_empty, Nat.sub_zero] using hi
      have hk' : k.val = j.val := by
        simpa only [D, Nat.sub_self, Nat.zero_add] using hk
      let a := Real.exp (-s / ε)
      let e := C * Real.exp (-c / ε)
      let e₀ := C₀ * Real.exp (-c₀ / ε)
      let full := minmaxValue A ∅ ε ⟨D.card + j.val + 1, Nat.succ_pos _⟩
      let pinned := minmaxValue A D ε ⟨j.val + 1, Nat.succ_pos _⟩
      have hroot (E : Pins U) (t : Fin (block ε E).length) : (block ε E).get t ≤ u := by
        have hm := List.get_mem (block ε E) t
        change (positiveDepthBlock A E ε (κ ε) ps (hR ε E) s).get t ∈ _ at hm
        rw [show block ε E = _ from positiveDepthBlock_eq_sort A E ε (κ ε) ps (hR ε E) s]
          at hm
        obtain ⟨p, hp, heq⟩ := Multiset.mem_map.mp ((Multiset.mem_sort (· ≤ ·)).mp hm)
        rw [← heq]
        obtain ⟨_, _, _, hbounds⟩ := hpool E ε hδ'
        exact (hbounds p (Multiset.mem_filter.mp hp).1).2
      have ha : 0 < a := Real.exp_pos _
      have he : 0 ≤ e := mul_nonneg hC.le (Real.exp_pos _).le
      have he₀ : 0 ≤ e₀ := mul_nonneg hC₀.le (Real.exp_pos _).le
      have heC : e ≤ C := mul_le_of_le_one_right hC.le
        (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
          ε.property.1.le))
      have hx : a * x j ≤ a * u := mul_le_mul_of_nonneg_left (hroot ∅ _) ha.le
      have hy : a * y j ≤ a * u := mul_le_mul_of_nonneg_left (hroot D _) ha.le
      have hf : |full - a * x j| ≤ e * (a * x j) := by
        simpa only [hi', hvi] using ((hcmp ∅ ε hεcmp').2.2 i).1
      have hp : |pinned - a * y j| ≤ e * (a * y j) := by
        simpa only [hk', hvk] using ((hcmp D ε hεcmp').2.2 k).1
      have hm : |pinned - full| ≤ e₀ * full := hmatch j ε hε₀'
      have hfullUpper : full ≤ (1 + C) * (a * u) := by
        have hprod := (mul_le_mul_of_nonneg_left hx he).trans
          (mul_le_mul_of_nonneg_right heC (mul_nonneg ha.le hu.le))
        linarith only [(abs_le.mp hf).2, hprod, hx]
      apply le_of_mul_le_mul_left _ ha
      calc
        a * (x j - y j) ≤ e * (a * x j) + e₀ * full + e * (a * y j) := by
          rw [mul_sub]
          linarith only [(abs_le.mp hf).1, (abs_le.mp hm).1, (abs_le.mp hp).2]
        _ ≤ e * (a * u) + e₀ * ((1 + C) * (a * u)) + e * (a * u) :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx he)
            (mul_le_mul_of_nonneg_left hfullUpper he₀)) (mul_le_mul_of_nonneg_left hy he)
        _ = a * error ε := by dsimp only [error, e, e₀]; ring
    _ = (q : ℝ) * error ε := by simp only [Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]

end EyringKramer.Multiwell.Hierarchy
