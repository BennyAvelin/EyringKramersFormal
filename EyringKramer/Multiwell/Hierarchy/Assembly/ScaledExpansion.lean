/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.PooledSpectrum
public import EyringKramer.Multiwell.Hierarchy.Foundations.ExactRoots
public import EyringKramer.Multiwell.Hierarchy.Network.MergerForms
public import EyringKramer.Multiwell.Hierarchy.Perturbation.JetCalculus
public import EyringKramer.Multiwell.Hierarchy.Perturbation.FirstSplitting
import EyringKramer.Multiwell.Hierarchy.Assembly.OrderedComparison
import EyringKramer.Multiwell.Hierarchy.Network.ExactRootBlocks
import EyringKramer.Multiwell.Hierarchy.Network.GroupPencils
import EyringKramer.Multiwell.Hierarchy.Perturbation.DepthBlocks
import EyringKramer.Multiwell.Hierarchy.Perturbation.OrientedEndpoints
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds

/-! # Scaled continuum errors at each depth -/

public section

namespace EyringKramer.Multiwell.Hierarchy

open Classical in
/-- The scaled continuum error is exponentially small relative to the normalized root
and bounded by every prescribed power of the noise on a common window. -/
theorem scaled_pool_error {d : ℕ} (U : MorsePotential d) (A : MinimumBallFamily U)
    (B : SaddleBoxFamily A) (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) :
    let tagged := fun ε D => taggedPositiveRoots A D ε (κ ε) ps (hR ε D)
    let L := fun (ε : Spectral.Noise) (D : Pins U) (s : ℝ) =>
      positiveDepthBlock A D ε (κ ε) ps (hR ε D) s
    ∃ ε₀ Ccmp c : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < Ccmp ∧ 0 < c ∧
      ∀ N : ℕ, ∃ CN : ℝ, 0 < CN ∧ ∀ (D : Pins U) (s : ℝ) (ε : Spectral.Noise),
        (ε : ℝ) ≤ ε₀ → ∀ j : Fin (L ε D s).length,
          let i := zeroSlot D + ((tagged ε D).filter (fun x => s < x.1)).card + j.val
          let ν := (L ε D s).get j
          let E := |Real.exp (s / ε) * minmaxValue A D ε ⟨i + 1, Nat.succ_pos _⟩ - ν|
          E ≤ Ccmp * Real.exp (-c / ε) * ν ∧ E ≤ CN * (ε : ℝ) ^ (N + 1) := by
  intro tagged L
  obtain ⟨_, εcmp, Ccmp, c, _, hεcmp, hεcmp₁, hCcmp, hc, hcmp⟩ :=
    ordered_pool_comparison U A B κ hκ hR ps complete
  obtain ⟨εsep, hεsep, _, hsep⟩ := pooled_depth_separation U A B κ hκ hR ps complete
  obtain ⟨_, K, εroot, _, hK, hεroot, _, hroot⟩ :=
    positive_group_spectrum_bounds A B κ hκ hR MergerEndpoints.canonical
  refine ⟨min εcmp (min εsep εroot), Ccmp, c, lt_min hεcmp (lt_min hεsep hεroot),
    (min_le_left _ _).trans hεcmp₁, hCcmp, hc, fun N => ?_⟩
  let F : ℝ := ((N + 1).factorial : ℝ) / c ^ (N + 1)
  refine ⟨Ccmp * K * F, mul_pos (mul_pos hCcmp hK)
    (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (pow_pos hc _)), ?_⟩
  intro D s ε hε j i ν E
  have hεsmall : (ε : ℝ) ≤ min εsep εroot := hε.trans (min_le_right _ _)
  have hseparated := hsep D ε (hεsmall.trans (min_le_left _ _))
  let pool := pooledSpectrum B D ε ps complete (κ ε) (hκ ε) (hR ε D)
  obtain ⟨k, hi, hk⟩ := positive_depth_block_pooled_offset B D ε (κ ε) (hκ ε)
    ps complete (hR ε D) hseparated s j
  change k.val = i at hi
  change pool.get k = Real.exp (-s / ε) * ν at hk
  have hnorm : Real.exp (s / ε) * pool.get k = ν := by
    rw [hk, ← mul_assoc, neg_div, Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
  have hrel := ((hcmp D ε (hε.trans (min_le_left _ _))).2.2 k).1
  rw [hi] at hrel
  have hscaled : E ≤ Ccmp * Real.exp (-c / ε) * ν := calc
    E = Real.exp (s / ε) *
        |minmaxValue A D ε ⟨i + 1, Nat.succ_pos _⟩ - pool.get k| := by
      rw [← abs_of_pos (Real.exp_pos (s / ε)), ← abs_mul, mul_sub, hnorm]
    _ ≤ Real.exp (s / ε) * (Ccmp * Real.exp (-c / ε) * pool.get k) :=
      mul_le_mul_of_nonneg_left hrel (Real.exp_pos _).le
    _ = Ccmp * Real.exp (-c / ε) * ν := by rw [← hnorm]; ring
  have hν : ν ≤ K := by
    have hm : ν ∈ L ε D s := List.get_mem _ j
    rw [show L ε D s = _ from positiveDepthBlock_eq_sort A D ε (κ ε) ps (hR ε D) s] at hm
    obtain ⟨x, hx, hν⟩ := Multiset.mem_map.mp ((Multiset.mem_sort (· ≤ ·)).mp hm)
    have hx := (Multiset.mem_filter.mp hx).1
    change x ∈ taggedPositiveRoots A D ε (κ ε) ps (hR ε D) at hx
    erw [taggedPositiveRoots_eq_bind] at hx
    obtain ⟨P, _, hb⟩ := Multiset.mem_bind.mp hx
    obtain ⟨b, _, hval⟩ := Multiset.mem_bind.mp hb
    obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hval
    exact hν ▸ ((hroot D ε (hεsmall.trans (min_le_right _ _)) P b).2.1 v hv).2
  have hpoly : Real.exp (-c / ε) ≤ F * (ε : ℝ) ^ (N + 1) := by
    have h := TauCeti.exp_neg_le_factorial_div_pow (div_pos hc ε.property.1) (N + 1)
    rw [← neg_div, div_pow] at h
    convert h using 1
    dsimp only [F]
    field_simp
  refine ⟨hscaled, hscaled.trans ?_⟩
  calc
    _ ≤ Ccmp * Real.exp (-c / ε) * K :=
      mul_le_mul_of_nonneg_left hν (mul_pos hCcmp (Real.exp_pos _)).le
    _ = (Ccmp * K) * Real.exp (-c / ε) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hpoly (mul_pos hCcmp hK).le).trans_eq
      (mul_assoc _ _ _).symm

/-- At each order, both expansions have a common remainder bound and positive window
uniform over every pin set and slot, inside the prescribed outer window. -/
theorem uniform_ordered_remainders {d : ℕ} (U : MorsePotential d) (I : Pins U → ℕ)
    (a : (D : Pins U) → Fin (I D) → ℕ → ℝ)
    (f g : (D : Pins U) → Fin (I D) → Spectral.Noise → ℝ)
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1)
    (hf : ∀ D k N, HasNoiseExpansion (f D k) (a D k) N)
    (hg : ∀ D k N, HasNoiseExpansion (g D k) (a D k) N) :
    ∀ N : ℕ, ∃ Cn εn : ℝ, 0 < Cn ∧ 0 < εn ∧ εn ≤ ε₀ ∧
      ∀ (D : Pins U) (k : Fin (I D)) (ε : Spectral.Noise), (ε : ℝ) ≤ εn →
        |f D k ε - (∑ j ∈ Finset.range (N + 1), a D k j * (ε : ℝ) ^ j)| ≤
          Cn * (ε : ℝ) ^ (N + 1) ∧
        |g D k ε - (∑ j ∈ Finset.range (N + 1), a D k j * (ε : ℝ) ^ j)| ≤
          Cn * (ε : ℝ) ^ (N + 1) := by
  classical
  intro N
  have hbound (F : Spectral.Noise → ℝ) (b : ℕ → ℝ) (h : HasNoiseExpansion F b N) :
      ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ ε : Spectral.Noise, (ε : ℝ) ≤ δ →
        |F ε - ∑ j ∈ Finset.range (N + 1), b j * (ε : ℝ) ^ j| ≤
          C * (ε : ℝ) ^ (N + 1) := by
    obtain ⟨F', hF', hF⟩ := h
    obtain ⟨C, δ, hC, hδ, _, hrem⟩ := (hasOneSidedExpansion_iff_noise F' b N).mp hF
    refine ⟨C, δ, hC, hδ, fun ε hε => ?_⟩
    simpa only [hF' ε, Real.norm_eq_abs, smul_eq_mul, mul_comm] using hrem ε hε
  choose Cf δf hCf hδf hfrem using fun D k => hbound (f D k) (a D k) (hf D k N)
  choose Cg δg hCg hδg hgrem using fun D k => hbound (g D k) (a D k) (hg D k N)
  let J := Option (Σ D : Pins U, Fin (I D))
  let : Fintype J := Fintype.ofFinite _
  let C : J → ℝ
    | none => 1
    | some ⟨D, k⟩ => max (Cf D k) (Cg D k)
  let δ : J → ℝ
    | none => min ε₀ 1
    | some ⟨D, k⟩ => min (δf D k) (δg D k)
  have hδ (i : J) : 0 < δ i := by
    rcases i with _ | ⟨D, k⟩
    · simpa only [δ, min_eq_left hε₁] using hε₀
    · exact lt_min (hδf D k) (hδg D k)
  let Cn := Finset.univ.sup' Finset.univ_nonempty C
  let εn := Finset.univ.inf' Finset.univ_nonempty δ
  have hCbound (i : J) : C i ≤ Cn := Finset.le_sup' C (Finset.mem_univ i)
  have hδbound (i : J) : εn ≤ δ i := Finset.inf'_le δ (Finset.mem_univ i)
  refine ⟨Cn, εn, zero_lt_one.trans_le (hCbound none),
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 (fun i _ => hδ i),
    (hδbound none).trans (min_le_left _ _), fun D k ε hε => ?_⟩
  have hεslot : (ε : ℝ) ≤ min (δf D k) (δg D k) :=
    hε.trans (hδbound (some ⟨D, k⟩))
  have hpow : 0 ≤ (ε : ℝ) ^ (N + 1) := pow_nonneg ε.property.1.le _
  refine ⟨(hfrem D k ε (hεslot.trans (min_le_left _ _))).trans ?_,
    (hgrem D k ε (hεslot.trans (min_le_right _ _))).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (hCbound (some ⟨D, k⟩))) hpow
  · exact mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (hCbound (some ⟨D, k⟩))) hpow

open Classical in
/-- The global slot at depth `s` is the local slot shifted by the number of deeper triples. -/
private theorem splitting_triple_slot (T : Multiset (ℝ × ℝ × ℝ)) :
    let key : ℝ × ℝ × ℝ → ℝ ×ₗ (ℝ ×ₗ ℝ) := fun t => toLex (-t.1, toLex t.2)
    let ordered := (T.map key).sort |>.map fun t =>
      (-(ofLex t).1, (ofLex (ofLex t).2).1, (ofLex (ofLex t).2).2)
    ∀ k : Fin ordered.length,
      let t := ordered.get k
      let block := ((T.filter fun x => x.1 = t.1).map fun x => toLex x.2).sort
      ∃ j : Fin block.length,
        k.val = (T.filter fun x => t.1 < x.1).card + j.val ∧ ofLex (block.get j) = t.2 := by
  intro key ordered k t block
  let s := t.1
  let deep := T.filter (fun x => s < x.1)
  let same := T.filter (fun x => x.1 = s)
  let shallow := T.filter (fun x => x.1 < s)
  let unkey : ℝ ×ₗ (ℝ ×ₗ ℝ) → ℝ × ℝ × ℝ := fun x =>
    (-(ofLex x).1, (ofLex (ofLex x).2).1, (ofLex (ofLex x).2).2)
  have hpart : deep + (same + shallow) = T := by
    rw [← Multiset.filter_add_not (fun x : ℝ × ℝ × ℝ => s < x.1) T]
    apply congrArg (deep + ·)
    rw [← Multiset.filter_add_not (fun x : ℝ × ℝ × ℝ => x.1 = s)
      (T.filter fun x : ℝ × ℝ × ℝ => ¬s < x.1),
      Multiset.filter_filter, Multiset.filter_filter]
    congr 1
    · exact Multiset.filter_congr fun x _ =>
        ⟨fun h => ⟨h, by rw [h]; exact lt_irrefl _⟩, And.left⟩
    · exact Multiset.filter_congr fun x _ =>
        ⟨fun h => ⟨h.ne, h.not_gt⟩, fun h => lt_of_le_of_ne (le_of_not_gt h.2) h.1⟩
  have hsort : (T.map key).sort =
      (deep.map key).sort ++ ((same.map key).sort ++ (shallow.map key).sort) := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Multiset.pairwise_sort _ _) ?_ ?_
    · refine List.pairwise_append.mpr ⟨Multiset.pairwise_sort _ _,
        List.pairwise_append.mpr ⟨Multiset.pairwise_sort _ _, Multiset.pairwise_sort _ _, ?_⟩, ?_⟩
      · intro a ha b hb
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp ha)
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp hb)
        have hys := Multiset.of_mem_filter (p := fun z : ℝ × ℝ × ℝ => z.1 < s) hy
        have hxs := Multiset.of_mem_filter (p := fun z : ℝ × ℝ × ℝ => z.1 = s) hx
        exact Prod.Lex.toLex_le_toLex.mpr (.inl (neg_lt_neg (hxs ▸ hys)))
      intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp ha)
      have hxs := Multiset.of_mem_filter (p := fun z : ℝ × ℝ × ℝ => s < z.1) hx
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp hb)
        have hys := Multiset.of_mem_filter (p := fun z : ℝ × ℝ × ℝ => z.1 = s) hy
        exact Prod.Lex.toLex_le_toLex.mpr (.inl (neg_lt_neg (hys ▸ hxs)))
      · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp hb)
        have hys := Multiset.of_mem_filter (p := fun z : ℝ × ℝ × ℝ => z.1 < s) hy
        exact Prod.Lex.toLex_le_toLex.mpr (.inl (neg_lt_neg (hys.trans hxs)))
    · rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, ← Multiset.coe_add]
      simp only [Multiset.sort_eq, ← Multiset.map_add, hpart]
  let before := (deep.map key).sort.map unkey
  let after := (shallow.map key).sort.map unkey
  let atDepth (x : ℝ ×ₗ ℝ) : ℝ × ℝ × ℝ := (s, ofLex x)
  have hblock : (same.map key).sort.map unkey = block.map atDepth := by
    let tail (x : ℝ ×ₗ (ℝ ×ₗ ℝ)) := (ofLex x).2
    have hmap : (same.map key).sort.map tail = block := by
      have hrel (a) (ha : a ∈ same.map key) (b) (hb : b ∈ same.map key) :
          a ≤ b ↔ tail a ≤ tail b := by
        obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ha
        obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hb
        have hx := Multiset.of_mem_filter (p := fun z : ℝ × ℝ × ℝ => z.1 = s) hx
        have hy := Multiset.of_mem_filter (p := fun z : ℝ × ℝ × ℝ => z.1 = s) hy
        simp only [key, tail, hx, hy, ofLex_toLex, Prod.Lex.toLex_le_toLex, lt_irrefl,
          false_or, true_and]
      rw [Multiset.map_sort tail (same.map key) (· ≤ ·) (· ≤ ·) hrel, Multiset.map_map]
      rfl
    rw [← hmap, List.map_map]
    apply List.map_congr_left
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp ha)
    simp only [unkey, key, Function.comp_apply, atDepth, tail, ofLex_toLex,
      neg_neg, Multiset.of_mem_filter hx, Prod.mk.eta]
  have happ : ordered = before ++ (block.map atDepth ++ after) := by
    change (T.map key).sort.map unkey = _
    rw [hsort, List.map_append, List.map_append, hblock]
  have hbefore : before.length = deep.card := by
    simp only [before, List.length_map, Multiset.length_sort, Multiset.card_map]
  have htag (S : Multiset (ℝ × ℝ × ℝ)) (x) (hx : x ∈ (S.map key).sort.map unkey) :
      x ∈ S := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ((Multiset.mem_sort _).mp ha)
    simpa only [unkey, key, ofLex_toLex, neg_neg, Prod.mk.eta] using hy
  have hk : k.val < (before ++ (block.map atDepth ++ after)).length := happ ▸ k.isLt
  have he : t = (before ++ (block.map atDepth ++ after))[k.val]'hk :=
    List.getElem_of_eq happ k.isLt
  have hlo : before.length ≤ k.val := by
    by_contra! h
    rw [List.getElem_append_left h] at he
    have ht : t ∈ deep := htag deep t (he ▸ List.getElem_mem h)
    exact (lt_irrefl s) (Multiset.of_mem_filter (p := fun z : ℝ × ℝ × ℝ => s < z.1) ht)
  rw [List.getElem_append_right hlo] at he
  have hhi : k.val - before.length < (block.map atDepth).length := by
    by_contra! h
    rw [List.getElem_append_right h] at he
    have ht : t ∈ shallow := htag shallow t (he ▸ List.getElem_mem _)
    exact (lt_irrefl s) (Multiset.of_mem_filter (p := fun z : ℝ × ℝ × ℝ => z.1 < s) ht)
  let j : Fin block.length := ⟨k.val - before.length, by
    simpa only [List.length_map] using hhi⟩
  refine ⟨j, ?_, ?_⟩
  · change k.val = deep.card + (k.val - before.length)
    omega
  · rw [List.getElem_append_left hhi, List.getElem_map] at he
    exact (congrArg Prod.snd he).symm

open Classical in
/-- The scaled positive continuum slots have an all-order expansion, with the leading
and first coefficients ordered within each depth and a common window at each order. -/
theorem scaled_continuum_expansion {d : ℕ} (U : MorsePotential d) (A : MinimumBallFamily U)
    (B : SaddleBoxFamily A) (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps)
    (Q : ∀ m : Minimum U, (hessianMatrix U.U U.smooth m.val).PosDef)
    (F : SeparatingSaddle U → CorrectorData d)
    (hF : ∀ (z : SeparatingSaddle U), let geom := saddleGeometry (separatingSaddlePoint z);
      (F z).e = geom.1 ∧ (F z).lam = geom.2.1 ∧ (F z).S = geom.2.2 ∧
        (F z).P = jet U.U U.smooth z.val)
    (p : SeparatingSaddle U → ℕ → MvPolynomial (Fin d) ℝ)
    (hp : ∀ (z : SeparatingSaddle U), IsCorrectorSeq (F z) (p z))
    (ε₀ : ℝ) (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1) :
    let β := fun (z : SeparatingSaddle U) (j : ℕ) => capCoeff (F z) (p z) (hp z) j
    ∃ hR₀ : ∀ (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((mergerStiffnessCoeff P β 0).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det,
    let lead := fun (D : Pins U) (P : Merger U) (b : Bottom D P) =>
      leadingReducedRoots D P b β Q (hR₀ D P b)
    let cols := fun (D : Pins U) (P : Merger U) (b : Bottom D P) (μ : ↥(lead D P b).toFinset) =>
      Fin ((lead D P b).count μ.val)
    let isBasis := fun (D : Pins U) (P : Merger U) (b : Bottom D P) (μ : ↥(lead D P b).toFinset)
      (W : Matrix (ActiveChild D P b) (cols D P b μ) ℝ) =>
      IsPencilEigenbasis
        (reducedStiffness D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b))
        (fun v => childMassCoeff P v.val Q 0) μ.val W
    let splitRoots := fun (D : Pins U) (P : Merger U) (b : Bottom D P)
        (μ : ↥(lead D P b).toFinset) (W : Matrix (ActiveChild D P b) (cols D P b μ) ℝ) =>
      let T₀ := harmonicExtension D P b (mergerStiffnessCoeff P β 0) (hR₀ D P b)
      (Spectral.pencilPolynomial (firstSplitting T₀ (mergerStiffnessCoeff P β 1)
        (fun v => childMassCoeff P v.val Q 1) μ.val W) (fun _ => 1)).roots
    ∃ V : ∀ (D : Pins U) (P : Merger U) (b : Bottom D P) (μ : ↥(lead D P b).toFinset),
      Matrix (ActiveChild D P b) (cols D P b μ) ℝ,
    (∀ D P b μ, isBasis D P b μ (V D P b μ)) ∧
    (∀ D P b μ W, isBasis D P b μ W →
      splitRoots D P b μ W = splitRoots D P b μ (V D P b μ)) ∧
    let key : ℝ × ℝ × ℝ → ℝ ×ₗ (ℝ ×ₗ ℝ) := fun t => toLex (-t.1, toLex t.2)
    let ordered : Pins U → List (ℝ × ℝ × ℝ) := fun D =>
      let sorted := ((depthSplittingTriples D ps β Q (hR₀ D) (V D)).map key).sort
        (fun x y : ℝ ×ₗ (ℝ ×ₗ ℝ) => x ≤ y)
      sorted.map fun t => (-(ofLex t).1, (ofLex (ofLex t).2).1, (ofLex (ofLex t).2).2)
    ∃ ν : (D : Pins U) → Fin (ordered D).length → ℕ → ℝ,
    (∀ D k, let t := (ordered D).get k;
      0 < ν D k 0 ∧ ν D k 0 = t.2.1 ∧ ν D k 1 = t.2.2) ∧
    ∀ N : ℕ, ∃ Cn εn : ℝ, 0 < Cn ∧ 0 < εn ∧ εn ≤ ε₀ ∧
      ∀ (D : Pins U) (k : Fin (ordered D).length) (ε : Spectral.Noise), (ε : ℝ) ≤ εn →
        let s := ((ordered D).get k).1
        let i := k.val + zeroSlot D
        |Real.exp (s / ε) * minmaxValue A D ε ⟨i + 1, Nat.succ_pos _⟩ -
          ∑ j ∈ Finset.range (N + 1), ν D k j * (ε : ℝ) ^ j| ≤
            Cn * (ε : ℝ) ^ (N + 1) := by
  intro β
  have hβ (P : Merger U) (z : MergerEdge P) : 0 < leadingEdgeWeight z.val * β z.val 0 :=
    ((merger_leading_edge_weights_pos P z).2 F hF p hp).2
  refine ⟨fun D P b => (leading_relay_block_posDef β hβ D P b).2.1, ?_⟩
  intro lead cols isBasis splitRoots
  let hR₀ D P b := (leading_relay_block_posDef β hβ D P b).2.1
  obtain ⟨V, hV⟩ := merger_splitting_basis_independence A B κ hκ Q F hF p hp hR hR₀
  have hb D P b μ := (hV D P b μ).1
  refine ⟨V, hb, fun D P b μ => (hV D P b μ).2, ?_⟩
  intro key ordered
  let T (D : Pins U) := depthSplittingTriples D ps β Q (hR₀ D) (V D)
  let block (D : Pins U) (s : ℝ) := ((T D |>.filter fun x => x.1 = s).map
    fun x => toLex x.2).sort
  let depth (D : Pins U) (k : Fin (ordered D).length) := ((ordered D).get k).1
  have hslot (D : Pins U) (k : Fin (ordered D).length) :
      ∃ j : Fin (block D (depth D k)).length,
        k.val = ((T D).filter fun x => depth D k < x.1).card + j.val ∧
        ofLex ((block D (depth D k)).get j) = ((ordered D).get k).2 :=
    splitting_triple_slot (T D) k
  choose slot hindex hpair using hslot
  obtain ⟨r, v, hr, hfirst, hrem⟩ :=
    ordered_positive_depth_expansions A B κ hκ Q F hF p hp hR hR₀ V hb ps
  let f (D : Pins U) (k : Fin (ordered D).length) (ε : Spectral.Noise) :=
    r D (depth D k) ε (slot D k)
  let g (D : Pins U) (k : Fin (ordered D).length) (ε : Spectral.Noise) :=
    Real.exp (depth D k / ε) * minmaxValue A D ε ⟨k.val + zeroSlot D + 1, Nat.succ_pos _⟩
  let coeff (D : Pins U) (k : Fin (ordered D).length) := v D (depth D k) (slot D k)
  let extendNoise (w : Spectral.Noise → ℝ) := Function.extend Subtype.val w (fun _ => 0)
  have hext (w : Spectral.Noise → ℝ) (ε : Spectral.Noise) : extendNoise w ε.val = w ε :=
    Subtype.val_injective.extend_apply w _ ε
  have hexact D k N : HasOneSidedExpansion (extendNoise (f D k)) (coeff D k) N := by
    obtain ⟨K, δ, hK, hδ, hδ₁, hrem⟩ := hrem N
    refine (hasOneSidedExpansion_iff_noise _ _ _).mpr ⟨K, δ, hK, hδ, hδ₁, fun ε hε => ?_⟩
    simpa only [hext, Real.norm_eq_abs, smul_eq_mul, mul_comm (ε.val ^ _)] using
      hrem D (depth D k) (slot D k) ε hε
  -- The degree-j term of any order-j truncation gives the same coefficient.
  choose a ha using fun D k N =>
    show ∃ a, HasOneSidedExpansion (extendNoise (f D k)) a N from ⟨coeff D k, hexact D k N⟩
  let ν (D : Pins U) (k : Fin (ordered D).length) (j : ℕ) := a D k j j
  have hcoeff D k : ν D k = coeff D k := by
    funext j
    exact one_sided_coefficients_agree _ _ _ j j (ha D k j) (hexact D k j) j (by
      rw [min_self])
  refine ⟨ν, ?_, ?_⟩
  · intro D k
    rw [hcoeff]
    let c := ofLex ((block D (depth D k)).get (slot D k))
    have h : 0 < coeff D k 0 ∧ coeff D k 0 = c.1 ∧ coeff D k 1 = c.2 :=
      hfirst D (depth D k) (slot D k)
    dsimp only [c] at h
    rwa [hpair D k] at h
  have hf D k N : HasNoiseExpansion (f D k) (ν D k) N :=
    ⟨extendNoise (f D k), hext _, hcoeff D k ▸ hexact D k N⟩
  obtain ⟨δcmp, _, _, hδcmp, hδcmp₁, _, _, herror⟩ :=
    scaled_pool_error U A B κ hκ hR ps complete
  have htransfer D k N : ∃ C : ℝ, 0 < C ∧ ∀ ε : Spectral.Noise, (ε : ℝ) ≤ δcmp →
      |g D k ε - f D k ε| ≤ C * (ε : ℝ) ^ (N + 1) := by
    obtain ⟨C, hC, herror⟩ := herror N
    refine ⟨C, hC, fun ε hε => ?_⟩
    let s := depth D k
    let L := positiveDepthBlock A D ε (κ ε) ps (hR ε D) s
    have hL : List.ofFn (r D s ε) = L := hr D s ε
    have hlen : (block D s).length = L.length := by
      simpa only [List.length_ofFn] using congrArg List.length hL
    let j := Fin.cast hlen (slot D k)
    have hj : L.get j = f D k ε := by
      rw [List.get_eq_getElem, List.getElem_of_eq hL.symm, List.getElem_ofFn]
      rfl
    have hdepths := (exact_depth_multiplicities A B κ hκ Q F hF p hp hR hR₀ V hb ps
      1 zero_lt_one le_rfl D ε ε.property.2).1
    have hcount :
        ((taggedPositiveRoots A D ε (κ ε) ps (hR ε D)).filter fun x => s < x.1).card =
          ((T D).filter fun x => s < x.1).card := by
      simpa only [Multiset.filter_map, Multiset.card_map, Function.comp_apply] using
        congrArg (fun m : Multiset ℝ => (m.filter (s < ·)).card) hdepths
    have hi : zeroSlot D + ((T D).filter fun x => s < x.1).card + j.val =
        k.val + zeroSlot D := by
      change zeroSlot D + ((T D).filter fun x => s < x.1).card + (slot D k).val =
        k.val + zeroSlot D
      rw [hindex D k, Nat.add_comm _ (zeroSlot D), Nat.add_assoc]
    have h := (herror D s ε hε j).2
    dsimp only at h
    rw [hcount, hi, hj] at h
    exact h
  have hg D k N : HasNoiseExpansion (g D k) (ν D k) N := by
    obtain ⟨C, hC, hCrem⟩ := htransfer D k N
    obtain ⟨K, δ, hK, hδ, hδ₁, hKrem⟩ :=
      (hasOneSidedExpansion_iff_noise _ _ _).mp (hexact D k N)
    refine ⟨extendNoise (g D k), hext _, (hasOneSidedExpansion_iff_noise _ _ _).mpr
      ⟨C + K, min δcmp δ, add_pos hC hK, lt_min hδcmp hδ, (min_le_left _ _).trans hδcmp₁,
        fun ε hε => ?_⟩⟩
    rw [hcoeff, hext, Real.norm_eq_abs, add_mul]
    exact (abs_sub_le _ (f D k ε) _).trans (add_le_add
      (hCrem ε (hε.trans (min_le_left _ _)))
      (by simpa only [hext, Real.norm_eq_abs] using hKrem ε (hε.trans (min_le_right _ _))))
  intro N
  obtain ⟨C, δ, hC, hδ, hδ₀, hbounds⟩ :=
    uniform_ordered_remainders U (fun D => (ordered D).length) ν f g ε₀ hε₀ hε₁ hf hg N
  exact ⟨C, δ, hC, hδ, hδ₀, fun D k ε hε => (hbounds D k ε hε).2⟩

end EyringKramer.Multiwell.Hierarchy
