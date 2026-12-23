/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilPolynomial
public import EyringKramer.Multiwell.Spectral.Perturbation.OrderedEigenvalue
import EyringKramer.Multiwell.Spectral.Perturbation.PencilSpectrum
import TauCeti.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Forall2
import TauCeti.Algebra.Polynomial.LinearFactor

/-! # Symmetric diagonal-mass pencil roots -/

public section

namespace EyringKramer.Multiwell.Hierarchy

open Classical in
/-- The diagonal-mass pencil has a full real spectrum, ordered by diagonal whitening,
including the empty pencil. -/
theorem symmetric_pencil_roots {I : Type*} [Fintype I] [DecidableEq I]
    (S : Matrix I I ℝ) (m : I → ℝ) (hS : S.IsSymm) (hm : ∀ i, 0 < m i) :
    let p := Spectral.pencilPolynomial S m
    let W := Matrix.diagonal (fun i => (Real.sqrt (m i))⁻¹)
    p.natDegree = Fintype.card I ∧ p.roots.card = Fintype.card I ∧
      (Fintype.card I = 0 → p = 1) ∧
      ∃ h : (W * S * W).IsSymm, (W * S * W).charpoly.roots = p.roots ∧
        p.roots.sort =
          List.ofFn (Spectral.Perturbation.orderedEigenvalue (W * S * W) h) := by
  intro p W
  obtain ⟨ν, x, _, _, _, hfactor, _, hroots⟩ :=
    Spectral.pencil_determinant_factorization S m hS hm
  have hmass : (∏ i, m i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (hm i).ne'
  have hdegree : p.natDegree = Fintype.card I := by
    rw [show p = _ from hfactor, Polynomial.natDegree_C_mul hmass,
      Polynomial.natDegree_prod _ _ (fun j _ => Polynomial.ne_zero_of_natDegree_gt
        (by rw [Polynomial.natDegree_C_sub_X]; exact Nat.zero_lt_one))]
    simp only [Polynomial.natDegree_C_sub_X, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  refine ⟨hdegree, hroots, ?_, ?_⟩
  · intro hcard
    have : IsEmpty I := Fintype.card_eq_zero_iff.mp hcard
    have : IsEmpty (Fin (Fintype.card I)) := by
      rw [hcard]
      infer_instance
    simpa only [Finset.univ_eq_empty, Finset.prod_empty, Polynomial.C_1, mul_one]
      using hfactor
  · obtain ⟨hW, hread⟩ :=
      Spectral.Perturbation.orderedEigenvalue_eq_pencilEigenvalue S m hS hm hroots
    let A := W * S * W
    let μ := Spectral.Perturbation.orderedEigenvalue A hW
    have hsort : p.roots.sort (· ≤ ·) = List.ofFn μ := by
      apply List.ext_get
      · rw [Multiset.length_sort, List.length_ofFn, hroots]
      · intro j hj hj'
        simp only [List.get_eq_getElem, List.getElem_ofFn]
        exact (hread ⟨j, by simpa only [List.length_ofFn] using hj'⟩).symm
    have hr : A.charpoly.roots = Finset.univ.val.map μ := by
      rw [(Matrix.isHermitian_iff_isSymm.mpr hW).roots_charpoly_eq_eigenvalues₀]
      let f := (Matrix.isHermitian_iff_isSymm.mpr hW).eigenvalues₀
      simpa only [μ, Spectral.Perturbation.orderedEigenvalue, f, Function.comp_def,
        RCLike.ofReal_real_eq_id, id_eq, Multiset.map_map, Fin.revPerm_apply] using
        congrArg (Multiset.map f) (Multiset.map_univ_val_equiv Fin.revPerm).symm
    refine ⟨hW, ?_, hsort⟩
    rw [hr, Fin.univ_val_map, ← hsort, Multiset.sort_eq]

-- The interface requires component equality instances, but pencilPolynomial uses classical ones.
set_option linter.unusedDecidableInType false in
open Classical in
/-- A finite dependent direct sum multiplies pencil polynomials and pools their roots
with multiplicity, including empty blocks and the empty family. -/
theorem direct_sum_pencil_roots {J : Type*} [Fintype J] [DecidableEq J]
    (I : J → Type*) [∀ j, Fintype (I j)] [∀ j, DecidableEq (I j)]
    (S : ∀ j, Matrix (I j) (I j) ℝ) (m : ∀ j, I j → ℝ)
    (hS : ∀ j, (S j).IsSymm) (hm : ∀ j i, 0 < m j i) :
    let p := fun j => Spectral.pencilPolynomial (S j) (m j)
    let q := Spectral.pencilPolynomial (Matrix.blockDiagonal' S) (fun i => m i.1 i.2)
    (∀ j, p j ≠ 0) ∧ q = ∏ j, p j ∧
      q.roots = Finset.univ.val.bind (fun j => (p j).roots) := by
  classical
  intro p q
  have hnonzero (j : J) : p j ≠ 0 := by
    have hs := symmetric_pencil_roots (S j) (m j) (hS j) (hm j)
    by_cases hc : Fintype.card (I j) = 0
    · rw [show p j = 1 from hs.2.2.1 hc]
      exact one_ne_zero
    · intro hz
      apply hc
      rw [← hs.1, show Spectral.pencilPolynomial (S j) (m j) = 0 from hz,
        Polynomial.natDegree_zero]
  have hprod : q = ∏ j, p j := by
    let : ∀ j, DecidableEq (I j) := fun j => Classical.decEq (I j)
    dsimp only [q, p, Spectral.pencilPolynomial]
    rw [← Matrix.det_blockDiagonal' (fun j => (S j).map Polynomial.C -
      (Polynomial.X : Polynomial ℝ) • Matrix.diagonal (fun i => Polynomial.C (m j i)))]
    congr 1
    apply Matrix.ext
    rintro ⟨j, i⟩ ⟨k, l⟩
    by_cases hjk : j = k
    · subst k
      simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
        Matrix.blockDiagonal'_apply_eq, Matrix.diagonal_apply, Sigma.mk.inj_iff,
        heq_eq_eq, true_and]
    · have hne : (⟨j, i⟩ : Sigma I) ≠ ⟨k, l⟩ :=
        fun h => hjk (congrArg Sigma.fst h)
      simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply,
        Matrix.blockDiagonal'_apply_ne _ _ _ hjk, Polynomial.C_0,
        Matrix.diagonal_apply, hne, ite_false, smul_zero, sub_zero]
  refine ⟨hnonzero, hprod, ?_⟩
  rw [hprod]
  exact Polynomial.roots_prod p Finset.univ
    (Finset.prod_ne_zero_iff.mpr fun j _ => hnonzero j)


private theorem sorted_slot_le_iff_count (l : List ℝ) (hl : l.SortedLE)
    (i : Fin l.length) (t : ℝ) :
    l.get i ≤ t ↔ i.val < l.countP (fun x => decide (x ≤ t)) := by
  have hc := List.countP_ofFn l.get (fun x => decide (x ≤ t))
  rw [List.ofFn_get] at hc
  rw [hc]
  simpa only [decide_eq_true_eq] using
    (Tuple.lt_card_le_iff_apply_le_of_monotone hl.monotone_get).symm

private theorem sorted_monotone_bound (a b : List ℝ) (f : ℝ → ℝ)
    (hf : Monotone f) (hp : List.Forall₂ (fun x y => x ≤ f y) a b)
    (j : ℕ) (ha : j < (a.mergeSort (· ≤ ·)).length)
    (hb : j < (b.mergeSort (· ≤ ·)).length) :
    (a.mergeSort (· ≤ ·)).get ⟨j, ha⟩ ≤
      f ((b.mergeSort (· ≤ ·)).get ⟨j, hb⟩) := by
  let t := (b.mergeSort (· ≤ ·)).get ⟨j, hb⟩
  have hcounts : ∀ {c d : List ℝ}, List.Forall₂ (fun x y => x ≤ f y) c d →
      ∀ t, d.countP (fun y => decide (y ≤ t)) ≤
        c.countP (fun x => decide (x ≤ f t)) := by
    intro c d hcd
    induction hcd with
    | nil => intro t; exact le_rfl
    | @cons x y c d hxy _ ih =>
      intro t
      specialize ih t
      by_cases hy : y ≤ t
      · have hx : x ≤ f t := hxy.trans (hf hy)
        simpa only [List.countP_cons, hy, hx, decide_true, ite_true] using
          Nat.add_le_add_right ih 1
      · simp only [List.countP_cons, hy, decide_false, Bool.false_eq_true, ite_false]
        split <;> omega
  apply (sorted_slot_le_iff_count _ List.sortedLE_mergeSort ⟨j, ha⟩ (f t)).mpr
  have ht := (sorted_slot_le_iff_count _ List.sortedLE_mergeSort ⟨j, hb⟩ t).mp le_rfl
  rw [(List.mergeSort_perm b (· ≤ ·)).countP_eq] at ht
  rw [(List.mergeSort_perm a (· ≤ ·)).countP_eq]
  exact ht.trans_le (hcounts hp t)

open Classical in
/-- Paired multiplicative bounds survive increasing sorting, with multiplicity. -/
theorem sorted_multiplicative_bounds (a b : List ℝ) (h : a.length = b.length)
    (L K : ℝ) (ha : ∀ x ∈ a, 0 ≤ x) (hb : ∀ y ∈ b, 0 ≤ y)
    (hp : ∀ i : Fin b.length,
      L * b.get i ≤ a.get ⟨i.val, h.symm ▸ i.isLt⟩ ∧
        a.get ⟨i.val, h.symm ▸ i.isLt⟩ ≤ K * b.get i) :
    let as := a.mergeSort (· ≤ ·)
    let bs := b.mergeSort (· ≤ ·)
    ∃ hs : as.length = bs.length, ∀ i : Fin bs.length,
      L * bs.get i ≤ as.get ⟨i.val, hs.symm ▸ i.isLt⟩ ∧
        as.get ⟨i.val, hs.symm ▸ i.isLt⟩ ≤ K * bs.get i := by
  intro as bs
  have hs : as.length = bs.length := by
    simpa only [as, bs, List.length_mergeSort] using h
  refine ⟨hs, fun i => ?_⟩
  have hia : i.val < as.length := hs.symm ▸ i.isLt
  have hna : 0 ≤ as.get ⟨i.val, hia⟩ :=
    ha _ ((List.mergeSort_perm a (· ≤ ·)).mem_iff.mp (List.get_mem _ _))
  have hnb : 0 ≤ bs.get i :=
    hb _ ((List.mergeSort_perm b (· ≤ ·)).mem_iff.mp (List.get_mem _ _))
  constructor
  · by_cases hL : 0 < L
    · have hpair : List.Forall₂ (fun y x => y ≤ x / L) b a := by
        apply List.forall₂_of_length_eq_of_get h.symm
        intro j hjb hja
        exact (le_div_iff₀ hL).mpr (by simpa only [mul_comm] using (hp ⟨j, hjb⟩).1)
      have hh := sorted_monotone_bound b a (fun x => x / L)
        (fun _ _ hxy => div_le_div_of_nonneg_right hxy hL.le) hpair i.val i.isLt hia
      simpa only [mul_comm] using (le_div_iff₀ hL).mp hh
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hL) hnb).trans hna
  · by_cases hK : 0 ≤ K
    · apply sorted_monotone_bound a b (fun x => K * x)
        (fun _ _ hxy => mul_le_mul_of_nonneg_left hxy hK) _ i.val hia i.isLt
      apply List.forall₂_of_length_eq_of_get h
      intro j hja hjb
      exact (hp ⟨j, hjb⟩).2
    · have hbzero : ∀ y ∈ b, y = 0 := by
        intro y hy
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
        have hbound := (hp ⟨j, hj⟩).2
        have hpos := ha _ (List.get_mem a ⟨j, h.symm ▸ hj⟩)
        have hypos := hb _ (List.get_mem b ⟨j, hj⟩)
        simp only [List.get_eq_getElem] at hbound hpos hypos
        nlinarith only [hbound, hpos, hypos, hK]
      have hbs : bs.get i = 0 :=
        hbzero _ ((List.mergeSort_perm b (· ≤ ·)).mem_iff.mp (List.get_mem _ _))
      have hpair : List.Forall₂ (fun x (_ : ℝ) => x ≤ 0) a b := by
        apply List.forall₂_of_length_eq_of_get h
        intro j hja hjb
        have hz := hbzero _ (List.get_mem b ⟨j, hjb⟩)
        simpa only [hz, mul_zero] using (hp ⟨j, hjb⟩).2
      have hh := sorted_monotone_bound a b (fun _ => 0)
        (fun _ _ _ => le_rfl) hpair i.val hia i.isLt
      simpa only [hbs, mul_zero] using hh

end EyringKramer.Multiwell.Hierarchy
