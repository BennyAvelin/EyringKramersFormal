/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerLaplacian
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ReducedStiffness
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilPolynomial
public import EyringKramer.Multiwell.Hierarchy.Foundations.BallData
public import EyringKramer.Multiwell.Hierarchy.Foundations.Coordinates
import Mathlib.Data.Multiset.Sort

/-! # Exact reduced roots and their depth blocks -/

@[expose] public noncomputable section

namespace EyringKramer.Multiwell.Hierarchy

variable {d : ℕ} {U : MorsePotential d}
variable (A : MinimumBallFamily U) (D : Pins U) (ε : Spectral.Noise)
variable (κ : SeparatingSaddle U → ℝ) (P : Merger U) (b : Bottom D P)
variable (ps : Finset (Merger U))
variable (hR : ∀ (P : Merger U) (b : Bottom D P),
  let C := mergerLaplacian P (fun z => normalizedEdgeWeight d P.val.1 ε (κ z.val))
  IsUnit (C.submatrix (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)

/-- All real roots of the exact normalized reduced pencil, with multiplicity. -/
def exactReducedRoots : Multiset ℝ :=
  let C := mergerLaplacian P (fun z => normalizedEdgeWeight d P.val.1 ε (κ z.val))
  (Spectral.pencilPolynomial (reducedStiffness D P b C (hR P b))
    (fun v : ActiveChild D P b => normalizedChildMass A P b v.val ε)).roots

/-- The positive roots of the exact reduced pencil, with multiplicity. -/
def positiveReducedRoots : Multiset ℝ :=
  (exactReducedRoots A D ε κ P b hR).filter (0 < ·)

/-- The positive roots from the supplied mergers, tagged by merger height minus bottom. -/
def taggedPositiveRoots : Multiset (ℝ × ℝ) :=
  ps.val.bind fun P => (availableBottoms D P).attach.val.bind fun b =>
    (positiveReducedRoots A D ε κ P b hR).map fun ν => (P.val.1 - b.val, ν)

open Classical in
/-- The number of global zero entries before the positive pooled roots. -/
def zeroSlot : ℕ := if D = ∅ then 1 else 0

open Classical in
/-- The increasing list of positive normalized roots tagged by the given depth. -/
def positiveDepthBlock (s : ℝ) : List ℝ :=
  (((taggedPositiveRoots A D ε κ ps hR).filter (fun x => x.1 = s)).map Prod.snd).sort

/-- Evaluation of the positive local roots by filtering the exact roots. -/
theorem positiveReducedRoots_eq_filter :
    positiveReducedRoots A D ε κ P b hR =
      (exactReducedRoots A D ε κ P b hR).filter (0 < ·) := rfl

/-- Evaluation of the tagged pool by binding over mergers and their attached bottoms. -/
theorem taggedPositiveRoots_eq_bind :
    taggedPositiveRoots A D ε κ ps hR =
      ps.val.bind (fun P => (availableBottoms D P).attach.val.bind fun b =>
        (positiveReducedRoots A D ε κ P b hR).map fun ν => (P.val.1 - b.val, ν)) := rfl

open Classical in
/-- Count the tagged positive roots at one depth by summing their local multiplicities. -/
theorem card_filter_taggedPositiveRoots_depth (s : ℝ) :
    ((taggedPositiveRoots A D ε κ ps hR).filter (fun x => x.1 = s)).card =
      ∑ P ∈ ps, ∑ b : Bottom D P,
        if P.val.1 - b.val = s then (positiveReducedRoots A D ε κ P b hR).card else 0 := by
  rw [taggedPositiveRoots_eq_bind]
  simp only [Multiset.filter_bind, Multiset.card_bind, Function.comp_def]
  change (∑ P ∈ ps, _) = _
  apply Finset.sum_congr rfl
  intro P _
  change (∑ b ∈ (availableBottoms D P).attach, _) = _
  rw [← Finset.univ_eq_attach]
  apply Finset.sum_congr rfl
  intro b _
  rw [Multiset.filter_map]
  by_cases hs : P.val.1 - b.val = s <;> simp [hs]

/-- The second coordinate of every tagged positive root is strictly positive. -/
theorem snd_pos_of_mem_taggedPositiveRoots {x : ℝ × ℝ}
    (hx : x ∈ taggedPositiveRoots A D ε κ ps hR) : 0 < x.2 := by
  erw [taggedPositiveRoots_eq_bind] at hx
  obtain ⟨P, _, hb⟩ := Multiset.mem_bind.mp hx
  obtain ⟨b, _, hν⟩ := Multiset.mem_bind.mp hb
  obtain ⟨ν, hmem, rfl⟩ := Multiset.mem_map.mp hν
  exact (Multiset.mem_filter.mp hmem).2

/-- The unpinned global list has one zero slot. -/
@[simp] theorem zeroSlot_empty : zeroSlot (∅ : Pins U) = 1 := by
  simp [zeroSlot]

/-- A nonempty pinned set removes the global zero slot. -/
@[simp] theorem zeroSlot_of_ne_empty (hD : D ≠ ∅) : zeroSlot D = 0 := by
  simp [zeroSlot, hD]

open Classical in
/-- Evaluation of a depth block by filtering, projecting, then sorting. -/
theorem positiveDepthBlock_eq_sort (s : ℝ) :
    positiveDepthBlock A D ε κ ps hR s =
      (((taggedPositiveRoots A D ε κ ps hR).filter (fun x => x.1 = s)).map Prod.snd).sort := rfl

/-- Sorting nonnegative roots after adding zeros prepends the zeros. -/
theorem sort_replicate_zero_add (n : ℕ) (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) :
    (Multiset.replicate n 0 + s).sort = List.replicate n 0 ++ s.sort := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Multiset.pairwise_sort _ _) ?_ ?_
  · exact List.pairwise_append.mpr ⟨(List.sortedLE_replicate _).pairwise,
      Multiset.pairwise_sort _ _, fun x hx y hy => by
        rw [List.eq_of_mem_replicate hx]
        exact hs y ((Multiset.mem_sort _).mp hy)⟩
  · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.coe_add,
      Multiset.coe_replicate, Multiset.sort_eq]

end EyringKramer.Multiwell.Hierarchy

end
