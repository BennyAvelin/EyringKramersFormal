/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Multiwell.Hierarchy.Network.GroupForms
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import EyringKramer.Multiwell.Hierarchy.Geometry.MergerComponents
import EyringKramer.Multiwell.Hierarchy.LocalSeries
import EyringKramer.Multiwell.Hierarchy.Network.OwnMergerPairing
import EyringKramer.Multiwell.Hierarchy.Network.RelativeMass
import EyringKramer.Multiwell.Spectral.Local.Objects
import Mathlib.Algebra.Order.Chebyshev

/-! # Edge fields of the decomposition by merger and bottom -/

@[expose] public noncomputable section

open Matrix

namespace EyringKramer.Multiwell.Hierarchy

variable {d : ℕ} {U : MorsePotential d}

/-- The weighted signed differences of a leaf vector on a single merger's saddle edges. -/
def mergerLeafField (ρ : TreeRepresentatives U) (P : Merger U) (ends : MergerEndpoints P)
    (κ : SeparatingSaddle U → ℝ) (a : Minimum U → ℝ) : MergerEdge P → ℝ :=
  fun z => Real.sqrt (κ z.val) *
    edgeDifference (fun e => ρ.child P (ends.tail e)) (fun e => ρ.child P (ends.head e)) a z

/-- At each merger, sum just the edge fields of the group lifts from that merger. -/
def ownMergerField (A : MinimumBallFamily U) (D : Pins U) (ps : Finset (Merger U))
    (ε : Spectral.Noise) (κ : SeparatingSaddle U → ℝ)
    (hR : ∀ (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε κ).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ends : ∀ P : Merger U, MergerEndpoints P) (x : GroupSum A D ps ε)
    (P : ↥ps) (z : MergerEdge P.val) : ℝ :=
  Real.sqrt (κ z.val) * ∑ b : Bottom D P.val,
    edgeDifference (ends P.val).tail (ends P.val).head
      (harmonicExtension D P.val b (normalizedMergerStiffness P.val ε κ)
        (hR P.val b) *ᵥ (x.1 ⟨P, b⟩).val) z

/-- On its own merger the leaf lift has exactly the harmonic child differences. -/
private theorem ownMerger_leaf_field (A : MinimumBallFamily U) (D : Pins U)
    (P : Merger U) (b : Bottom D P) (ρ : TreeRepresentatives U)
    (ends : MergerEndpoints P) (ε : Spectral.Noise) (κ : SeparatingSaddle U → ℝ)
    (hR : ∀ (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε κ).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (x : ExactGroupSpace A D P b ε) :
    mergerLeafField ρ P ends κ
        (groupLeafLift D P b (normalizedMergerStiffness P ε κ) (hR P b) x.val) =
      fun z => Real.sqrt (κ z.val) * edgeDifference ends.tail ends.head
        (harmonicExtension D P b (normalizedMergerStiffness P ε κ) (hR P b) *ᵥ x.val) z := by
  have hvalues := (group_leaf_lift_values A D P b ε κ hR x).1
  funext z
  dsimp only [mergerLeafField, edgeDifference]
  rw [hvalues _ _ (ρ.child_mem P (ends.head z)),
    hvalues _ _ (ρ.child_mem P (ends.tail z))]

/-- A higher-bottom lift is supported on relays of the lower problem. -/
private theorem ownMerger_ordered_pair_zero (A : MinimumBallFamily U) (D : Pins U)
    (P : Merger U) (b b' : Bottom D P) (hlt : b.val < b'.val)
    (ends : MergerEndpoints P) (ε : Spectral.Noise) (κ : SeparatingSaddle U → ℝ)
    (hκ : ∀ z, 0 < κ z)
    (hR : ∀ (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε κ).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (x : ExactGroupSpace A D P b ε) (y : ExactGroupSpace A D P b' ε) :
    let C := normalizedMergerStiffness P ε κ
    let u := harmonicExtension D P b C (hR P b) *ᵥ x.val
    let v := harmonicExtension D P b' C (hR P b') *ᵥ y.val
    (∑ z : MergerEdge P,
      (Real.sqrt (κ z.val) * edgeDifference ends.tail ends.head u z) *
        (Real.sqrt (κ z.val) * edgeDifference ends.tail ends.head v z)) = 0 := by
  classical
  intro C u v
  have hsupport (i : Child P) (hi : v i ≠ 0) : i ∈ relayChildren D P b := by
    obtain ⟨_, hfree, hbottom⟩ :=
      (group_leaf_lift_values A D P b' ε κ hR y).2.2.2.2 i hi
    simp only [relayChildren, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hlt.trans_le hbottom, fun m hm hmi => ?_⟩
    exact Finset.disjoint_left.mp hfree hm (mem_childMinima.mpr hmi)
  have hstationary := (own_merger_harmonic_forms D P b ends ε κ hκ (hR P b) x.val).2
  have hsymm : C.IsSymm := (merger_stiffness_form P ends
    (fun z => normalizedEdgeWeight d P.val.1 ε (κ z.val))).1
  rw [own_merger_child_pair P ends ε κ hκ u v, hsymm.dotProduct_mulVec_comm]
  have hzero : dotProduct v (C *ᵥ u) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : v i = 0
    · rw [hi, zero_mul]
    · rw [hstationary ⟨i, hsupport i hi⟩, mul_zero]
  rw [hzero, mul_zero]

open Classical in
/-- Own-merger fields are orthogonal across bottoms and recover the exact group energy. -/
theorem own_merger_field_norm_sq {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (ρ : TreeRepresentatives U)
    (ends : ∀ P : Merger U, MergerEndpoints P) (D : Pins U) (ε : Spectral.Noise) :
    (∀ (P : Merger U) (b b' : Bottom D P), b ≠ b' →
      ∀ (x : ExactGroupSpace A D P b ε) (y : ExactGroupSpace A D P b' ε),
        (∑ z : MergerEdge P,
          mergerLeafField ρ P (ends P) (κ ε)
              (groupLeafLift D P b (normalizedMergerStiffness P ε (κ ε))
                (hR ε D P b) x.val) z *
            mergerLeafField ρ P (ends P) (κ ε)
              (groupLeafLift D P b' (normalizedMergerStiffness P ε (κ ε))
                (hR ε D P b') y.val) z) = 0) ∧
      (∀ (P : Merger U) (t : ℝ),
        mergerLeafField ρ P (ends P) (κ ε) (scalarLeafLift t) = 0) ∧
      ∀ x : GroupSum A D ps ε,
        (∑ P : ↥ps, ∑ z : MergerEdge P.val,
          ownMergerField A D ps ε (κ ε) (hR ε D) ends x P z ^ 2) =
          sumGroupEnergy A D ps ε (κ ε) (hR ε D) x := by
  let F (P : Merger U) (b : Bottom D P) (x : ExactGroupSpace A D P b ε)
      (z : MergerEdge P) :=
    Real.sqrt (κ ε z.val) * edgeDifference (ends P).tail (ends P).head
      (harmonicExtension D P b (normalizedMergerStiffness P ε (κ ε)) (hR ε D P b) *ᵥ
        x.val) z
  have hpositive (z : SeparatingSaddle U) : 0 < κ ε z := (hκ ε z).2
  have hcross (P : Merger U) (b b' : Bottom D P) (hne : b ≠ b')
      (x : ExactGroupSpace A D P b ε) (y : ExactGroupSpace A D P b' ε) :
      (∑ z, F P b x z * F P b' y z) = 0 := by
    rcases lt_or_gt_of_ne (fun h => hne (Subtype.ext h)) with hlt | hgt
    · exact ownMerger_ordered_pair_zero A D P b b' hlt (ends P) ε (κ ε)
        hpositive (hR ε D) x y
    · rw [Finset.sum_congr rfl (fun z _ => mul_comm (F P b x z) (F P b' y z))]
      exact ownMerger_ordered_pair_zero A D P b' b hgt (ends P) ε (κ ε)
        hpositive (hR ε D) y x
  have hdiag (P : Merger U) (b : Bottom D P) (x : ExactGroupSpace A D P b ε) :
      (∑ z, F P b x z ^ 2) = groupEnergy D P b ε (κ ε) (hR ε D P b) x.val := by
    rw [((exact_group_space_forms A D P b ε (κ ε) (hR ε D)).2 x).2]
    dsimp only [F]
    simp only [pow_two]
    rw [own_merger_child_pair P (ends P) ε (κ ε) hpositive,
      (own_merger_harmonic_forms D P b (ends P) ε (κ ε) hpositive
        (hR ε D P b) x.val).1]
  refine ⟨?_, ?_, ?_⟩
  · intro P b b' hne x y
    rw [ownMerger_leaf_field A D P b ρ (ends P) ε (κ ε) (hR ε D) x,
      ownMerger_leaf_field A D P b' ρ (ends P) ε (κ ε) (hR ε D) y]
    exact hcross P b b' hne x y
  · intro P t
    have hconst := (scalar_leaf_lift_forms A ps ρ ends ε (κ ε) t).1
    funext z
    simp only [mergerLeafField, edgeDifference, hconst, sub_self, mul_zero, Pi.zero_apply]
  · intro x
    rw [sumGroupEnergy, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun P _ => ?_
    have hown (z : MergerEdge P.val) :
        ownMergerField A D ps ε (κ ε) (hR ε D) ends x P z =
          ∑ b, F P.val b (x.1 ⟨P, b⟩) z := by
      dsimp only [ownMergerField, F]
      rw [Finset.mul_sum]
    simp_rw [hown, pow_two, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    calc
      _ = ∑ z, F P.val b (x.1 ⟨P, b⟩) z ^ 2 := by
        rw [Finset.sum_eq_single b]
        · simp only [pow_two]
        · intro b' _ hne
          exact hcross P.val b b' hne.symm (x.1 ⟨P, b⟩) (x.1 ⟨P, b'⟩)
        · exact fun h => (h (Finset.mem_univ b)).elim
      _ = _ := hdiag P.val b (x.1 ⟨P, b⟩)

/-- Uniform upper conductance bound at each merger's own thermal scale. -/
private theorem ancestor_conductance_upper {A : MinimumBallFamily U} (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, ∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : Spectral.Noise, (ε : ℝ) ≤ δ →
      ∀ (Q : Merger U) (z : MergerEdge Q), κ ε z.val ≤ K * thermalScale d Q.val.1 ε := by
  let : Finite (SeparatingSaddle U) := (finite_separatingLevels_edges_mergers U).2.1
  obtain ⟨_, Q₀, F, _, hF, ⟨p, hp⟩, _, _, hlocal⟩ := exists_local_library_inputs B
  obtain ⟨M, δ, hM, hδ, hδ₁, hrem⟩ := local_series B κ hκ Q₀ F hF p hp 0
  let lead (z : SeparatingSaddle U) :=
    (2 * Real.pi) ^ ((d : ℝ) / 2) * (saddleGeometry (separatingSaddlePoint z)).2.1 /
      (2 * Real.pi * Real.sqrt |(hessianMatrix U.U U.smooth z.val).det|)
  obtain ⟨K₀, hK₀⟩ := Finite.exists_le lead
  refine ⟨max K₀ 1 + M, δ, add_pos (zero_lt_one.trans_le (le_max_right _ _)) hM, hδ, hδ₁, ?_⟩
  intro ε hε Q z
  have hheight : U.U z.val.val = Q.val.1 := height_eq_of_mem_merger_edges z.val_mem_edges
  apply (div_le_iff₀ (Spectral.energy_scale_pos d Q.val.1 ε)).mp
  have herr := (hrem ε hε).1 z.val
  simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, pow_one, one_mul,
    (hlocal p hp).1, mul_one, hheight, normalizedEdgeWeight_eq_div] at herr
  change |κ ε z.val / thermalScale d Q.val.1 ε - lead z.val| ≤ M * (ε : ℝ) at herr
  have hupper := (le_abs_self _).trans herr
  have hnoise := mul_le_mul_of_nonneg_left ε.property.2 hM.le
  have hcoeff := (hK₀ z.val).trans (le_max_left K₀ 1)
  exact (sub_le_iff_le_add.mp hupper).trans (by linarith only [hnoise, hcoeff])

open Classical in
/-- At each edge the total lift has the fields of the groups at the other mergers
after subtracting its own-merger field. -/
private theorem mergerLeafField_sumLeafLift_sub_own (A : MinimumBallFamily U) (D : Pins U)
    (ps : Finset (Merger U)) (ε : Spectral.Noise) (κ : SeparatingSaddle U → ℝ)
    (hR : ∀ (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε κ).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ρ : TreeRepresentatives U) (ends : ∀ P : Merger U, MergerEndpoints P)
    (x : GroupSum A D ps ε) (Q : ↥ps) (z : MergerEdge Q.val) :
    let a := extendFreeMinimum D (sumLeafLift A D ps ε κ hR x)
    mergerLeafField ρ Q.val (ends Q.val) κ a z -
        ownMergerField A D ps ε κ hR ends x Q z =
      ∑ i : GroupIndex D ps, if i.1 = Q then 0 else
        mergerLeafField ρ Q.val (ends Q.val) κ
          (groupLeafLift D i.1.val i.2 (normalizedMergerStiffness i.1.val ε κ)
            (hR i.1.val i.2) (x.1 i).val) z := by
  classical
  intro a
  let g (i : GroupIndex D ps) := groupLeafLift D i.1.val i.2
    (normalizedMergerStiffness i.1.val ε κ) (hR i.1.val i.2) (x.1 i).val
  let f (i : GroupIndex D ps) := mergerLeafField ρ Q.val (ends Q.val) κ (g i) z
  have hleaf (m : Minimum U) : a m = (∑ i, g i m) + ∑ j, x.2 j := by
    by_cases hm : m ∈ D
    · have hD : D ≠ ∅ := Finset.ne_empty_of_mem hm
      have hpin (i : GroupIndex D ps) : g i m = 0 :=
        (group_leaf_lift_values A D i.1.val i.2 ε κ hR (x.1 i)).2.2.2.1 m hm
      let : IsEmpty (Fin (zeroSlot D)) := Fin.isEmpty_iff.mpr (zeroSlot_of_ne_empty D hD)
      simp only [a, extendFreeMinimum_apply_of_mem _ hm, hpin, Finset.sum_const_zero,
        Finset.univ_eq_empty, Finset.sum_empty, zero_add]
    · simp only [a, extendFreeMinimum_apply_of_not_mem _ hm, sumLeafLift, LinearMap.pi_apply,
        LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        Submodule.subtype_apply, LinearMap.fst_apply, LinearMap.snd_apply, g]
  have hfield : mergerLeafField ρ Q.val (ends Q.val) κ a z = ∑ i, f i := by
    simp only [mergerLeafField, edgeDifference, hleaf, add_sub_add_right_eq_sub,
      ← Finset.sum_sub_distrib, Finset.mul_sum, f]
  have hown : ownMergerField A D ps ε κ hR ends x Q z = ∑ b, f ⟨Q, b⟩ := by
    simp only [ownMergerField, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact (congrFun (ownMerger_leaf_field A D Q.val b ρ (ends Q.val) ε κ hR
      (x.1 ⟨Q, b⟩)) z).symm
  change _ = ∑ i, if i.1 = Q then 0 else f i
  rw [hfield, hown, Fintype.sum_sigma, Fintype.sum_sigma]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ Q), add_sub_cancel_right]
  rw [← Finset.filter_ne', Finset.sum_filter]
  refine Finset.sum_congr rfl fun P _ => ?_
  by_cases h : P = Q
  · rw [ite_eq_right (not_not_intro h)]
    simp only [h, ite_true, Finset.sum_const_zero]
  · simp only [ite_eq_left h, ite_eq_right h]

open Classical in
/-- Fields from other mergers vanish outside strict ancestors and have a
uniform exponentially small norm relative to the energy of the group lifts. -/
theorem ancestor_edge_field_bounds {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) (ρ : TreeRepresentatives U)
    (ends : ∀ P : Merger U, MergerEndpoints P) :
    ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (D : Pins U) (ε : Spectral.Noise), (ε : ℝ) ≤ δ →
        (∀ (P Q : Merger U) (b : Bottom D P) (x : ExactGroupSpace A D P b ε), P ≠ Q →
          let f := mergerLeafField ρ Q (ends Q) (κ ε) (groupLeafLift D P b
            (normalizedMergerStiffness P ε (κ ε)) (hR ε D P b) x.val)
          ((Disjoint (mergerLeaves P) (mergerLeaves Q) ∨
            (∃ v : Child P, mergerLeaves Q ⊆ clusterLeaves U v.val)) → f = 0) ∧
          ((∃ v : Child Q, mergerLeaves P ⊆ clusterLeaves U v.val) →
            Real.sqrt (∑ z, f z ^ 2) ≤ C * Real.exp (-(Q.val.1 - P.val.1) / (2 * ε)) *
              Real.sqrt (groupEnergy D P b ε (κ ε) (hR ε D P b) x.val))) ∧
        ∀ x : GroupSum A D ps ε,
          let a := extendFreeMinimum D (sumLeafLift A D ps ε (κ ε) (hR ε D) x)
          Real.sqrt (∑ Q : ↥ps, ∑ z : MergerEdge Q.val,
            (mergerLeafField ρ Q.val (ends Q.val) (κ ε) a z -
              ownMergerField A D ps ε (κ ε) (hR ε D) ends x Q z) ^ 2) ≤
            C * Real.exp (-c / ε) * Real.sqrt (sumGroupEnergy A D ps ε (κ ε) (hR ε D) x) := by
  obtain ⟨l, H, δ₁, hl, hH, hδ₁, hδ₁one, hforms⟩ := exact_group_form_bounds A B κ hκ hR ends
  obtain ⟨K, δ₂, hK, hδ₂, _, hweight⟩ := ancestor_conductance_upper B κ fun ε z => (hκ ε z).1
  -- The extra index keeps the minimum defined even when there are no strict height gaps.
  let I := {p : ↥ps × ↥ps // p.1.val.val.1 < p.2.val.val.1}
  let gap (i : Option I) : ℝ :=
    i.elim 1 (fun p => (p.val.2.val.val.1 - p.val.1.val.val.1) / 2)
  let c := Finset.univ.inf' Finset.univ_nonempty gap
  have hc : 0 < c := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (by
    rintro (_ | p) _
    · exact one_pos
    · exact half_pos (sub_pos.mpr p.property))
  have hgap (P Q : Merger U) (hlt : P.val.1 < Q.val.1) : c ≤ (Q.val.1 - P.val.1) / 2 := by
    let pair : I := ⟨(⟨P, complete P⟩, ⟨Q, complete Q⟩), hlt⟩
    change c ≤ gap (some pair)
    exact Finset.inf'_le gap (Finset.mem_univ (some pair))
  obtain ⟨N₀, hN₀⟩ := Finite.exists_le fun Q : ↥ps => (Fintype.card (MergerEdge Q.val) : ℝ)
  obtain ⟨M₀, hM₀⟩ := Finite.exists_le fun D : Pins U => (Fintype.card (GroupIndex D ps) : ℝ)
  let N := max N₀ 1
  let M := max M₀ 1
  have hN : 1 ≤ N := le_max_right _ _
  have hM : 1 ≤ M := le_max_right _ _
  let L := N * K * (4 * H ^ 2) / l
  have hL : 0 < L := by positivity
  let J := M * ((ps.card : ℝ) + 1)
  have hJ : 1 ≤ J := one_le_mul_of_one_le_of_one_le hM (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hJL : 0 < J * L := mul_pos (zero_lt_one.trans_le hJ) hL
  let C := Real.sqrt (J * L)
  refine ⟨C, c, min δ₁ δ₂, Real.sqrt_pos.mpr hJL, hc, lt_min hδ₁ hδ₂,
    (min_le_left _ _).trans hδ₁one, ?_⟩
  intro D ε hε
  let g (P : Merger U) (b : Bottom D P) (x : ExactGroupSpace A D P b ε) :=
    groupLeafLift D P b (normalizedMergerStiffness P ε (κ ε)) (hR ε D P b) x.val
  let e (P : Merger U) (b : Bottom D P) (x : ExactGroupSpace A D P b ε) :=
    groupEnergy D P b ε (κ ε) (hR ε D P b) x.val
  let f (P Q : Merger U) (b : Bottom D P) (x : ExactGroupSpace A D P b ε) :=
    mergerLeafField ρ Q (ends Q) (κ ε) (g P b x)
  let r (P Q : Merger U) := Real.exp (-(Q.val.1 - P.val.1) / (2 * ε))
  have forms := hforms D ε (hε.trans (min_le_left _ _))
  have scale_pos (P : Merger U) : 0 < thermalScale d P.val.1 ε :=
    Spectral.energy_scale_pos d P.val.1 ε
  have energy_nonneg (P : Merger U) (b : Bottom D P) (x : ExactGroupSpace A D P b ε) :
      0 ≤ e P b x :=
    (mul_nonneg (mul_nonneg hl.le (scale_pos P).le) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      |>.trans (forms P b x).2.2.2.1
  have rep_mem (Q : Merger U) (v : Child Q) : ρ.child Q v ∈ mergerLeaves Q :=
    ⟨v.val, v.property, mem_childMinima.mp (ρ.child_mem Q v)⟩
  have vanish (P Q : Merger U) (b : Bottom D P) (x : ExactGroupSpace A D P b ε)
      (h : Disjoint (mergerLeaves P) (mergerLeaves Q) ∨
        ∃ v : Child P, mergerLeaves Q ⊆ clusterLeaves U v.val) : f P Q b x = 0 := by
    obtain ⟨hchild, houtside, _⟩ := group_leaf_lift_values A D P b ε (κ ε) (hR ε D) x
    have heq (v w : Child Q) : g P b x (ρ.child Q v) = g P b x (ρ.child Q w) := by
      dsimp only [g]
      rcases h with hd | ⟨u, hu⟩
      · rw [houtside _ (fun hv => Set.disjoint_left.mp hd hv (rep_mem Q v)),
          houtside _ (fun hw => Set.disjoint_left.mp hd hw (rep_mem Q w))]
      · rw [hchild u _ (mem_childMinima.mpr (hu (rep_mem Q v))),
          hchild u _ (mem_childMinima.mpr (hu (rep_mem Q w)))]
    funext z
    simp only [f, mergerLeafField, edgeDifference, heq ((ends Q).head z) ((ends Q).tail z),
      sub_self, mul_zero, Pi.zero_apply]
  have sq_bound (P Q : Merger U) (b : Bottom D P) (x : ExactGroupSpace A D P b ε) :
      ∑ z, f P Q b x z ^ 2 ≤ L * r P Q ^ 2 * e P b x := by
    let y := harmonicExtension D P b (normalizedMergerStiffness P ε (κ ε))
      (hR ε D P b) *ᵥ x.val
    let n := ∑ v, x.val v ^ 2
    have hn : 0 ≤ n := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hval (m : Minimum U) : g P b x m ^ 2 ≤ H ^ 2 * n := by
      obtain ⟨hchild, houtside, _⟩ := group_leaf_lift_values A D P b ε (κ ε) (hR ε D) x
      by_cases hm : m ∈ mergerLeaves P
      · obtain ⟨v, hv, hmv⟩ := hm
        let u : Child P := ⟨v, hv⟩
        rw [show g P b x m = y u from hchild u m (mem_childMinima.mpr hmv)]
        exact (Finset.single_le_sum (fun w _ => sq_nonneg (y w)) (Finset.mem_univ u)).trans
          (forms P b x).1
      · rw [show g P b x m = 0 from houtside m hm, zero_pow (by decide : 2 ≠ 0)]
        exact mul_nonneg (sq_nonneg _) hn
    -- Squaring the exponential factor gives the ratio of the two thermal scales.
    have hscale : thermalScale d Q.val.1 ε = thermalScale d P.val.1 ε * r P Q ^ 2 := by
      unfold r
      rw [thermalScale, thermalScale, mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 2
      ring
    have hnorm (z : MergerEdge Q) :
        f P Q b x z ^ 2 ≤ (K * thermalScale d Q.val.1 ε) * (4 * H ^ 2 * n) := by
      let u := g P b x (ρ.child Q ((ends Q).head z))
      let v := g P b x (ρ.child Q ((ends Q).tail z))
      have hdiff : (u - v) ^ 2 ≤ 4 * H ^ 2 * n := by
        nlinarith only [hval (ρ.child Q ((ends Q).head z)),
          hval (ρ.child Q ((ends Q).tail z)), sq_nonneg (u + v)]
      change (Real.sqrt (κ ε z.val) * (u - v)) ^ 2 ≤ _
      rw [mul_pow, Real.sq_sqrt (hκ ε z.val).2.le]
      exact mul_le_mul (hweight ε (hε.trans (min_le_right _ _)) Q z) hdiff
        (sq_nonneg _) (mul_nonneg hK.le (scale_pos Q).le)
    calc
      _ ≤ ∑ _z : MergerEdge Q, (K * thermalScale d Q.val.1 ε) * (4 * H ^ 2 * n) :=
        Finset.sum_le_sum fun z _ => hnorm z
      _ ≤ N * ((K * thermalScale d Q.val.1 ε) * (4 * H ^ 2 * n)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right ((hN₀ ⟨Q, complete Q⟩).trans (le_max_left _ _))
          (mul_nonneg (mul_nonneg hK.le (scale_pos Q).le) (by positivity))
      _ = L * r P Q ^ 2 * (l * thermalScale d P.val.1 ε * n) := by
        rw [hscale]
        dsimp only [L]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (forms P b x).2.2.2.1
        (mul_nonneg hL.le (sq_nonneg _))
  constructor
  · intro P Q b x _ f₀
    refine ⟨vanish P Q b x, fun _ => ?_⟩
    change Real.sqrt _ ≤ C * r P Q * Real.sqrt (e P b x)
    apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hJL.le, Real.sq_sqrt (energy_nonneg P b x)]
    exact (sq_bound P Q b x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hL.le hJ) (sq_nonneg _))
      (energy_nonneg P b x))
  intro x a
  let E (i : GroupIndex D ps) := e i.1.val i.2 (x.1 i)
  let F (Q : ↥ps) (i : GroupIndex D ps) (z : MergerEdge Q.val) :=
    if i.1 = Q then 0 else f i.1.val Q.val i.2 (x.1 i) z
  let R := Real.exp (-c / ε)
  have cross (Q : ↥ps) (i : GroupIndex D ps) : ∑ z, F Q i z ^ 2 ≤ L * R ^ 2 * E i := by
    have hE : 0 ≤ E i := energy_nonneg i.1.val i.2 (x.1 i)
    have hnonneg : 0 ≤ L * R ^ 2 * E i := by positivity
    by_cases heq : i.1 = Q
    · simpa only [F, heq, ite_true, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
        using hnonneg
    have hne : i.1.val ≠ Q.val := fun h => heq (Subtype.ext h)
    simp only [F, heq, ite_false]
    rcases merger_leaf_sets_disjoint_or_nested i.1.val Q.val hne with hd | ⟨hlt, _⟩ | ⟨_, hv⟩
    · simp only [vanish _ _ _ _ (.inl hd), Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
        Finset.sum_const_zero]
      exact hnonneg
    · have hr : r i.1.val Q.val ≤ R := Real.exp_le_exp.mpr (by
        dsimp only [r, R]
        rw [← div_div]
        apply div_le_div_of_nonneg_right _ ε.property.1.le
        simpa only [neg_div] using neg_le_neg (hgap _ _ hlt))
      exact (sq_bound _ _ _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hr 2) hL.le) hE)
    · obtain ⟨v, hv, _⟩ := hv
      simp only [vanish _ _ _ _ (.inr ⟨v, hv⟩), Pi.zero_apply, zero_pow (by decide : 2 ≠ 0),
        Finset.sum_const_zero]
      exact hnonneg
  have hfield (Q : ↥ps) (z : MergerEdge Q.val) :
      mergerLeafField ρ Q.val (ends Q.val) (κ ε) a z -
        ownMergerField A D ps ε (κ ε) (hR ε D) ends x Q z = ∑ i, F Q i z :=
    mergerLeafField_sumLeafLift_sub_own A D ps ε (κ ε) (hR ε D) ρ ends x Q z
  have hcard : (Fintype.card (GroupIndex D ps) : ℝ) ≤ M :=
    (hM₀ D).trans (le_max_left _ _)
  have htotal : 0 ≤ ∑ i, E i := Finset.sum_nonneg fun i _ => energy_nonneg _ _ (x.1 i)
  simp_rw [hfield]
  change Real.sqrt _ ≤ C * R * Real.sqrt (∑ i, E i)
  apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt hJL.le, Real.sq_sqrt htotal]
  -- Apply Cauchy–Schwarz over the group index before summing over the edges.
  have hsum (Q : ↥ps) :
      ∑ z, (∑ i, F Q i z) ^ 2 ≤ M * (L * R ^ 2 * ∑ i, E i) := by
    calc
      _ ≤ ∑ z, M * ∑ i, F Q i z ^ 2 := Finset.sum_le_sum fun z _ =>
        (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => F Q i z)).trans
          (by
            rw [Finset.card_univ]
            exact mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = M * ∑ i, ∑ z, F Q i z ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ M * (L * R ^ 2 * ∑ i, E i) := by
        rw [Finset.mul_sum Finset.univ _ (L * R ^ 2)]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => cross Q i)
          (zero_lt_one.trans_le hM).le
  calc
    _ ≤ ∑ _Q : ↥ps, M * (L * R ^ 2 * ∑ i, E i) :=
      Finset.sum_le_sum fun Q _ => hsum Q
    _ ≤ ((ps.card : ℝ) + 1) * (M * (L * R ^ 2 * ∑ i, E i)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = _ := by dsimp only [J]; ring

end EyringKramer.Multiwell.Hierarchy

end
