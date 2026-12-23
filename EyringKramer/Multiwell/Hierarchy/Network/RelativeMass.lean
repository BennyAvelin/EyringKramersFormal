/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EyringKramer.Multiwell.Hierarchy.Geometry.MergerComponents
public import EyringKramer.Multiwell.Hierarchy.Network.GroupForms
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MergerTree
import EyringKramer.Multiwell.Hierarchy.Geometry.ChildBottom
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels
import EyringKramer.Multiwell.Hierarchy.LocalSeries
import EyringKramer.Multiwell.Hierarchy.Network.ExactData
import EyringKramer.Multiwell.Hierarchy.Perturbation.OrientedEndpoints
import EyringKramer.Multiwell.Spectral.Local.Objects

/-! # Relative mass estimates for groups of merger children -/

public section

open Set
open Matrix
open Relation (ReflTransGen)

namespace EyringKramer.Multiwell.Hierarchy

open Classical in
/-- Distinct mergers have disjoint leaves, or the lower merger lies in one child of the higher. -/
theorem merger_leaf_sets_disjoint_or_nested {d : ℕ} {U : MorsePotential d}
    (P Q : Merger U) (hne : P ≠ Q) :
    Disjoint (mergerLeaves P) (mergerLeaves Q) ∨
      (P.val.1 < Q.val.1 ∧ ∃! v : Child Q, mergerLeaves P ⊆ clusterLeaves U v.val) ∨
      (Q.val.1 < P.val.1 ∧ ∃! v : Child P, mergerLeaves Q ⊆ clusterLeaves U v.val) := by
  rcases Set.disjoint_or_nonempty_inter (mergerLeaves P) (mergerLeaves Q) with
    hd | ⟨m, hmP, hmQ⟩
  · exact Or.inl hd
  let sublevel (s : ℝ) : Set (Spectral.Point d) := {x | U.U x < s}
  have walk (R : Merger U) (v w : Child R) :
      ReflTransGen (separatingAdjacent U R.val.1) v.val w :=
    (mem_merger_children_iff_reachable R v w.val).mp w.property
  have nested (R S : Merger U) (hlt : R.val.1 < S.val.1)
      (hmR : m ∈ mergerLeaves R) (hmS : m ∈ mergerLeaves S) :
      ∃! v : Child S, mergerLeaves R ⊆ clusterLeaves U v.val := by
    have ⟨a, ha, hma⟩ := hmR
    obtain ⟨b, hb, hmb⟩ := hmS
    let v : Child R := ⟨a, ha⟩
    let w : Child S := ⟨b, hb⟩
    have hw := child_eq_connectedComponentIn w hmb
    refine ⟨w, ?_, fun u hu =>
      Subtype.ext ((child_eq_connectedComponentIn u (hu hmR)).trans hw.symm)⟩
    rintro n ⟨c, hc, hnc⟩
    by_cases hac : a = c
    · have hmono : sublevel R.val.1 ⊆ sublevel S.val.1 :=
        fun _ hx => (show U.U _ < R.val.1 from hx).trans hlt
      have hv := child_eq_connectedComponentIn v hma
      have hna : n.val ∈ a := hac.symm ▸ hnc
      exact hw.symm ▸ connectedComponentIn_mono m.val hmono (hv ▸ hna)
    · obtain ⟨hmn, hheight⟩ := communicationHeight_eq_of_separatingChain R.val.1 a c hac
        (walk R v ⟨c, hc⟩) m n hma hnc
      exact hw.symm ▸ (((communication_height_strict_threshold m n hmn).2.2.2.2 S.val.1).mpr
        (hheight.symm ▸ hlt)).2
  rcases lt_trichotomy P.val.1 Q.val.1 with hlt | heq | hgt
  · exact Or.inr (Or.inl ⟨hlt, nested P Q hlt hmP hmQ⟩)
  · exact (hne (merger_eq_of_height_eq_of_common_leaf heq hmP hmQ)).elim
  · exact Or.inr (Or.inr ⟨hgt, nested Q P hgt hmQ hmP⟩)

open Classical in
/-- The diagonal leaf mass is the active mass plus the exponentially small relay mass. -/
theorem group_leaf_mass_diagonal {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det) :
    ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (D : Pins U) (ε : Spectral.Noise), (ε : ℝ) ≤ δ →
        ∀ (P : Merger U) (b : Bottom D P) (x : ExactGroupSpace A D P b ε),
          let y := harmonicExtension D P b (normalizedMergerStiffness P ε (κ ε))
            (hR ε D P b) *ᵥ x.val
          let f := (groupLeafLift D P b (normalizedMergerStiffness P ε (κ ε))
            (hR ε D P b) x.val)
          let p := (groupMass A D P b ε x.val)
          leafMassPair A ε f f =
            p + ∑ v : RelayChild D P b, childMass A P v.val ε * y v.val ^ 2 ∧
          |leafMassPair A ε f f - p| ≤ C * Real.exp (-c / ε) * p := by
  let ends := MergerEndpoints.canonical (U := U)
  obtain ⟨l, H, δ₁, hl, hH, hδ₁, hδ₁one, hforms⟩ :=
    exact_group_form_bounds A B κ hκ hR ends
  obtain ⟨_, Q, F, _, hF, ⟨seq, hseq⟩, _, _, _⟩ := exists_local_library_inputs B
  obtain ⟨M, δ₂, hM, hδ₂, _, hseries⟩ := local_series B κ (fun ε z => (hκ ε z).1)
    Q F hF seq hseq 0
  let : Finite (Merger U) := (finite_separatingLevels_edges_mergers U).2.2.1
  obtain ⟨K₀, hK₀⟩ := Finite.exists_le fun i : Σ P : Merger U, Child P =>
    childMassCoeff i.1 i.2 Q 0
  let K := max K₀ 1 + M
  have hK : 0 < K := add_pos (zero_lt_one.trans_le (le_max_right _ _)) hM
  let I := Option (Σ (D : Pins U) (P : Merger U) (b : Bottom D P), RelayChild D P b)
  let : Fintype I := Fintype.ofFinite I
  let gap : I → ℝ
    | none => 1
    | some ⟨_, P, b, v⟩ => childBottom P v.val - b.val
  have hgap (D : Pins U) (P : Merger U) (b : Bottom D P) (v : RelayChild D P b) :
      b.val < childBottom P v.val := ((Finset.mem_filter.mp v.property).2).1
  let c := Finset.univ.inf' Finset.univ_nonempty gap
  have hc : 0 < c := by
    apply (Finset.lt_inf'_iff Finset.univ_nonempty).mpr
    rintro (_ | ⟨D, P, b, v⟩) _
    · exact one_pos
    · exact sub_pos.mpr (hgap D P b v)
  refine ⟨K * H ^ 2 / l, c, min δ₁ δ₂, div_pos (mul_pos hK (pow_pos hH _)) hl, hc,
    lt_min hδ₁ hδ₂, (min_le_left _ _).trans hδ₁one, ?_⟩
  intro D ε hε P b x y f p
  obtain ⟨hconst, houtside, _⟩ := group_leaf_lift_values A D P b ε (κ ε) (hR ε D) x
  change ∀ v, ∀ m ∈ childMinima P v, f m = y v at hconst
  change ∀ m ∉ mergerLeaves P, f m = 0 at houtside
  let w (z : MergerEdge P) := normalizedEdgeWeight d P.val.1 ε (κ ε z.val)
  obtain ⟨_, hext⟩ :=
    harmonic_extension_minimizes D P b (normalizedMergerStiffness P ε (κ ε))
      (merger_stiffness_form P (ends P) w).1
      (relay_block_posDef D P b w fun z =>
        div_pos (hκ ε z.val).2 (Spectral.energy_scale_pos d P.val.1 ε))
  obtain ⟨hyA, _, hyG, _⟩ := hext x.val
  change ∀ v : ActiveChild D P b, y v.val = x.val v at hyA
  change ∀ v ∈ groundChildren D P b, y v = 0 at hyG
  obtain ⟨_, hAR, hAG, hRG, hpartition, _⟩ := available_children_partition D P b
  let mass (v : Child P) := childMass A P v ε * y v ^ 2
  have hleaf : leafMassPair A ε f f = ∑ v : Child P, mass v := by
    simpa only [mass, pow_two, ← mul_assoc] using
      leafMassPair_eq_sum_childMass A P ε f f y y hconst hconst
        (fun m hm => mul_eq_zero_of_left (houtside m hm) _)
  have hactive : ∑ v : ActiveChild D P b, mass v.val = p := by
    unfold p groupMass
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    dsimp only [mass]
    have hscale : thermalScale d b.val ε ≠ 0 :=
      (Spectral.energy_scale_pos d b.val ε).ne'
    rw [hyA, normalizedChildMass_eq_div, ← mul_assoc,
      mul_div_cancel₀ _ hscale]
  have hground : ∑ v ∈ groundChildren D P b, mass v = 0 :=
    Finset.sum_eq_zero fun v hv => by simp only [mass, hyG v hv, zero_pow (by decide : 2 ≠ 0),
      mul_zero]
  have hdiag : leafMassPair A ε f f = p + ∑ v : RelayChild D P b, mass v.val := by
    rw [hleaf, ← hpartition, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hAG, hRG⟩),
      Finset.sum_union hAR, hground, add_zero,
      ← Finset.sum_coe_sort (activeChildren D P b) mass, hactive,
      ← Finset.sum_coe_sort (relayChildren D P b) mass]
  refine ⟨hdiag, ?_⟩
  have hmass (v : RelayChild D P b) :
      childMass A P v.val ε ≤ K * thermalScale d b.val ε * Real.exp (-c / ε) := by
    have hε₂ := hε.trans (min_le_right δ₁ δ₂)
    have hremainder := (hseries ε hε₂).2.2 P v.val
    simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, pow_one, one_mul] at hremainder
    have hnormalized : childMass A P v.val ε / thermalScale d (childBottom P v.val) ε ≤ K := by
      have herr := (le_abs_self _).trans hremainder
      have hcoeff := (hK₀ ⟨P, v.val⟩).trans (le_max_left K₀ 1)
      have hnoise := mul_le_mul_of_nonneg_left ε.property.2 hM.le
      dsimp only [K]
      linarith only [herr, hcoeff, hnoise]
    have hcv : c ≤ childBottom P v.val - b.val :=
      Finset.inf'_le gap (Finset.mem_univ (some ⟨D, P, b, v⟩))
    have hscale : thermalScale d (childBottom P v.val) ε ≤
        thermalScale d b.val ε * Real.exp (-c / ε) := by
      rw [thermalScale, thermalScale, mul_assoc, ← Real.exp_add, ← add_div]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith only [hcv]) ε.property.1.le))
        (Real.rpow_nonneg ε.property.1.le _)
    calc
      childMass A P v.val ε ≤ K * thermalScale d (childBottom P v.val) ε :=
        (div_le_iff₀ (Spectral.energy_scale_pos d (childBottom P v.val) ε)).mp hnormalized
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hscale hK.le
  obtain ⟨hy, hp, _⟩ := hforms D ε (hε.trans (min_le_left δ₁ δ₂)) P b x
  let E := Real.exp (-c / ε)
  have hfactor : 0 ≤ K * thermalScale d b.val ε * E :=
    mul_nonneg (mul_nonneg hK.le (Spectral.energy_scale_pos d b.val ε).le) (Real.exp_pos _).le
  have hsum : (∑ v : RelayChild D P b, y v.val ^ 2) ≤ ∑ v : Child P, y v ^ 2 := by
    rw [Finset.sum_coe_sort (relayChildren D P b) (fun v => y v ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => sq_nonneg (y v)
  rw [hdiag, add_sub_cancel_left, abs_of_nonneg (Finset.sum_nonneg fun v _ =>
    mul_nonneg ((positive_exact_group_masses A P).1 v.val ε).le (sq_nonneg _))]
  calc
    ∑ v : RelayChild D P b, mass v.val ≤
        K * thermalScale d b.val ε * E * ∑ v : RelayChild D P b, y v.val ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hmass v) (sq_nonneg _)
    _ ≤ K * thermalScale d b.val ε * E * (H ^ 2 * ∑ v, x.val v ^ 2) :=
      mul_le_mul_of_nonneg_left (hsum.trans hy) hfactor
    _ = (K * H ^ 2 / l * E) * (l * thermalScale d b.val ε * ∑ v, x.val v ^ 2) := by
      field_simp [hl.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hp
      (mul_nonneg (div_nonneg (mul_nonneg hK.le (sq_nonneg _)) hl.le) (Real.exp_pos _).le)

open Classical in
/-- A leaf mass bound on the support of the second factor yields the half-gap rate. -/
private theorem leafMassPair_bound_at_second_bottom {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (ε : Spectral.Noise) (f g : Minimum U → ℝ)
    {K H b b' p q : ℝ} (hK : 0 < K) (hH : 0 < H)
    (hf : ∀ m, thermalScale d b ε * f m ^ 2 ≤ H * p)
    (hg : ∀ m, thermalScale d b' ε * g m ^ 2 ≤ H * q)
    (hmass : ∀ m, g m ≠ 0 → minimumBallMass A m ε ≤ K * thermalScale d b' ε) :
    |leafMassPair A ε f g| ≤ (Fintype.card (Minimum U) * (K * H)) *
      Real.exp (-(b' - b) / (2 * ε)) * Real.sqrt (p * q) := by
  let E := Real.exp (-(b' - b) / (2 * ε))
  have hscale : thermalScale d b' ε = E ^ 2 * thermalScale d b ε := by
    unfold thermalScale E
    rw [mul_left_comm, pow_two, ← Real.exp_add, ← Real.exp_add]
    congr 2
    field_simp [ε.property.1.ne']
    ring
  let M := fun m => minimumBallMass A m ε
  have hw (m : Minimum U) (_ : m ∈ Finset.univ) : 0 ≤ M m := by
    rw [show M m = _ from minimumBallMass_eq_integral A m ε]
    exact MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le
  have bounds (m : Minimum U) (_ : m ∈ Finset.univ) (_ : f m ≠ 0) (hm : g m ≠ 0) :
      M m * f m ^ 2 ≤ K * E ^ 2 * (H * p) ∧ M m * g m ^ 2 ≤ K * (H * q) := by
    have h₁ : M m * f m ^ 2 ≤ K * E ^ 2 * (H * p) := calc
      _ ≤ (K * thermalScale d b' ε) * f m ^ 2 :=
        mul_le_mul_of_nonneg_right (hmass m hm) (sq_nonneg _)
      _ = (K * E ^ 2) * (thermalScale d b ε * f m ^ 2) := by rw [hscale]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hf m) (mul_nonneg hK.le (sq_nonneg _))
    have h₂ : M m * g m ^ 2 ≤ K * (H * q) := calc
      _ ≤ (K * thermalScale d b' ε) * g m ^ 2 :=
        mul_le_mul_of_nonneg_right (hmass m hm) (sq_nonneg _)
      _ = K * (thermalScale d b' ε * g m ^ 2) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hg m) hK.le
    exact ⟨h₁, h₂⟩
  unfold leafMassPair
  refine (abs_sum_mul_mul_le_card_mul_sqrt Finset.univ M f g hw bounds).trans_eq ?_
  rw [Finset.card_univ,
    show (K * E ^ 2 * (H * p)) * (K * (H * q)) = (K * H * E) ^ 2 * (p * q) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ K * H * E)]
  unfold E
  ring

open Classical in
/-- Leaf lifts on disjoint mergers pair to zero, with exponential separation across bottoms. -/
theorem group_leaf_mass_separation {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (D : Pins U) (ε : Spectral.Noise), (ε : ℝ) ≤ δ →
      (∀ (P Q : Merger U) (b : Bottom D P) (b' : Bottom D Q)
          (x : ExactGroupSpace A D P b ε) (y : ExactGroupSpace A D Q b' ε),
        let f := (groupLeafLift D P b (normalizedMergerStiffness P ε (κ ε))
          (hR ε D P b) x.val)
        let g := (groupLeafLift D Q b' (normalizedMergerStiffness Q ε (κ ε))
          (hR ε D Q b') y.val)
        (Disjoint (mergerLeaves P) (mergerLeaves Q) → leafMassPair A ε f g = 0) ∧
        (b.val < b'.val → (P = Q ∨ ∃ v : Child P, mergerLeaves Q ⊆ clusterLeaves U v.val ∧
          (harmonicExtension D P b (normalizedMergerStiffness P ε (κ ε))
            (hR ε D P b) *ᵥ x.val) v ≠ 0) →
          |leafMassPair A ε f g| ≤ C * Real.exp (-(b'.val - b.val) / (2 * ε)) *
            Real.sqrt ((groupMass A D P b ε x.val) * (groupMass A D Q b' ε y.val)))) ∧
      (D = ∅ → ∀ (P : Merger U) (b : Bottom D P) (x : ExactGroupSpace A D P b ε) (t : ℝ),
        let b₀ := sInf (Set.range U.U)
        b₀ < b.val →
          |leafMassPair A ε (scalarLeafLift t)
              (groupLeafLift D P b (normalizedMergerStiffness P ε (κ ε)) (hR ε D P b) x.val)| ≤
            C * Real.exp (-(b.val - b₀) / (2 * ε)) *
              Real.sqrt (scalarLeafMass A ε t * (groupMass A D P b ε x.val))) := by
  let ends := MergerEndpoints.canonical (U := U)
  obtain ⟨l, L, δ₁, hl, _, hδ₁, hδ₁one, hforms⟩ :=
    exact_group_form_bounds A B κ hκ hR ends
  obtain ⟨l₀, _, δ₂, hl₀, _, hδ₂, _, hscalar⟩ := scalar_leaf_mass_scale A
  obtain ⟨_, Q, F, _, hF, ⟨seq, hseq⟩, _, _, _⟩ := exists_local_library_inputs B
  obtain ⟨M, δ₃, hM, hδ₃, _, hseries⟩ :=
    local_series B κ (fun ε z => (hκ ε z).1) Q F hF seq hseq 0
  let coefficient (m : Minimum U) : ℝ :=
    (2 * Real.pi) ^ ((d : ℝ) / 2) / Real.sqrt (hessianMatrix U.U U.smooth m.val).det *
      massCoeff (hessianMatrix U.U U.smooth m.val) (Q m) (jet U.U U.smooth m.val) 0
  obtain ⟨K₀, hK₀⟩ := Finite.exists_le coefficient
  let K := max K₀ 1 + M
  have hK : 0 < K := add_pos (zero_lt_one.trans_le (le_max_right _ _)) hM
  let H := max (L ^ 2 / l) l₀⁻¹
  have hH : 0 < H := (inv_pos.mpr hl₀).trans_le (le_max_right _ _)
  let C := max 1 ((Fintype.card (Minimum U) : ℝ) * (K * H))
  have hC : (Fintype.card (Minimum U) : ℝ) * (K * H) ≤ C := le_max_right _ _
  refine ⟨C, min δ₁ (min δ₂ δ₃), zero_lt_one.trans_le (le_max_left _ _),
    lt_min hδ₁ (lt_min hδ₂ hδ₃), (min_le_left _ _).trans hδ₁one, ?_⟩
  intro D ε hε
  obtain ⟨hε₁, hε₂, hε₃⟩ := le_min_iff.mp hε |>.imp_right le_min_iff.mp
  have hminimum (m : Minimum U) : minimumBallMass A m ε ≤
      K * thermalScale d (U.U m.val) ε := by
    have hrem := (hseries ε hε₃).2.1 m
    simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, pow_one, one_mul] at hrem
    change |minimumBallMass A m ε / thermalScale d (U.U m.val) ε - coefficient m| ≤
      M * (ε : ℝ) at hrem
    apply (div_le_iff₀ (Spectral.energy_scale_pos d _ ε)).mp
    change minimumBallMass A m ε / thermalScale d (U.U m.val) ε ≤ K
    have herr := (le_abs_self _).trans hrem
    have hcoeff := (hK₀ m).trans (le_max_left K₀ 1)
    have hnoise := mul_le_mul_of_nonneg_left ε.property.2 hM.le
    dsimp only [K]
    linarith only [herr, hcoeff, hnoise]
  have liftBounds (P : Merger U) (b : Bottom D P) (x : ExactGroupSpace A D P b ε) :
      let f := groupLeafLift D P b (normalizedMergerStiffness P ε (κ ε)) (hR ε D P b) x.val
      (∀ m ∉ mergerLeaves P, f m = 0) ∧
        (∀ m, thermalScale d b.val ε * f m ^ 2 ≤ H * groupMass A D P b ε x.val) ∧
        ∀ m, f m ≠ 0 → minimumBallMass A m ε ≤ K * thermalScale d b.val ε := by
    intro f
    let T := harmonicExtension D P b (normalizedMergerStiffness P ε (κ ε)) (hR ε D P b)
    let p := groupMass A D P b ε x.val
    let n := ∑ v, x.val v ^ 2
    obtain ⟨hvalues, houtside, _, _, hchild⟩ :=
      group_leaf_lift_values A D P b ε (κ ε) (hR ε D) x
    change ∀ m ∉ mergerLeaves P, f m = 0 at houtside
    obtain ⟨hT, hp, _⟩ := hforms D ε hε₁ P b x
    change (∑ v : Child P, (T *ᵥ x.val) v ^ 2) ≤ L ^ 2 * n at hT
    change l * thermalScale d b.val ε * n ≤ p at hp
    have hp₀ : 0 ≤ p := (mul_nonneg (mul_nonneg hl.le
      (Spectral.energy_scale_pos d b.val ε).le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hp
    refine ⟨houtside, ?_, ?_⟩
    · intro m
      have hcoord : f m ^ 2 ≤ L ^ 2 * n := by
        by_cases hm : m ∈ mergerLeaves P
        · obtain ⟨v, hv, hmv⟩ := hm
          let w : Child P := ⟨v, hv⟩
          rw [show f m = (T *ᵥ x.val) w from hvalues w m (mem_childMinima.mpr hmv)]
          exact (Finset.single_le_sum (f := fun u : Child P => (T *ᵥ x.val) u ^ 2)
            (fun u _ => sq_nonneg _) (Finset.mem_univ w)).trans hT
        · rw [houtside m hm, zero_pow (by decide : 2 ≠ 0)]
          exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc
        _ ≤ thermalScale d b.val ε * (L ^ 2 * n) :=
          mul_le_mul_of_nonneg_left hcoord (Spectral.energy_scale_pos d b.val ε).le
        _ = (L ^ 2 / l) * (l * thermalScale d b.val ε * n) := by field_simp
        _ ≤ (L ^ 2 / l) * p := mul_le_mul_of_nonneg_left hp (div_nonneg (sq_nonneg _) hl.le)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hp₀
    · intro m hm
      obtain ⟨v, hv, hmv⟩ : m ∈ mergerLeaves P := by
        by_contra h
        exact hm (houtside m h)
      let w : Child P := ⟨v, hv⟩
      have hmw : m ∈ childMinima P w := mem_childMinima.mpr hmv
      have hTne : (T *ᵥ x.val) w ≠ 0 := (hvalues w m hmw) ▸ hm
      obtain ⟨m₀, _, hbottom, hleast⟩ := exists_childBottom_minimum P w
      have hle : b.val ≤ U.U m.val :=
        (hchild w hTne).2.2.trans (hbottom ▸ hleast m hmw)
      refine (hminimum m).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hle) ε.property.1.le))
        (Real.rpow_nonneg ε.property.1.le _)
  have hconstant (b b' p q : ℝ) :
      (Fintype.card (Minimum U) * (K * H)) * Real.exp (-(b' - b) / (2 * ε)) *
          Real.sqrt (p * q) ≤ C * Real.exp (-(b' - b) / (2 * ε)) * Real.sqrt (p * q) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le)
      (Real.sqrt_nonneg _)
  constructor
  · intro P Q' b b' x y f g
    obtain ⟨hfout, hf, _⟩ := liftBounds P b x
    obtain ⟨hgout, hg, hm⟩ := liftBounds Q' b' y
    constructor
    · intro hdisj
      apply Finset.sum_eq_zero
      intro m _
      by_cases hmem : m ∈ mergerLeaves P
      · have hnot : m ∉ mergerLeaves Q' := fun hm' => Set.disjoint_left.mp hdisj hmem hm'
        simp only [show g m = 0 from hgout m hnot, mul_zero]
      · simp only [show f m = 0 from hfout m hmem, mul_zero, zero_mul]
    · intro _ _
      exact (leafMassPair_bound_at_second_bottom A ε f g hK hH hf hg hm).trans
        (hconstant _ _ _ _)
  · intro _ P b x t b₀ _
    obtain ⟨_, hg, hm⟩ := liftBounds P b x
    obtain ⟨ρ⟩ := exists_tree_representatives (U := U)
    have hlower : l₀ * thermalScale d b₀ ε * t ^ 2 ≤ scalarLeafMass A ε t :=
      ((hscalar ε hε₂).2.2 t).1
    have hscalar₀ : 0 ≤ scalarLeafMass A ε t :=
      (mul_nonneg (mul_nonneg hl₀.le (Spectral.energy_scale_pos d b₀ ε).le) (sq_nonneg _)).trans
        hlower
    have hf (m : Minimum U) :
        thermalScale d b₀ ε * scalarLeafLift t m ^ 2 ≤ H * scalarLeafMass A ε t := by
      rw [(scalar_leaf_lift_forms A ∅ ρ ends ε (κ ε) t).1 m]
      calc
        _ = l₀⁻¹ * (l₀ * thermalScale d b₀ ε * t ^ 2) := by field_simp
        _ ≤ l₀⁻¹ * scalarLeafMass A ε t :=
          mul_le_mul_of_nonneg_left hlower (inv_nonneg.mpr hl₀.le)
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hscalar₀
    exact (leafMassPair_bound_at_second_bottom A ε (scalarLeafLift t) _ hK hH hf hg hm).trans
      (hconstant _ _ _ _)

open Classical in
/-- Equal-bottom nested and scalar pairings cancel exactly on the active children. -/
theorem group_leaf_mass_tie_cancellation {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det) :
    ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (D : Pins U) (ε : Spectral.Noise), (ε : ℝ) ≤ δ →
        (∀ (P Q : Merger U) (b : Bottom D P) (b' : Bottom D Q)
          (x : ExactGroupSpace A D P b ε) (y : ExactGroupSpace A D Q b' ε) (v : Child P),
          Q.val.1 < P.val.1 → mergerLeaves Q ⊆ clusterLeaves U v.val →
          (harmonicExtension D P b (normalizedMergerStiffness P ε (κ ε))
            (hR ε D P b) *ᵥ x.val) v ≠ 0 → b.val = b'.val →
          groundChildren D Q b' = ∅ ∧
            (∑ w : ActiveChild D Q b', childMass A Q w.val ε * y.val w) = 0 ∧
            |leafMassPair A ε
              (groupLeafLift D P b (normalizedMergerStiffness P ε (κ ε)) (hR ε D P b) x.val)
              (groupLeafLift D Q b' (normalizedMergerStiffness Q ε (κ ε)) (hR ε D Q b') y.val)| ≤
            C * Real.exp (-c / ε) *
              Real.sqrt ((groupMass A D P b ε x.val) * (groupMass A D Q b' ε y.val))) ∧
        (D = ∅ → ∀ (P : Merger U) (b : Bottom D P) (x : ExactGroupSpace A D P b ε) (t : ℝ),
          b.val = sInf (Set.range U.U) → groundChildren D P b = ∅ ∧
            (∑ w : ActiveChild D P b, childMass A P w.val ε * x.val w) = 0 ∧
            |leafMassPair A ε (scalarLeafLift t)
              (groupLeafLift D P b (normalizedMergerStiffness P ε (κ ε)) (hR ε D P b) x.val)| ≤
            C * Real.exp (-c / ε) *
              Real.sqrt (scalarLeafMass A ε t * (groupMass A D P b ε x.val))) := by
  obtain ⟨K, gap, δ, hK, hgap, hδ, hδ₁, hdiag⟩ := group_leaf_mass_diagonal A B κ hκ hR
  let ends := MergerEndpoints.canonical (U := U)
  let c := gap / 2
  let C := Real.sqrt ((1 + K) * K)
  have hc : 0 < c := half_pos hgap
  refine ⟨C, c, δ, Real.sqrt_pos.2 (by positivity), hc, hδ, hδ₁, ?_⟩
  intro D ε hε
  let E := Real.exp (-c / ε)
  have hE : E ^ 2 = Real.exp (-gap / ε) := by
    dsimp only [E]
    rw [pow_two, ← Real.exp_add]
    congr 1
    dsimp [c]
    ring
  have hexp : Real.exp (-gap / ε) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hgap.le) ε.property.1.le)
  let lift (P : Merger U) (b : Bottom D P) (x : ExactGroupSpace A D P b ε) :=
    groupLeafLift D P b (normalizedMergerStiffness P ε (κ ε)) (hR ε D P b) x.val
  let coord (P : Merger U) (b : Bottom D P) (x : ExactGroupSpace A D P b ε) :=
    harmonicExtension D P b (normalizedMergerStiffness P ε (κ ε)) (hR ε D P b) *ᵥ x.val
  let M (m : Minimum U) := minimumBallMass A m ε
  have hM (m : Minimum U) : 0 ≤ M m := by
    dsimp only [M]
    rw [minimumBallMass_eq_integral]
    exact MeasureTheory.integral_nonneg fun _ => (Real.exp_pos _).le
  have tie (P : Merger U) (b : Bottom D P) (x : ExactGroupSpace A D P b ε)
      (hG : groundChildren D P b = ∅) (f : Minimum U → ℝ) (a p : ℝ)
      (hf : ∀ m ∈ mergerLeaves P, f m = a) (hp : leafMassPair A ε f f ≤ (1 + K) * p) :
      (∑ v : ActiveChild D P b, childMass A P v.val ε * x.val v) = 0 ∧
        |leafMassPair A ε f (lift P b x)| ≤
          C * E * Real.sqrt (p * groupMass A D P b ε x.val) := by
    let g := lift P b x
    let q := groupMass A D P b ε x.val
    let S := (activeChildren D P b).biUnion (childMinima P)
    let w (z : MergerEdge P) := normalizedEdgeWeight d P.val.1 ε (κ ε z.val)
    obtain ⟨_, hext⟩ :=
      harmonic_extension_minimizes D P b (normalizedMergerStiffness P ε (κ ε))
        (merger_stiffness_form P (ends P) w).1
        (relay_block_posDef D P b w fun z =>
          div_pos (hκ ε z.val).2 (Spectral.energy_scale_pos d P.val.1 ε))
    have ha (v : ActiveChild D P b) : coord P b x v.val = x.val v := (hext x.val).1 v
    have hg (v : ActiveChild D P b) (m : Minimum U) (hm : m ∈ childMinima P v.val) :
        g m = x.val v :=
      ((group_leaf_lift_values A D P b ε (κ ε) (hR ε D) x).1 v.val m hm).trans (ha v)
    have sumActive (φ : ℝ → ℝ) :
        ∑ m ∈ S, M m * φ (g m) =
          ∑ v : ActiveChild D P b, childMass A P v.val ε * φ (x.val v) := by
      exact sum_minimumBallMass_mul_biUnion_childMinima A P ε (activeChildren D P b)
        (fun m => φ (g m)) (fun v => φ (x.val v)) fun v m hm => congrArg φ (hg v m hm)
    have hscale : thermalScale d b.val ε ≠ 0 := (Spectral.energy_scale_pos d b.val ε).ne'
    have hphysical (φ : ℝ → ℝ) :
        thermalScale d b.val ε *
            (∑ v : ActiveChild D P b, normalizedChildMass A P b v.val ε * φ (x.val v)) =
          ∑ v : ActiveChild D P b, childMass A P v.val ε * φ (x.val v) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ => by
        rw [normalizedChildMass_eq_div, ← mul_assoc, mul_div_cancel₀ _ hscale]
    have hmean := ((exact_group_space_forms A D P b ε (κ ε) (hR ε D)).1 x.val).mp x.property hG
    have hzero : (∑ v : ActiveChild D P b, childMass A P v.val ε * x.val v) = 0 := by
      change (∑ v, childMass A P v.val ε * id (x.val v)) = 0
      rw [← hphysical id]
      change thermalScale d b.val ε * (∑ v, normalizedChildMass A P b v.val ε * x.val v) = 0
      rw [hmean, mul_zero]
    refine ⟨hzero, ?_⟩
    have hS (m : Minimum U) (hm : m ∈ S) : m ∈ mergerLeaves P := by
      obtain ⟨v, _, hmv⟩ := Finset.mem_biUnion.mp hm
      exact ⟨v.val, v.property, mem_childMinima.mp hmv⟩
    -- Constancy of the first factor turns the active pairing into the exact mass mean.
    have hcancel : (∑ m ∈ S, M m * f m * g m) = 0 := by
      calc
        _ = a * ∑ m ∈ S, M m * g m := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m hm => by
            rw [hf m (hS m hm), mul_assoc, mul_left_comm (M m) a]
        _ = 0 := by
          rw [show (∑ m ∈ S, M m * g m) = 0 from (sumActive id).trans hzero, mul_zero]
    have hactive : ∑ m ∈ S, M m * g m ^ 2 = q := by
      rw [sumActive (fun t => t ^ 2), ← hphysical (fun t => t ^ 2)]
      rfl
    -- The active leaves carry exactly the group mass, so the diagonal error bounds the rest.
    have hrest : (∑ m ∈ Sᶜ, M m * g m ^ 2) ≤ K * E ^ 2 * q := by
      have hsplit := Finset.sum_add_sum_compl S (fun m => M m * g m ^ 2)
      rw [hactive] at hsplit
      have heq : (∑ m, M m * g m ^ 2) = leafMassPair A ε g g := by
        exact Finset.sum_congr rfl fun m _ => by rw [pow_two, mul_assoc]
      rw [heq] at hsplit
      rw [← add_sub_cancel_left q (∑ m ∈ Sᶜ, M m * g m ^ 2), hsplit, hE]
      exact (le_abs_self _).trans (hdiag D ε hε P b x).2
    have hbnd : (∑ m ∈ Sᶜ, M m * f m ^ 2) ≤ (1 + K) * p := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Sᶜ)
        fun m _ _ => mul_nonneg (hM m) (sq_nonneg _)) ?_
      simpa only [leafMassPair, pow_two, mul_assoc] using hp
    have hsquare (u : Minimum U → ℝ) (m : Minimum U) :
        (Real.sqrt (M m) * |u m|) ^ 2 = M m * u m ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hM m), sq_abs]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt Sᶜ
      (fun m => Real.sqrt (M m) * |f m|) (fun m => Real.sqrt (M m) * |g m|)
    simp only [hsquare] at hcs
    have hterm (m : Minimum U) :
        |M m * f m * g m| = (Real.sqrt (M m) * |f m|) * (Real.sqrt (M m) * |g m|) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hM m), mul_mul_mul_comm,
        Real.mul_self_sqrt (hM m), mul_assoc]
    change |∑ m, M m * f m * g m| ≤ _
    rw [← Finset.sum_add_sum_compl S, hcancel, zero_add]
    calc
      _ ≤ ∑ m ∈ Sᶜ, |M m * f m * g m| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ Real.sqrt (∑ m ∈ Sᶜ, M m * f m ^ 2) *
          Real.sqrt (∑ m ∈ Sᶜ, M m * g m ^ 2) := by simpa only [hterm] using hcs
      _ ≤ Real.sqrt ((1 + K) * p) * Real.sqrt (K * E ^ 2 * q) :=
        mul_le_mul (Real.sqrt_le_sqrt hbnd) (Real.sqrt_le_sqrt hrest)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = C * E * Real.sqrt (p * q) := by
        rw [← Real.sqrt_mul (by
          exact (Finset.sum_nonneg fun m _ => mul_nonneg (hM m) (sq_nonneg (f m))).trans hbnd)]
        rw [show (1 + K) * p * (K * E ^ 2 * q) = ((1 + K) * K) * (E ^ 2 * (p * q)) by ring,
          Real.sqrt_mul (by positivity : 0 ≤ (1 + K) * K), Real.sqrt_mul (sq_nonneg E),
          Real.sqrt_sq (Real.exp_pos _).le, mul_assoc]
  constructor
  · intro P Q b b' x y v _ hnested hne hb
    obtain ⟨hvalue, _, _, _, hchild⟩ := group_leaf_lift_values A D P b ε (κ ε) (hR ε D) x
    obtain ⟨_, hfree, hbottom⟩ := hchild v hne
    obtain ⟨_, _, _, _, _, hground, _⟩ := available_children_partition D Q b'
    have hG : groundChildren D Q b' = ∅ := by
      refine hground.mpr ⟨Set.disjoint_left.mpr ?_, ?_⟩
      · intro m hm hmQ
        exact Finset.disjoint_left.mp hfree hm (mem_childMinima.mpr (hnested hmQ))
      · obtain ⟨m₀, _, he₀, hmin⟩ := exists_childBottom_minimum P v
        intro w
        obtain ⟨m, hm, he, _⟩ := exists_childBottom_minimum Q w
        have hmQ : m ∈ mergerLeaves Q := ⟨w.val, w.val_mem_children, mem_childMinima.mp hm⟩
        rw [← hb, ← he]
        exact hbottom.trans (he₀ ▸ hmin m (mem_childMinima.mpr (hnested hmQ)))
    let f := lift P b x
    let p := groupMass A D P b ε x.val
    have hp₀ : 0 ≤ p := by
      dsimp only [p, groupMass]
      exact mul_nonneg (Spectral.energy_scale_pos d b.val ε).le
        (Finset.sum_nonneg fun w _ =>
          mul_nonneg ((positive_exact_group_masses A P).2 D b w ε).2.le (sq_nonneg _))
    have hp : leafMassPair A ε f f ≤ (1 + K) * p := by
      have hrel : leafMassPair A ε f f - p ≤ K * Real.exp (-gap / ε) * p :=
        (le_abs_self _).trans (hdiag D ε hε P b x).2
      have hsmall := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK.le) hp₀
      linarith only [hrel, hsmall]
    exact ⟨hG, tie Q b' y hG f (coord P b x v) p
      (fun m hm => hvalue v m (mem_childMinima.mpr (hnested hm))) hp⟩
  · intro hD P b x t hb
    obtain ⟨_, _, _, _, _, hground, _⟩ := available_children_partition D P b
    obtain ⟨m₀, hm₀⟩ := exists_global_minimum U
    have hG : groundChildren D P b = ∅ := hground.mpr ⟨by simp [hD], fun v => by
      obtain ⟨m, _, hm, _⟩ := exists_childBottom_minimum P v
      rw [hb, ← hm]
      exact csInf_le ⟨U.U m₀.val, Set.forall_mem_range.mpr hm₀⟩ (Set.mem_range_self m.val)⟩
    obtain ⟨ρ⟩ := exists_tree_representatives (U := U)
    obtain ⟨hconst, _, hmass⟩ := scalar_leaf_lift_forms A ∅ ρ ends ε (κ ε) t
    have hp₀ : 0 ≤ scalarLeafMass A ε t :=
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun m _ => hM m)
    have hp : leafMassPair A ε (scalarLeafLift t) (scalarLeafLift t) ≤
        (1 + K) * scalarLeafMass A ε t := by
      rw [hmass, ← show scalarLeafMass A ε t = _ from rfl, add_mul, one_mul]
      exact le_add_of_nonneg_right (mul_nonneg hK.le hp₀)
    exact ⟨hG, tie P b x hG (scalarLeafLift t) t (scalarLeafMass A ε t) (fun m _ => hconst m) hp⟩

open Classical in
/-- For the fixed ball and box families, conductances and complete merger family, positive
`C`, `c` and `δ ≤ 1` work for all pin sets on `0 < ε ≤ δ`. The summed group lift is a
linear isomorphism to the free-minimum coordinates. Extending its image by zero on the
pins gives a leaf mass whose difference from the direct-sum mass is bounded in absolute
value by `C * exp(-c / ε)` times the direct-sum mass. -/
theorem group_sum_leaf_mass_comparison {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (hR : ∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
      IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
        (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (ps : Finset (Merger U)) (complete : ∀ P, P ∈ ps) :
    ∃ C c δ : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ (D : Pins U) (ε : Spectral.Noise), (ε : ℝ) ≤ δ →
        let F := sumLeafLift A D ps ε (κ ε) (hR ε D)
        (∃ e : GroupSum A D ps ε ≃ₗ[ℝ] (FreeMinimum D → ℝ), e.toLinearMap = F) ∧
          ∀ x : GroupSum A D ps ε,
            let a := extendFreeMinimum D (F x)
            let p := sumGroupMass A D ps ε x
            |leafMassPair A ε a a - p| ≤ C * Real.exp (-c / ε) * p := by
  obtain ⟨K₁, c₁, δ₁, hK₁, hc₁, hδ₁, hδ₁one, hdiag⟩ :=
    group_leaf_mass_diagonal A B κ hκ hR
  obtain ⟨K₂, δ₂, _, hδ₂, _, hsep⟩ := group_leaf_mass_separation A B κ hκ hR
  obtain ⟨K₃, c₃, δ₃, _, hc₃, hδ₃, _, htie⟩ :=
    group_leaf_mass_tie_cancellation A B κ hκ hR
  obtain ⟨l, _, δ₄, hl, _, hδ₄, _, hscalar⟩ := scalar_leaf_mass_scale A
  obtain ⟨ρ⟩ := exists_tree_representatives (U := U)
  let b₀ := sInf (Set.range U.U)
  let I := Option (Σ D : Pins U, GroupIndex D ps)
  let level : I → ℝ
    | none => b₀
    | some ⟨_, i⟩ => i.2.val
  let G := {ij : I × I // level ij.1 < level ij.2}
  -- The fallback value keeps the minimum defined when all bottoms coincide.
  let gap (i : Option G) : ℝ := i.elim 1 (fun ij => (level ij.val.2 - level ij.val.1) / 2)
  let c₀ := Finset.univ.inf' Finset.univ_nonempty gap
  have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (by
    rintro (_ | ij) _
    · exact one_pos
    · exact half_pos (sub_pos.mpr ij.property))
  let c := min c₁ (min c₃ c₀)
  have hc : 0 < c := lt_min hc₁ (lt_min hc₃ hc₀)
  let J (D : Pins U) := GroupIndex D ps ⊕ Fin (zeroSlot D)
  obtain ⟨N₀, hN₀⟩ := Finite.exists_le fun D : Pins U => (Fintype.card (J D) : ℝ)
  let N := max N₀ 1
  let K := max K₁ (max K₂ K₃)
  have hK : 0 < K := hK₁.trans_le (le_max_left _ _)
  let C := N * K
  have hC : 0 < C := mul_pos (zero_lt_one.trans_le (le_max_right _ _)) hK
  refine ⟨C, c, min δ₁ (min δ₂ (min δ₃ (min δ₄ (c / (2 * C))))),
    hC, hc, lt_min hδ₁ (lt_min hδ₂ (lt_min hδ₃ (lt_min hδ₄ (by positivity)))),
    (min_le_left _ _).trans hδ₁one, ?_⟩
  intro D ε hε F
  have hε₁ := hε.trans (min_le_left _ _)
  have hε₂ := hε.trans (min_le_right _ _)
  have hε₃ := hε₂.trans (min_le_right _ _)
  have hε₄ := hε₃.trans (min_le_right _ _)
  obtain ⟨sep, sepScalar⟩ := hsep D ε (hε₂.trans (min_le_left _ _))
  obtain ⟨tie, tieScalar⟩ := htie D ε (hε₃.trans (min_le_left _ _))
  have hscalarPos : 0 < ∑ m : Minimum U, minimumBallMass A m ε :=
    (mul_pos hl (Spectral.energy_scale_pos d b₀ ε)).trans_le
      (hscalar ε (hε₄.trans (min_le_left _ _))).1
  let E := Real.exp (-c / ε)
  have hE (s : ℝ) (hs : c ≤ s) : Real.exp (-s / ε) ≤ E :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hs) ε.property.1.le)
  let idx (P : Merger U) (b : Bottom D P) : I := some ⟨D, ⟨⟨P, complete P⟩, b⟩⟩
  have hgap (i j : I) (h : level i < level j) :
      Real.exp (-(level j - level i) / (2 * ε)) ≤ E := by
    rw [show -(level j - level i) / (2 * (ε : ℝ)) =
      -((level j - level i) / 2) / ε by ring]
    apply hE
    let ij : G := ⟨(i, j), h⟩
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      (Finset.inf'_le gap (Finset.mem_univ (some ij))))
  let f (P : Merger U) (b : Bottom D P) (x : ExactGroupSpace A D P b ε) :=
    groupLeafLift D P b (normalizedMergerStiffness P ε (κ ε)) (hR ε D P b) x.val
  let q (P : Merger U) (b : Bottom D P) (x : ExactGroupSpace A D P b ε) :=
    groupMass A D P b ε x.val
  have hweight (P : Merger U) (b : Bottom D P) (v : ActiveChild D P b) :
      0 < normalizedChildMass A P b v.val ε :=
    ((positive_exact_group_masses A P).2 D b v ε).2
  have hq (P : Merger U) (b : Bottom D P) (x : ExactGroupSpace A D P b ε) :
      0 ≤ q P b x :=
    mul_nonneg (Spectral.energy_scale_pos d b.val ε).le
      (Finset.sum_nonneg fun v _ => mul_nonneg (hweight P b v).le (sq_nonneg _))
  have comm (a a' : Minimum U → ℝ) : leafMassPair A ε a a' = leafMassPair A ε a' a :=
    Finset.sum_congr rfl fun m _ => mul_right_comm _ _ _
  have separation (P Q : Merger U) (b : Bottom D P) (b' : Bottom D Q)
      (x : ExactGroupSpace A D P b ε) (y : ExactGroupSpace A D Q b' ε)
      (h : b.val < b'.val)
      (hn : P = Q ∨ ∃ v : Child P, mergerLeaves Q ⊆ clusterLeaves U v.val ∧
        (harmonicExtension D P b (normalizedMergerStiffness P ε (κ ε))
          (hR ε D P b) *ᵥ x.val) v ≠ 0) :
      |leafMassPair A ε (f P b x) (f Q b' y)| ≤
        K * E * Real.sqrt (q P b x * q Q b' y) :=
    ((sep P Q b b' x y).2 h hn).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_trans (le_max_left K₂ K₃) (le_max_right K₁ _))
          (hgap (idx P b) (idx Q b') h) (Real.exp_pos _).le hK.le) (Real.sqrt_nonneg _))
  have nested (P Q : Merger U) (b : Bottom D P) (b' : Bottom D Q)
      (x : ExactGroupSpace A D P b ε) (y : ExactGroupSpace A D Q b' ε)
      (v : Child P) (hlt : Q.val.1 < P.val.1) (hn : mergerLeaves Q ⊆ clusterLeaves U v.val) :
      |leafMassPair A ε (f P b x) (f Q b' y)| ≤ K * E * Real.sqrt (q P b x * q Q b' y) := by
    obtain ⟨hvalue, _, _, _, hchild⟩ := group_leaf_lift_values A D P b ε (κ ε) (hR ε D) x
    by_cases hz : (harmonicExtension D P b (normalizedMergerStiffness P ε (κ ε))
        (hR ε D P b) *ᵥ x.val) v = 0
    · have hzero : leafMassPair A ε (f P b x) (f Q b' y) = 0 := by
        apply Finset.sum_eq_zero
        intro m _
        by_cases hm : m ∈ mergerLeaves Q
        · rw [show f P b x m = 0 from (hvalue v m (mem_childMinima.mpr (hn hm))).trans hz,
            mul_zero, zero_mul]
        · rw [show f Q b' y m = 0 from
            (group_leaf_lift_values A D Q b' ε (κ ε) (hR ε D) y).2.1 m hm, mul_zero]
      rw [hzero, abs_zero]
      exact mul_nonneg (mul_nonneg hK.le (Real.exp_pos _).le) (Real.sqrt_nonneg _)
    have hbottom (S : Merger U) (a : Bottom D S) : ∃ w : Child S, childBottom S w = a.val := by
      obtain ⟨w, _, heq⟩ := Finset.mem_image.mp a.property
      exact ⟨w, heq⟩
    obtain ⟨w, hw⟩ := hbottom Q b'
    obtain ⟨m, hm, he, _⟩ := exists_childBottom_minimum Q w
    have hmQ : m ∈ mergerLeaves Q := ⟨w.val, w.property, mem_childMinima.mp hm⟩
    obtain ⟨m₀, _, he₀, hmin⟩ := exists_childBottom_minimum P v
    have hle : b.val ≤ b'.val :=
      (hchild v hz).2.2.trans ((he₀ ▸ hmin m (mem_childMinima.mpr (hn hmQ))).trans_eq
        (he.trans hw))
    rcases hle.lt_or_eq with h | h
    · exact separation P Q b b' x y h (Or.inr ⟨v, hn, hz⟩)
    · exact ((tie P Q b b' x y v hlt hn hz h).2.2).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul ((le_max_right K₂ K₃).trans (le_max_right K₁ _))
            (hE c₃ ((min_le_right _ _).trans (min_le_left _ _)))
            (Real.exp_pos _).le hK.le) (Real.sqrt_nonneg _))
  have scalar (hD : D = ∅) (P : Merger U) (b : Bottom D P)
      (x : ExactGroupSpace A D P b ε) (t : ℝ) :
      |leafMassPair A ε (scalarLeafLift t) (f P b x)| ≤
        K * E * Real.sqrt (scalarLeafMass A ε t * q P b x) := by
    obtain ⟨w, _, hw⟩ := Finset.mem_image.mp b.property
    obtain ⟨m, _, hm, _⟩ := exists_childBottom_minimum P w
    obtain ⟨m₀, hm₀⟩ := exists_global_minimum U
    have hle : b₀ ≤ b.val := (csInf_le ⟨U.U m₀.val, Set.forall_mem_range.mpr hm₀⟩
      (Set.mem_range_self m.val)).trans_eq (hm.trans hw)
    rcases hle.lt_or_eq with h | h
    · exact (sepScalar hD P b x t h).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul ((le_max_left K₂ K₃).trans (le_max_right K₁ _))
          (hgap none (idx P b) h) (Real.exp_pos _).le hK.le) (Real.sqrt_nonneg _))
    · exact (tieScalar hD P b x t h.symm).2.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul ((le_max_right K₂ K₃).trans (le_max_right K₁ _))
          (hE c₃ ((min_le_right _ _).trans (min_le_left _ _)))
          (Real.exp_pos _).le hK.le) (Real.sqrt_nonneg _))
  have noPins (j : Fin (zeroSlot D)) : D = ∅ := by
    by_contra h
    exact Fin.elim0 (Fin.cast (zeroSlot_of_ne_empty D h) j)
  have massEstimate (x : GroupSum A D ps ε) :
      |leafMassPair A ε (extendFreeMinimum D (F x)) (extendFreeMinimum D (F x)) -
        sumGroupMass A D ps ε x| ≤ C * E * sumGroupMass A D ps ε x := by
    let lift : J D → Minimum U → ℝ := Sum.elim (fun i => f i.1.val i.2 (x.1 i))
      (fun j => scalarLeafLift (x.2 j))
    let p : J D → ℝ := Sum.elim (fun i => q i.1.val i.2 (x.1 i))
      (fun j => scalarLeafMass A ε (x.2 j))
    have hp : ∀ i, 0 ≤ p i
      | .inl i => hq i.1.val i.2 (x.1 i)
      | .inr j => mul_nonneg (sq_nonneg (x.2 j)) hscalarPos.le
    have hcross (i j : J D) (hne : i ≠ j) :
        |leafMassPair A ε (lift i) (lift j)| ≤ K * E * Real.sqrt (p i * p j) := by
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          obtain ⟨⟨P, hP⟩, b⟩ := i
          obtain ⟨⟨Q, hQ⟩, b'⟩ := j
          by_cases h : P = Q
          · subst Q
            rcases lt_trichotomy b.val b'.val with h | h | h
            · exact separation P P b b' _ _ h (Or.inl rfl)
            · have heq : b = b' := Subtype.ext h
              subst b'
              exact (hne rfl).elim
            · rw [comm, mul_comm (p _)]
              exact separation P P b' b _ _ h (Or.inl rfl)
          · rcases merger_leaf_sets_disjoint_or_nested P Q h with hd | hn | hn
            · change |leafMassPair A ε (f P b (x.1 ⟨⟨P, hP⟩, b⟩))
                  (f Q b' (x.1 ⟨⟨Q, hQ⟩, b'⟩))| ≤ _
              rw [(sep P Q b b' _ _).1 hd, abs_zero]
              exact mul_nonneg (mul_nonneg hK.le (Real.exp_pos _).le) (Real.sqrt_nonneg _)
            · obtain ⟨ht, v, hv, _⟩ := hn
              rw [comm, mul_comm (p _)]
              exact nested Q P b' b _ _ v ht hv
            · obtain ⟨ht, v, hv, _⟩ := hn
              exact nested P Q b b' _ _ v ht hv
        | inr j =>
          rw [comm, mul_comm (p _)]
          exact scalar (noPins j) i.1.val i.2 (x.1 i) (x.2 j)
      | inr i =>
        cases j with
        | inl j => exact scalar (noPins i) j.1.val j.2 (x.1 j) (x.2 i)
        | inr j =>
          have hslot : zeroSlot D = 1 := (noPins i).symm ▸ zeroSlot_empty
          have hij : i = j := Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)
          exact (hne (congrArg Sum.inr hij)).elim
    have hd (i : J D) : |leafMassPair A ε (lift i) (lift i) - p i| ≤ K * E * p i := by
      cases i with
      | inl i =>
        exact ((hdiag D ε hε₁ i.1.val i.2 (x.1 i)).2).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_left _ _) (hE c₁ (min_le_left _ _))
            (Real.exp_pos _).le hK.le) (hq i.1.val i.2 (x.1 i)))
      | inr j =>
        have heq : leafMassPair A ε (lift (Sum.inr j)) (lift (Sum.inr j)) = p (Sum.inr j) :=
          (scalar_leaf_lift_forms A ∅ ρ MergerEndpoints.canonical ε (κ ε) (x.2 j)).2.2
        rw [heq, sub_self, abs_zero]
        exact mul_nonneg (mul_nonneg hK.le (Real.exp_pos _).le) (hp _)
    have hleaf (m : Minimum U) : extendFreeMinimum D (F x) m = ∑ i, lift i m := by
      rw [Fintype.sum_sum_type]
      by_cases hm : m ∈ D
      · rw [extendFreeMinimum_apply_of_mem _ hm]
        have hpin (i : GroupIndex D ps) : lift (Sum.inl i) m = 0 :=
          (group_leaf_lift_values A D i.1.val i.2 ε (κ ε) (hR ε D) (x.1 i)).2.2.2.1 m hm
        have hslot := zeroSlot_of_ne_empty D (Finset.ne_empty_of_mem hm)
        let : IsEmpty (Fin (zeroSlot D)) := Fin.isEmpty_iff.mpr hslot
        simp only [hpin, Finset.sum_const_zero, Finset.univ_eq_empty, Finset.sum_empty, zero_add]
      · simp only [F, extendFreeMinimum_apply_of_not_mem _ hm, sumLeafLift, LinearMap.pi_apply,
          LinearMap.add_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          Submodule.subtype_apply, LinearMap.fst_apply, LinearMap.snd_apply, lift,
          Sum.elim_inl, Sum.elim_inr, scalarLeafLift, f]
    have hmass : sumGroupMass A D ps ε x = ∑ i, p i := by
      rw [Fintype.sum_sum_type]
      rfl
    let error (i j : J D) := leafMassPair A ε (lift i) (lift j) - if i = j then p i else 0
    have hexpand : leafMassPair A ε (extendFreeMinimum D (F x)) (extendFreeMinimum D (F x)) -
        sumGroupMass A D ps ε x = ∑ i, ∑ j, error i j := by
      simp only [error, Finset.sum_sub_distrib, Fintype.sum_ite_eq]
      rw [hmass]
      congr 1
      simp only [leafMassPair, hleaf]
      calc
        _ = ∑ m : Minimum U, ∑ i, ∑ j, minimumBallMass A m ε * lift i m * lift j m := by
          refine Finset.sum_congr rfl fun m _ => ?_
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = _ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hentry (i j : J D) : |error i j| ≤ (K * E / 2) * (p i + p j) := by
      by_cases h : i = j
      · subst j
        change |leafMassPair A ε (lift i) (lift i) - (if i = i then p i else 0)| ≤ _
        rw [ite_eq_left rfl, ← two_mul, ← mul_assoc, div_mul_cancel₀ _ two_ne_zero]
        exact hd i
      · have ham := two_mul_le_add_of_sq_le_mul (hp i) (hp j)
          (Real.sq_sqrt (mul_nonneg (hp i) (hp j))).le
        have hsqrt : Real.sqrt (p i * p j) ≤ (p i + p j) / 2 :=
          (le_div_iff₀ two_pos).mpr ((mul_comm _ 2).trans_le ham)
        have hb := (hcross i j h).trans
          (mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hK.le (Real.exp_pos _).le))
        rw [show error i j = leafMassPair A ε (lift i) (lift j) by
          simp only [error, ite_eq_right h, sub_zero]]
        calc
          _ ≤ K * E * ((p i + p j) / 2) := hb
          _ = _ := by ring
    have hsum : (∑ i, ∑ j, (K * E / 2) * (p i + p j)) =
        (Fintype.card (J D) : ℝ) * (K * E) * ∑ i, p i := by
      simp_rw [← Finset.mul_sum]
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
        ← Finset.mul_sum]
      ring
    rw [hexpand, hmass]
    calc
      _ ≤ ∑ i, ∑ j, |error i j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i, ∑ j, (K * E / 2) * (p i + p j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ ≤ _ := by
        rw [hsum]
        dsimp only [C]
        rw [mul_assoc N]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((hN₀ D).trans (le_max_left _ _))
            (mul_nonneg hK.le (Real.exp_pos _).le)) (Finset.sum_nonneg fun i _ => hp i)
  refine ⟨?_, massEstimate⟩
  have hsmall : C * E < 1 := by
    have hratio : 2 * C ≤ c / (ε : ℝ) := (le_div_iff₀ ε.property.1).mpr
      (by simpa only [mul_comm] using
        (le_div_iff₀ (mul_pos two_pos hC)).mp (hε₄.trans (min_le_right _ _)))
    have hexp : C < Real.exp (c / (ε : ℝ)) := by
      have := Real.add_one_le_exp (c / (ε : ℝ))
      linarith only [this, hratio, hC]
    dsimp only [E]
    rw [neg_div, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_lt_one (Real.exp_pos _)).mpr hexp
  have hinj : Function.Injective F := (injective_iff_map_eq_zero F).mpr fun x hx => by
    have hzero : extendFreeMinimum D (F x) = 0 := by
      rw [hx]
      funext m
      by_cases hm : m ∈ D
      · exact extendFreeMinimum_apply_of_mem _ hm
      · exact extendFreeMinimum_apply_of_not_mem _ hm
    have herr := massEstimate x
    rw [hzero, show leafMassPair A ε 0 0 = 0 by simp [leafMassPair], zero_sub, abs_neg] at herr
    have hmass : sumGroupMass A D ps ε x = 0 := by
      by_contra hne
      have hpos : 0 < sumGroupMass A D ps ε x :=
        lt_of_le_of_ne (add_nonneg (Finset.sum_nonneg fun i _ => hq i.1.val i.2 (x.1 i))
          (Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg (x.2 j)) hscalarPos.le)) (Ne.symm hne)
      exact (not_lt_of_ge ((le_abs_self _).trans herr))
        (mul_lt_of_lt_one_left hpos hsmall)
    have hgroups : (∑ i : GroupIndex D ps, q i.1.val i.2 (x.1 i)) = 0 :=
      (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun i _ => hq i.1.val i.2 (x.1 i))
        (Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg (x.2 j)) hscalarPos.le)).mp hmass |>.1
    have hscalars : (∑ j : Fin (zeroSlot D), scalarLeafMass A ε (x.2 j)) = 0 := by
      change (∑ i : GroupIndex D ps, q i.1.val i.2 (x.1 i)) + _ = 0 at hmass
      rwa [hgroups, zero_add] at hmass
    apply Prod.ext
    · funext i
      have hqi := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg
        (fun i : GroupIndex D ps => hq i.1.val i.2 (x.1 i))).mp hgroups) i
      change thermalScale d i.2.val ε * (∑ v, _ * (x.1 i).val v ^ 2) = 0 at hqi
      have hs := (mul_eq_zero.mp hqi).resolve_left (Spectral.energy_scale_pos d i.2.val ε).ne'
      apply Subtype.ext
      funext v
      have hv := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg
        (fun w => mul_nonneg (hweight i.1.val i.2 w).le (sq_nonneg ((x.1 i).val w)))).mp hs) v
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hv).resolve_left (hweight i.1.val i.2 v).ne')
    · funext j
      have hj := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg
        (fun j => mul_nonneg (sq_nonneg (x.2 j)) hscalarPos.le)).mp hscalars) j
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hj).resolve_right hscalarPos.ne')
  have hdim := (group_dimension_telescope A ps complete D ε).2.2
  have hfin : Module.finrank ℝ (GroupSum A D ps ε) =
      Module.finrank ℝ (FreeMinimum D → ℝ) := by
    rw [hdim, Module.finrank_pi]
    simp only [FreeMinimum, Fintype.card_subtype_compl, Fintype.card_coe, Minimum]
  refine Exists.intro (F.linearEquivOfInjective hinj hfin) ?_
  rfl

end EyringKramer.Multiwell.Hierarchy

end
