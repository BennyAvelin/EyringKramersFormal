/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Network.LeafForms
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
import EyringKramer.Multiwell.Hierarchy.LocalSeries
import EyringKramer.Multiwell.Hierarchy.Geometry.SaddleSpectrum
import EyringKramer.Multiwell.Hierarchy.Network.GroupForms
import EyringKramer.Multiwell.Spectral.Local.Objects

/-! # Control of child differences by the exact merger edge energy -/

public section

namespace EyringKramer.Multiwell.Hierarchy

private theorem child_difference_coercivity {d : ℕ} {U : MorsePotential d}
    (ends : ∀ P : Merger U, MergerEndpoints P) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Merger U) (x : Child P → ℝ) (r : Child P), x r = 0 →
      (∑ v, x v ^ 2) ≤ C * ∑ z, edgeDifference (ends P).tail (ends P).head x z ^ 2 := by
  classical
  let := (finite_separatingLevels_edges_mergers U).2.2.1
  obtain ⟨M, hM⟩ := Finite.exists_le (fun P : Merger U => (Fintype.card (Child P) : ℝ))
  obtain ⟨D, hD, hpath⟩ := merger_path_energy_bound ends 1 zero_lt_one
  refine ⟨max M 1 * D, mul_pos (zero_lt_one.trans_le (le_max_right _ _)) hD, ?_⟩
  intro P x r hr
  let w : MergerEdge P → ℝ := fun _ => 1
  let E := ∑ z, edgeDifference (ends P).tail (ends P).head x z ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hform : dotProduct x (Matrix.mulVec (mergerLaplacian P w) x) = E := by
    simpa only [E, w, one_mul, pow_two] using (merger_stiffness_form P (ends P) w).2.1 x x
  have hv (v : Child P) : x v ^ 2 ≤ D * E := by
    simpa only [hr, sub_zero, hform] using hpath P w (fun _ => le_rfl) x v r
  calc
    (∑ v, x v ^ 2) ≤ ∑ _v : Child P, D * E := Finset.sum_le_sum fun v _ => hv v
    _ = (Fintype.card (Child P) : ℝ) * (D * E) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (max M 1 * D) * E := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right ((hM P).trans (le_max_left _ _)) (mul_nonneg hD.le hE)

open Classical in
/-- One positive lower bound serves all normalized original saddle conductances. -/
private theorem normalized_conductances_lower_bound {d : ℕ} {U : MorsePotential d}
    {A : MinimumBallFamily U} (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, ∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) :
    ∃ l δ : ℝ, 0 < l ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ ε : Spectral.Noise, (ε : ℝ) ≤ δ →
      ∀ z, l ≤ normalizedEdgeWeight d (U.U z.val) ε (κ ε z) := by
  obtain ⟨_, hfinite, _, _⟩ := finite_separatingLevels_edges_mergers U
  let := hfinite
  obtain ⟨κ₀, Q, F, hκ₀, _, ⟨p, hp⟩, _, _, hseries⟩ := exists_local_library_inputs B
  obtain ⟨hzero, hbound₀⟩ := hseries p hp
  obtain ⟨M, η, hM, hη, hη₁, hbound⟩ := hbound₀ 0
  have hκ_eq (ε : Spectral.Noise) (z : SeparatingSaddle U) : κ ε z = κ₀ ε z := by
    obtain ⟨q, hq⟩ := hκ ε z
    obtain ⟨_, _, _, _, huniq⟩ := hκ₀ ε z
    exact (huniq q (κ ε z) hq).1
  let c (z : SeparatingSaddle U) :=
    (2 * Real.pi) ^ ((d : ℝ) / 2) * (saddleGeometry (separatingSaddlePoint z)).2.1 /
      (2 * Real.pi * Real.sqrt |(hessianMatrix U.U U.smooth z.val).det|)
  have hc (z : SeparatingSaddle U) : 0 < c z := by
    have hd := U.morse z.val (separatingSaddlePoint z).property.1
    exact div_pos (mul_pos (by positivity)
      (saddle_geometry_spec (separatingSaddlePoint z)).2.1)
      (mul_pos (by positivity) (Real.sqrt_pos.mpr (abs_pos.mpr hd)))
  let : Fintype (Option (SeparatingSaddle U)) := Fintype.ofFinite _
  let lower : Option (SeparatingSaddle U) → ℝ := fun z => z.elim 1 (fun z => c z / 2)
  let l := Finset.univ.inf' Finset.univ_nonempty lower
  have hl : 0 < l := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (by
    intro z _; cases z with
    | none => exact zero_lt_one
    | some z => exact half_pos (hc z))
  have hlz (z : SeparatingSaddle U) : l ≤ c z / 2 :=
    Finset.inf'_le lower (Finset.mem_univ (some z))
  refine ⟨l, min η (l / M), hl, lt_min hη (div_pos hl hM),
    (min_le_left _ _).trans hη₁, fun ε hε z => ?_⟩
  have herr : |normalizedEdgeWeight d (U.U z.val) ε (κ ε z) - c z| ≤ M * (ε : ℝ) := by
    simpa only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, pow_one,
      hκ_eq, hzero, mul_one, c, separatingSaddlePoint]
      using (hbound ε (hε.trans (min_le_left _ _))).1 z
  have hsmall : M * (ε : ℝ) ≤ l := by
    rw [mul_comm]
    exact (le_div_iff₀ hM).mp (hε.trans (min_le_right _ _))
  have hlow := (abs_le.mp herr).1
  linarith only [hlow, hsmall, hlz z]

open Classical in
/-- Child representatives relative to the inherited representative are controlled by
one uniform multiple of the exact merger leaf energy. -/
theorem leaf_child_differences_le {d : ℕ} {U : MorsePotential d}
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (κ : Spectral.Noise → SeparatingSaddle U → ℝ)
    (hκ : ∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z)
    (ρ : TreeRepresentatives U) (ends : ∀ P : Merger U, MergerEndpoints P) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ ε : Spectral.Noise, (ε : ℝ) ≤ δ → ∀ (P : Merger U) (a : Minimum U → ℝ),
        thermalScale d P.val.1 ε * (∑ v : Child P, leafChildDifference ρ P a v ^ 2) ≤
          C * mergerLeafEnergy ρ P (ends P) (κ ε) a := by
  obtain ⟨l, δ, hl, hδ, hδ₁, hweights⟩ :=
    normalized_conductances_lower_bound B κ (fun ε z => (hκ ε z).1)
  choose r hr using ρ.inherits
  obtain ⟨C, hC, hgraph⟩ := child_difference_coercivity ends
  refine ⟨C / l, δ, div_pos hC hl, hδ, hδ₁, fun ε hε P a => ?_⟩
  have hscale : 0 < thermalScale d P.val.1 ε :=
    Spectral.energy_scale_pos d P.val.1 ε
  have hsum := hgraph P (leafChildDifference ρ P a) (r P) (by
    simp only [leafChildDifference, ← hr P, sub_self])
  have henergy : l * thermalScale d P.val.1 ε *
      (∑ z, edgeDifference (ends P).tail (ends P).head (leafChildDifference ρ P a) z ^ 2) ≤
        mergerLeafEnergy ρ P (ends P) (κ ε) a := by
    rw [Finset.mul_sum, mergerLeafEnergy]
    apply Finset.sum_le_sum
    intro z _
    have hz : U.U z.val.val = P.val.1 := height_eq_of_mem_merger_edges z.property
    have hw := hweights ε hε z.val
    rw [hz, normalizedEdgeWeight_eq_div] at hw
    have hw' := (le_div_iff₀ hscale).mp hw
    have hdiff : edgeDifference (ends P).tail (ends P).head (leafChildDifference ρ P a) z =
        edgeDifference (fun e => ρ.child P ((ends P).tail e))
          (fun e => ρ.child P ((ends P).head e)) a z := by
      dsimp only [edgeDifference, leafChildDifference]
      ring
    rw [hdiff]
    exact mul_le_mul_of_nonneg_right hw' (sq_nonneg _)
  calc
    _ ≤ thermalScale d P.val.1 ε * (C * ∑ z,
        edgeDifference (ends P).tail (ends P).head (leafChildDifference ρ P a) z ^ 2) :=
      mul_le_mul_of_nonneg_left hsum hscale.le
    _ = (C / l) * (l * thermalScale d P.val.1 ε * ∑ z,
        edgeDifference (ends P).tail (ends P).head (leafChildDifference ρ P a) z ^ 2) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy (div_pos hC hl).le

end EyringKramer.Multiwell.Hierarchy

end
