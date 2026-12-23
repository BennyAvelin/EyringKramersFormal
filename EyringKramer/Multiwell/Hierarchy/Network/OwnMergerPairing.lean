/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Multiwell.Hierarchy.Network.RelayReduction
public import Mathlib.Analysis.Real.Sqrt
import EyringKramer.Multiwell.Spectral.Local.Objects

/-! # Exact child pairings for own-merger edge fields -/

public section

open Matrix

namespace EyringKramer.Multiwell.Hierarchy

variable {d : ℕ} {U : MorsePotential d}

/-- The weighted edge pairing is the normalized child pairing at its physical scale. -/
theorem own_merger_child_pair (P : Merger U) (ends : MergerEndpoints P)
    (ε : Spectral.Noise) (κ : SeparatingSaddle U → ℝ) (hκ : ∀ z, 0 < κ z)
    (x y : Child P → ℝ) :
    (∑ z : MergerEdge P,
      (Real.sqrt (κ z.val) * edgeDifference ends.tail ends.head x z) *
        (Real.sqrt (κ z.val) * edgeDifference ends.tail ends.head y z)) =
      thermalScale d P.val.1 ε *
        dotProduct x (normalizedMergerStiffness P ε κ *ᵥ y) := by
  classical
  rw [normalizedMergerStiffness,
    (merger_stiffness_form P ends
      (fun z => normalizedEdgeWeight d P.val.1 ε (κ z.val))).2.1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  calc
    _ = (Real.sqrt (κ z.val)) ^ 2 * edgeDifference ends.tail ends.head x z *
        edgeDifference ends.tail ends.head y z := by ring
    _ = _ := by
      rw [Real.sq_sqrt (hκ z.val).le, normalizedEdgeWeight_eq_div]
      have hscale : thermalScale d P.val.1 ε ≠ 0 :=
        ne_of_gt (Spectral.energy_scale_pos d P.val.1 ε)
      rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hscale]

/-- Energy pullback and relay stationarity for the exact normalized stiffness. -/
theorem own_merger_harmonic_forms (D : Pins U) (P : Merger U) (b : Bottom D P)
    (ends : MergerEndpoints P) (ε : Spectral.Noise) (κ : SeparatingSaddle U → ℝ)
    (hκ : ∀ z, 0 < κ z)
    (hR : IsUnit ((normalizedMergerStiffness P ε κ).submatrix
      (Subtype.val : RelayChild D P b → Child P) Subtype.val).det)
    (x : ActiveChild D P b → ℝ) :
    let C := normalizedMergerStiffness P ε κ
    let y := harmonicExtension D P b C hR *ᵥ x
    dotProduct y (C *ᵥ y) = dotProduct x (reducedStiffness D P b C hR *ᵥ x) ∧
      ∀ v : RelayChild D P b, (C *ᵥ y) v.val = 0 := by
  classical
  let w (z : MergerEdge P) := normalizedEdgeWeight d P.val.1 ε (κ z.val)
  have hpos := relay_block_posDef D P b w (fun z =>
    div_pos (hκ z.val) (Spectral.energy_scale_pos d P.val.1 ε))
  have hsymm := (merger_stiffness_form P ends w).1
  obtain ⟨_, hmin⟩ := harmonic_extension_minimizes D P b _ hsymm hpos
  obtain ⟨_, hcompletion⟩ := relay_block_completion D P b _ hsymm hpos
  exact ⟨(hmin x).2.2.2.1, (hcompletion x 0).2⟩

end EyringKramer.Multiwell.Hierarchy
