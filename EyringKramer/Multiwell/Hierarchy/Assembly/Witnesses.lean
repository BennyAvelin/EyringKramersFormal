/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Multiwell.Hierarchy.Network.MergerForms
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MergerTree
import EyringKramer.Multiwell.Hierarchy.Network.ExactData

/-! # Merger enumeration and shared exact data for spectral assembly -/

public section

namespace EyringKramer.Multiwell.Hierarchy

/-- The finite merger tree supplies a complete merger set for spectral assembly. -/
theorem exists_complete_merger_set {d : ℕ} (U : MorsePotential d)
    (_A : MinimumBallFamily U) : ∃ ps : Finset (Merger U), ∀ P, P ∈ ps := by
  let : Finite (Merger U) := (mergerTree U).1
  let := Fintype.ofFinite (Merger U)
  exact ⟨Finset.univ, Finset.mem_univ⟩

open Classical in
/-- One attained positive conductance family supplies every exact relay determinant. -/
theorem exists_exact_finite_data {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (B : SaddleBoxFamily A)
    (_ps : Finset (Merger U)) (_complete : ∀ P, P ∈ _ps) :
    ∃ κ : Spectral.Noise → SeparatingSaddle U → ℝ,
      (∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z) ∧
      (∀ (ε : Spectral.Noise) (D : Pins U) (P : Merger U) (b : Bottom D P),
        IsUnit ((normalizedMergerStiffness P ε (κ ε)).submatrix
          (Subtype.val : RelayChild D P b → Child P) Subtype.val).det) := by
  obtain ⟨κ, hκ, _⟩ := exists_positive_exact_conductances A B
  have hExact : ∀ ε z,
      (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z := by
    intro ε z
    obtain ⟨hpos, q, hq, _⟩ := hκ ε z
    exact ⟨⟨q, hq⟩, hpos⟩
  refine ⟨κ, hExact, ?_⟩
  intro ε D P b
  exact (exact_relay_certificate A B κ hExact ε D P b).2.1

end EyringKramer.Multiwell.Hierarchy

end
