/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsSeparatingSaddle

import EyringKramer.Provider.Multiwell.Hierarchy.SaddleSideIncidence
/-! # `EyringKramer.Multiwell.Hierarchy.saddleSideIncidence` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- The Morse local lower sides, their half-axes, and all their global closure incidences. -/
theorem saddleSideIncidence {d : ℕ} (U : MorsePotential d) (a : IndexOnePoint U) :
  let z := a.val
  let e := (saddleGeometry a).1
  let V := {x | U.U x < U.U z}
  let cluster := fun v => ∃ x ∈ V, v = connectedComponentIn V x
  ∃ (W Lneg Lpos vneg vpos : Set (EuclideanSpace ℝ (Fin d))),
    IsOpen W ∧ z ∈ W ∧ Lneg ≠ Lpos ∧
    (∃ x ∈ W ∩ V, Lneg = connectedComponentIn (W ∩ V) x) ∧
    (∃ x ∈ W ∩ V, Lpos = connectedComponentIn (W ∩ V) x) ∧
    W ∩ V = Lneg ∪ Lpos ∧ z ∈ closure Lneg ∧ z ∈ closure Lpos ∧
    (∃ r > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) r, z - t • e ∈ Lneg ∧ z + t • e ∈ Lpos) ∧
    cluster vneg ∧ cluster vpos ∧ Lneg ⊆ vneg ∧ Lpos ⊆ vpos ∧
    (∀ v, cluster v → (z ∈ closure v ↔ v = vneg ∨ v = vpos)) ∧
    (∀ v w, SeparatingEdge U z v w ↔ v = vneg ∧ w = vpos ∧ vneg ≠ vpos) ∧
    (IsSeparatingSaddle U z ↔ vneg ≠ vpos) ∧
    ∀ v w, SeparatingEdge U z v w ↔
      v ≠ w ∧ cluster v ∧ cluster w ∧
        ∃ r > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) r, z - t • e ∈ v ∧ z + t • e ∈ w :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.Hierarchy.saddleSideIncidence U a
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN


end EyringKramer.Multiwell.Hierarchy

end
-- FROZEN_ANCHOR_SUFFIX_END
