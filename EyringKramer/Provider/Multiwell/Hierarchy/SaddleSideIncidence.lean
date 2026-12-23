/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsSeparatingSaddle

import EyringKramer.Multiwell.Hierarchy.Geometry.SaddleIncidence

/-!
# Oriented local sides and strict-sublevel components

The canonical axis identifies the two local descending sides and their global
strict-sublevel components, which may coincide.
-/

set_option autoImplicit false

public section

namespace EyringKramer.Provider.Multiwell.Hierarchy

open Set EyringKramer.Multiwell EyringKramer.Multiwell.Hierarchy

/-- Near the saddle the strict lower set consists of two components, each containing its
corresponding short axial ray. The only global strict-sublevel components whose closures
contain the saddle are those containing these sides. The oriented separating edge exists
exactly when those components are distinct, with its endpoints ordered by the axial rays. -/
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
        ∃ r > (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) r, z - t • e ∈ v ∧ z + t • e ∈ w := by
  intro z e V cluster
  obtain ⟨W, Lneg, Lpos, hW, hzW, hdistinct, hneg, hpos, hcover, hzNeg, hzPos, hrays⟩ :=
    canonical_axis_orients_local_sides a
  obtain ⟨vneg, vpos, hvNeg, hvPos, hsubNeg, hsubPos, hclosure, hedge⟩ :=
    incident_strict_sublevel_clusters a W Lneg Lpos hW hzW hneg hpos hdistinct hcover hrays
  refine ⟨W, Lneg, Lpos, vneg, vpos, hW, hzW, hdistinct, hneg, hpos, hcover, hzNeg, hzPos,
    hrays, hvNeg, hvPos, hsubNeg, hsubPos, hclosure, hedge, ?_, ?_⟩
  · constructor
    · rintro ⟨v, w, hvw⟩
      exact ((hedge v w).mp hvw).2.2
    · intro hne
      exact ⟨vneg, vpos, (hedge vneg vpos).mpr ⟨rfl, rfl, hne⟩⟩
  · intro v w
    rw [hedge v w]
    obtain ⟨r, hr, haxis⟩ := hrays
    constructor
    · rintro ⟨rfl, rfl, hne⟩
      exact ⟨hne, hvNeg, hvPos, r, hr,
        fun t ht => ⟨hsubNeg (haxis t ht).1, hsubPos (haxis t ht).2⟩⟩
    · rintro ⟨hne, hv, hw, s, hs, haxis'⟩
      obtain ⟨t, ht, htmin⟩ := exists_between (lt_min hr hs)
      obtain ⟨hn, hp⟩ := haxis t ⟨ht, htmin.trans_le (min_le_left r s)⟩
      obtain ⟨hv', hw'⟩ := haxis' t ⟨ht, htmin.trans_le (min_le_right r s)⟩
      obtain ⟨_, _, rfl⟩ := hv
      obtain ⟨_, _, rfl⟩ := hw
      obtain ⟨_, _, rfl⟩ := hvNeg
      obtain ⟨_, _, rfl⟩ := hvPos
      have hnegEq := (connectedComponentIn_eq hv').trans
        (connectedComponentIn_eq (hsubNeg hn)).symm
      have hposEq := (connectedComponentIn_eq hw').trans
        (connectedComponentIn_eq (hsubPos hp)).symm
      exact ⟨hnegEq, hposEq, hnegEq ▸ hposEq ▸ hne⟩

end EyringKramer.Provider.Multiwell.Hierarchy

end
