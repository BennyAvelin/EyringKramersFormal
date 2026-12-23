/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import EyringKramer.Multiwell.Hierarchy.Geometry.MergerComponents
import EyringKramer.Frozen.Thm.Multiwell.Hierarchy.MergerTree
import EyringKramer.Multiwell.Hierarchy.Geometry.Sublevels

/-! # The finite and set-valued leaves of a merger child -/

set_option autoImplicit false

namespace EyringKramer.Multiwell.Hierarchy

/-- A child bottom is attained by an original minimum that minimizes all its leaves. -/
public theorem exists_childBottom_minimum {d : ℕ} {U : MorsePotential d}
    (P : Merger U) (v : Child P) :
    ∃ m : Minimum U, m ∈ childMinima P v ∧ U.U m.val = childBottom P v ∧
      ∀ n ∈ childMinima P v, U.U m.val ≤ U.U n.val := by
  obtain ⟨x, hx, hv⟩ := (mergerTree U).2.2.2.2.1 P v
  simp only [WithTop.coe_lt_coe] at hx hv
  obtain ⟨m, hm, hmin⟩ :=
    ((strict_sublevel_components U P.val.1).1 x hx).2.2.2
  have hmv : m.val ∈ v.val := hv.symm ▸ hm
  have hminimum : ∀ y ∈ v.val, U.U m.val ≤ U.U y := fun y hy => hmin y (hv ▸ hy)
  have hlocal : IsLocalMin U.U m.val := by
    simpa only [minima, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using m.property
  refine ⟨m, mem_childMinima.mpr hmv, ?_, fun n hn =>
    hminimum n.val (mem_childMinima.mp hn)⟩
  change U.U m.val = sInf (U.U '' (v.val ∩ {y | IsLocalMin U.U y}))
  apply Eq.symm
  apply IsLeast.csInf_eq
  refine ⟨⟨m.val, ⟨hmv, hlocal⟩, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hminimum y hy.1

/-- Choose an initial global minimizer and a bottom attainer for each merger child. -/
public theorem exists_descending_minimum_choices {d : ℕ} (U : MorsePotential d) :
    ∃ initial : Minimum U, (∀ m : Minimum U, U.U initial.val ≤ U.U m.val) ∧
      ∃ pick : (P : Merger U) → Child P → Minimum U,
        ∀ P v, (pick P v).val ∈ v.val ∧ U.U (pick P v).val = childBottom P v := by
  obtain ⟨initial, hinitial⟩ := exists_global_minimum U
  let pick (P : Merger U) (v : Child P) : Minimum U :=
    Classical.choose (exists_childBottom_minimum P v)
  refine ⟨initial, fun m => hinitial m.val, pick, ?_⟩
  intro P v
  have hpick := Classical.choose_spec (exists_childBottom_minimum P v)
  exact ⟨mem_childMinima.mp hpick.1, hpick.2.1⟩

end EyringKramer.Multiwell.Hierarchy
