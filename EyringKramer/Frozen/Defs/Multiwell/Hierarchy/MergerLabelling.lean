/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.LabellingChoices

/-! # `EyringKramer.Multiwell.Hierarchy.MergerLabelling` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- All choices obtained by processing the mergers in descending order of height. -/
def MergerLabelling {d : ℕ} (U : MorsePotential d) :=
  {M : LabellingChoices U //
    let Min := ↥(minima U)
    let assigned := fun (ps : List (Merger U)) =>
      ps.foldl (fun (old : Finset (Min × WithTop ℝ)) P => old ∪
        ((P.children.attach.filter fun v => (M.inherited P).val ∉ v.val).image
          fun v => (M.representative P v, (P.val.1 : WithTop ℝ))))
        {(M.initial, ⊤)}
    (∀ m : Min, U.U M.initial.val ≤ U.U m.val) ∧
    ∃ ps : List (Merger U),
      ps.Nodup ∧ ps.Pairwise (fun P Q => Q.val.1 ≤ P.val.1) ∧ (∀ P, P ∈ ps) ∧
      (∀ i : Fin ps.length,
        let P := ps.get i
        (∃ v ∈ P.children, (M.inherited P).val ∈ v) ∧
        (∃ h, (M.inherited P, h) ∈ assigned (ps.take i.val)) ∧
        ∀ v : ↥P.children,
          if (M.inherited P).val ∈ v.val then M.representative P v = M.inherited P else
            (M.representative P v).val ∈ v.val ∧
            ∀ m : Min, m.val ∈ v.val → U.U (M.representative P v).val ≤ U.U m.val) ∧
      ∀ m h, (m, h) ∈ assigned ps ↔ M.label m = h}

end EyringKramer.Multiwell.Hierarchy

end
