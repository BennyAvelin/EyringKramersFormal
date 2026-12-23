/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.SaddleBoxFamily
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.IsLocalSaddleConductance
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MergerLaplacian
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ReducedStiffness
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ChildMass
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.ThermalScale
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.MinmaxValue
public import EyringKramer.Frozen.Defs.Multiwell.Spectral.PencilPolynomial
public import EyringKramer.Frozen.Defs.Multiwell.Hierarchy.TieCorrectedMinima

import EyringKramer.Provider.Multiwell.Hierarchy.AbsorptionAndTies
/-! # `EyringKramer.Multiwell.Hierarchy.absorptionAndTies` -/

set_option autoImplicit false

@[expose] public noncomputable section

open Classical MeasureTheory Set Matrix MvPolynomial
open scoped ENNReal NNReal RealInnerProductSpace

namespace EyringKramer.Multiwell.Hierarchy

/-- Absorption at deeper labels, the tied merger rule and corrected absorbing set,
and the sublist agreement when absorbing all minima of lower potential. -/
theorem absorptionAndTies {d : ℕ} (U : MorsePotential d)
    (A : MinimumBallFamily U) (M : MergerLabelling U) :
  Nonempty (SaddleBoxFamily A) ∧ ∀ B : SaddleBoxFamily A,
  let Noise := Ioc (0 : ℝ) 1
  let Pins := Finset ↥(minima U)
  let Saddle := {z : EuclideanSpace ℝ (Fin d) // IsSeparatingSaddle U z}
  let n := (minima U).card
  let value := fun (D : Pins) (ε : Noise) (k : ℕ+) =>
    minmaxValue A D ε k

    ∃ Pset : Finset (Merger U), (∀ P, P ∈ Pset) ∧
    ∃ (κ : Noise → Saddle → ℝ),
      (∀ ε z, (∃ q, IsLocalSaddleConductance (B.boxes z) ε q (κ ε z)) ∧ 0 < κ ε z) ∧
      let C := fun (ε : Noise) (P : Merger U) =>
        mergerLaplacian P (fun z => κ ε z.val / thermalScale d P.val.1 ε)
      ∃ (hR : ∀ (ε : Noise) (D : Pins) (P : Merger U)
          (b : ↥(availableBottoms D P)),
          IsUnit ((C ε P).submatrix
            (Subtype.val : ↥(relayChildren D P b) → ↥P.children) Subtype.val).det),
        let roots := fun (ε : Noise) (D : Pins) (P : Merger U)
            (b : ↥(availableBottoms D P)) =>
          (Spectral.pencilPolynomial (reducedStiffness D P b (C ε P) (hR ε D P b))
            (fun v => childMass A P v.val ε / thermalScale d b.val ε)).roots

        ∃ ε₀ Ccmp c : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < Ccmp ∧ 0 < c ∧
        (∀ s : ℝ, (∃ m, depth M m = (s : WithTop ℝ)) →
          let D := deeperMinima M s
          let D' := tieCorrectedMinima M s
          let l := D.card
          let q := (Finset.univ.filter fun m : ↥(minima U) =>
            depth M m = (s : WithTop ℝ)).card
          let r := (D \ D').card
          let block := fun ε : Noise => (Pset.val.bind fun P =>
            ((availableBottoms D P).attach.filter (fun b => P.val.1 - b.val = s)).val.bind
              fun b => (roots ε D P b).filter (0 < ·)).sort
          ((∃ ε₀ Ccmp c : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧ 0 < Ccmp ∧ 0 < c ∧
            ∀ (j : Fin q) (ε : Noise), (ε : ℝ) ≤ ε₀ →
              let full := value ∅ ε ⟨l + j.val + 1, Nat.succ_pos _⟩
              |value D ε ⟨j.val + 1, Nat.succ_pos _⟩ - full| ≤
                Ccmp * Real.exp (-c / ε) * full) ↔ ¬ ∃ P, MergerTie M s P) ∧
          (∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
            ∃ h : (block ε).length = q, ∀ j : Fin q,
              let y := Real.exp (-s / ε) * (block ε).get ⟨j.val, h.symm ▸ j.isLt⟩
              |value D ε ⟨j.val + 1, Nat.succ_pos _⟩ - y| ≤
                Ccmp * Real.exp (-c / ε) * y) ∧
          (∀ P, MergerTie M s P →
            ∃ (b : ↥(availableBottoms D P))
              (bpin : ↥(availableBottoms ({M.val.inherited P} : Pins) P)),
              b.val = U.U (M.val.inherited P).val ∧ bpin.val = b.val ∧
              activeChildren D P b = activeChildren {M.val.inherited P} P bpin ∧
              relayChildren D P b = relayChildren {M.val.inherited P} P bpin ∧
              P.val.1 - b.val = s ∧
              (∀ ε : Noise, roots ε D P b = roots ε {M.val.inherited P} P bpin) ∧
              ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
                let L := ((roots ε {M.val.inherited P} P bpin).filter (0 < ·)).sort
                ∃ (h : (block ε).length = q) (i : Fin L.length ↪o Fin q),
                  ∀ k : Fin L.length,
                    let x := L.get k
                    let y := Real.exp (-s / ε) * x
                    x = (block ε).get ⟨(i k).val, h.symm ▸ (i k).isLt⟩ ∧
                    |value D ε ⟨(i k).val + 1, Nat.succ_pos _⟩ - y| ≤
                      Ccmp * Real.exp (-c / ε) * y) ∧
          ∀ (j : Fin q) (ε : Noise), (ε : ℝ) ≤ ε₀ →
            let full := value ∅ ε ⟨l + j.val + 1, Nat.succ_pos _⟩
            |value D' ε ⟨r + j.val + 1, Nat.succ_pos _⟩ - full| ≤
              Ccmp * Real.exp (-c / ε) * full) ∧
        ∀ (P : Merger U) (b : ↥(availableBottoms ∅ P)),
          let D := (Finset.univ : Pins).filter fun m => U.U m.val < b.val
          ∃ bD : ↥(availableBottoms D P), bD.val = b.val ∧
            activeChildren D P bD = activeChildren ∅ P b ∧
            relayChildren D P bD = relayChildren ∅ P b ∧
            (∀ ε : Noise, roots ε D P bD = roots ε ∅ P b) ∧
            ∀ ε : Noise, (ε : ℝ) ≤ ε₀ →
                let L := ((roots ε ∅ P b).filter (0 < ·)).sort
                ∃ (i : Fin L.length ↪o Fin n) (j : Fin L.length ↪o Fin (n - D.card)),
                  ∀ k : Fin L.length,
                    let x := L.get k
                    let y := Real.exp (-(P.val.1 - b.val) / ε) * x
                    |value ∅ ε ⟨(i k).val + 1, Nat.succ_pos _⟩ - y| ≤
                      Ccmp * Real.exp (-c / ε) * y ∧
                    |value D ε ⟨(j k).val + 1, Nat.succ_pos _⟩ - y| ≤
                      Ccmp * Real.exp (-c / ε) * y :=
  -- FROZEN_ANCHOR_PROOF_BEGIN
  by exact EyringKramer.Provider.Multiwell.Hierarchy.absorptionAndTies U A M
  -- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end EyringKramer.Multiwell.Hierarchy

end
-- FROZEN_ANCHOR_SUFFIX_END
