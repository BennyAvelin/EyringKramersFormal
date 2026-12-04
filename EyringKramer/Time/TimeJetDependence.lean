/-
Copyright (c) 2026 Benny Avelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin
-/
module

public import EyringKramer.Frozen.Defs.CapCoeff
public import EyringKramer.Frozen.Defs.MassCoeff
public import EyringKramer.Frozen.Defs.SaddleCorrectorData
public import EyringKramer.Frozen.Defs.TimeCoeff
import EyringKramer.Frozen.Thm.CapCoeffJetDependence
import EyringKramer.Time.MassJetDependence
import EyringKramer.Time.Precisions

/-!
# Finite-jet dependence of the mean-time coefficients

Equality of the minimum and saddle jets through order `2 * n + 2` gives equality
of the order `n` time coefficients for any corresponding corrector sequences.
-/

public section

namespace EyringKramer.Time

/-- The order `n` time coefficient depends only on the minimum and saddle jets
through order `2 * n + 2`. -/
theorem timeCoeff_eq_of_jets_eq {d : ℕ} (n : ℕ) (V V' : EKPotential d)
    (hjet : ∀ j ≤ 2 * n + 2,
      jet V.U V.isEKPotential.smooth V.z j = jet V'.U V'.isEKPotential.smooth V'.z j)
    (hjetA : ∀ j ≤ 2 * n + 2,
      jet V.U V.isEKPotential.smooth V.mA j = jet V'.U V'.isEKPotential.smooth V'.mA j) :
    ∃ (hS : (0 < saddleLam V ∧ ‖saddleAxis V‖ = 1 ∧ (saddleAbsHessian V).PosDef))
      (hS' : (0 < saddleLam V' ∧ ‖saddleAxis V'‖ = 1 ∧ (saddleAbsHessian V').PosDef))
      (hHa : (hessianMatrix V.U V.isEKPotential.smooth V.mA).PosDef)
      (hHa' : (hessianMatrix V'.U V'.isEKPotential.smooth V'.mA).PosDef),
      ∀ p (hp : IsCorrectorSeq (saddleCorrectorData V hS) p)
        p' (hp' : IsCorrectorSeq (saddleCorrectorData V' hS') p'),
        timeCoeff (massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
            (jet V.U V.isEKPotential.smooth V.mA)) (capCoeff (saddleCorrectorData V hS) p hp) n =
          timeCoeff (massCoeff (hessianMatrix V'.U V'.isEKPotential.smooth V'.mA) hHa'
            (jet V'.U V'.isEKPotential.smooth V'.mA))
            (capCoeff (saddleCorrectorData V' hS') p' hp') n := by
  obtain ⟨hS, hHa⟩ := minimum_and_saddle_precisions V
  obtain ⟨hS', hHa'⟩ := minimum_and_saddle_precisions V'
  refine ⟨hS, hS', hHa, hHa', ?_⟩
  intro p hp p' hp'
  let a := massCoeff (hessianMatrix V.U V.isEKPotential.smooth V.mA) hHa
    (jet V.U V.isEKPotential.smooth V.mA)
  let a' := massCoeff (hessianMatrix V'.U V'.isEKPotential.smooth V'.mA) hHa'
    (jet V'.U V'.isEKPotential.smooth V'.mA)
  let b := capCoeff (saddleCorrectorData V hS) p hp
  let b' := capCoeff (saddleCorrectorData V' hS') p' hp'
  change timeCoeff a b n = timeCoeff a' b' n
  have ha : ∀ k ≤ n, a k = a' k := by
    intro k hk
    obtain ⟨_, _, hmass⟩ := massCoeff_eq_of_minimum_jet_eq k V V'
      fun j hj ↦ hjetA j (by omega)
    exact hmass
  have hb : ∀ k ≤ n, b k = b' k := by
    intro k hk
    obtain ⟨_, _, hcap⟩ := capCoeff_jetDependence k V V' fun j hj ↦ hjet j (by omega)
    exact hcap p hp p' hp'
  suffices ∀ k ≤ n, timeCoeff a b k = timeCoeff a' b' k from this n le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    cases k with
    | zero => simp only [timeCoeff]
    | succ k =>
      simp only [timeCoeff, ha (k + 1) hk]
      refine congrArg (fun sum : ℝ => a' (k + 1) - sum) ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hb ((j : ℕ) + 1) (Nat.le_trans j.isLt hk),
        ih (k - (j : ℕ)) (by omega) (by omega)]

end EyringKramer.Time

end
